import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s26512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134996726496591896) (lf 57349) (lf 57349)) (node (lf 2214797329) (lf 16107044908) (lf 2214797329) (lf 2214797329)) (node (lf 1695889) (lf 118756651139080) (lf 1695889) (lf 1695889)) (lf 16980599019)) (node (node (lf 13624369291) (lf 13422362659) (lf 13624369291) (lf 13624369291)) (node (lf 133603213631667) (lf 119859250413626) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978123) (lf 118756651892748) (lf 67626206978123) (lf 67626206978123)) (lf 8658034753)) (node (node (lf 46731190509587) (lf 109960827043856) (lf 46731190509587) (lf 46731190509587)) (node (lf 68723570860085) (lf 122608834625544) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047274535) (lf 115460666966066) (lf 7047274535) (lf 7047274535)) (lf 3457327)) (node (node (lf 12550627467) (lf 9297996768450533867548) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768226848834) (lf 1826920) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577896691) (lf 8117450201319434911804) (lf 16577896691) (lf 16577896691)) (lf 3195235))) (node (node (node (lf 1335431) (lf 100066497314860) (lf 1335431) (lf 1335431)) (node (lf 56628540137479) (lf 138550143057966) (lf 56628540137479) (lf 56628540137479)) (node (lf 120410953375891) (lf 14764703752) (lf 120410953375891) (lf 120410953375891)) (lf 114852675792889672658419772)) (node (node (lf 1171471) (lf 14362632278) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 113263120072776) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 801722104512135188) (lf 1810525) (lf 1810525)) (lf 3326211)) (node (node (lf 83572884127876) (lf 9150287705672744402968) (lf 83572884127876) (lf 83572884127876)) (node (lf 139100906021021) (lf 12819005460) (lf 139100906021021) (lf 139100906021021)) (node (lf 8255283307) (lf 111063828348996) (lf 8255283307) (lf 8255283307)) (lf 3522875)) (node (node (lf 103914386186389) (lf 1080949679992766492) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646665) (lf 909830485197799484) (lf 1646665) (lf 1646665)) (node (lf 68727329169461) (lf 945863680867319876) (lf 68727329169461) (lf 68727329169461)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 100066497314868) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898317) (lf 1135012667535654964) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327672045589) (lf 118761349333000) (lf 64327672045589) (lf 64327672045589)) (lf 1153060609204125884)) (node (node (lf 18143082815497) (lf 5756068777307456864272) (lf 18143082815497) (lf 18143082815497)) (node (lf 16711688345) (lf 136353267253326) (lf 16711688345) (lf 16711688345)) (node (lf 778319) (lf 118757188763668) (lf 778319) (lf 778319)) (lf 3277077)) (node (node (lf 12282159239) (lf 9298023787849274884120) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 1004423673115541524) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314408036) (lf 14093713490) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211591)) (node (node (lf 8117288054694580748428) (lf 117653515960364) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328519691862294538) (lf 909835982755938374) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121147447) (lf 108858899759174) (lf 8121147447) (lf 8121147447)) (lf 3391869))) (node (node (node (lf 9740205143286557491204) (lf 1080963977066709046) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176664260750) (lf 109963377180726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191327264458147414166) (lf 108861046964236) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2105535)) (node (node (lf 5570207763) (lf 9664036880) (lf 5570207763) (lf 5570207763)) (node (lf 102816351084699) (lf 136355548954736) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 16375513126) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 10805780629) (lf 1116978477548273692) (lf 10805780629) (lf 10805780629)) (node (lf 1630403) (lf 14966898758) (lf 1630403) (lf 1630403)) (node (lf 8855513644349823500462) (lf 118760543928358) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195219)) (node (node (lf 86441664369572614215221262) (lf 1135012667535654956) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 61028197556295) (lf 115455701016658) (lf 61028197556295) (lf 61028197556295)) (lf 1693419988264583272) (lf 819744752043212816)))) (node (node (node (node (lf 548869) (lf 819744752848519196) (lf 548869) (lf 548869)) (node (lf 10805813393) (lf 837765192095268910) (lf 10805813393) (lf 10805813393)) (node (lf 1974417) (lf 891794094777597960) (lf 1974417) (lf 1974417)) (lf 16846315707)) (node (node (lf 24740152582155) (lf 13825064995) (lf 24740152582155) (lf 24740152582155)) (node (lf 1089971177395601554) (lf 7600959383852160712768) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439179) (lf 103364025614356) (lf 121510733439179) (lf 121510733439179)) (lf 17249050817)) (node (node (lf 29138736029701) (lf 1134986279256752144) (lf 29138736029701) (lf 29138736029701)) (node (lf 35738221977645) (lf 14967046152) (lf 35738221977645) (lf 35738221977645)) (node (lf 135255904018630) (lf 11946262578) (lf 135255904018630) (lf 135255904018630)) (lf 3326259)) (node (node (lf 1286173) (lf 8855301932278463594524) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 16376127604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880275) (lf 891816087292264508) (lf 16577880275) (lf 16577880275)) (lf 3342691))) (node (node (node (lf 1597579) (lf 10939433004) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 963870381587218484) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 882798990016725000) (lf 981902380672499858) (lf 981902380672499858)) (lf 114852675792886373586534460)) (node (node (lf 5301739535) (lf 1080983768276009050) (lf 5301739535) (lf 5301739535)) (node (lf 11437512784544503480342) (lf 8043744296414825070664) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 68725718556701) (lf 7748515297854340235284) (lf 68725718556701) (lf 68725718556701)) (lf 3293449)) (node (node (lf 1677910035) (lf 83568521216024) (lf 1677910035) (lf 1677910035)) (node (lf 1135012671898730652) (lf 765693306889125908) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040943819) (lf 13154189380) (lf 16040943819) (lf 16040943819)) (lf 3440961)) (node (node (lf 121508719730843) (lf 131951865233436) (lf 121508719730843) (lf 121508719730843)) (node (lf 57729259970569) (lf 103361341546556) (lf 57729259970569) (lf 57729259970569)) (node (lf 112434676543674628493180980) (lf 1098997069488488516) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3277173))) (node (node (node (lf 2617319431) (lf 119857706909748) (lf 2617319431) (lf 2617319431)) (node (lf 1351112876580225036) (lf 13825065012) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 47834326425623) (lf 14496399368) (lf 47834326425623) (lf 47834326425623)) (lf 1056863)) (node (node (lf 1224996691971768328) (lf 83572547584016) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 33539064487979) (lf 14630469716) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 1098959680724336660) (lf 843877) (lf 843877)) (lf 3408153)) (node (node (lf 1253401) (lf 10201235480) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705601568) (lf 778278) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211023) (lf 1769576) (lf 7584211023) (lf 7584211023)) (lf 3162443)) (node (node (lf 8117414157133615890572) (lf 963870381587218476) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129207314800843) (lf 990900776048754758) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130775) (lf 118761349513298) (lf 16712130775) (lf 16712130775)) (lf 3506557))) (node (node (node (lf 2885787659) (lf 13087752250) (lf 2885787659) (lf 2885787659)) (node (lf 1581201) (lf 131953610063926) (lf 1581201) (lf 1581201)) (node (lf 136903762043081) (lf 9396092940) (lf 136903762043081) (lf 136903762043081)) (lf 2056383)) (node (node (lf 10403094675) (lf 95667175669776) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 1826879) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 108863060230186) (lf 1990819) (lf 1990819)) (lf 3522847)) (node (node (lf 972865490711134356) (lf 864776894657495068) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 55531042054213) (lf 14094426194) (lf 55531042054213) (lf 55531042054213)) (node (lf 13577380161132323242088) (lf 6936777505910978658346) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408215)) (node (node (lf 1826977) (lf 13422362668) (lf 1826977) (lf 1826977)) (node (lf 100949364644899552838074382) (lf 14496366687) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16712130805) (lf 10939924496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10940022812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864779649611399312) (lf 7600923345159537033262) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 50033618231379) (lf 81370839941128) (lf 50033618231379) (lf 50033618231379)) (lf 9298289549712696230074)) (node (node (lf 9887652990688889487364) (lf 117660831105108) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325524299827) (lf 113262583201856) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410684874907) (lf 115458653700116) (lf 120410684874907) (lf 120410684874907)) (lf 3162371)) (node (node (lf 83418980732527781374738436) (lf 136349106503696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723839311917) (lf 12818939916) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642341) (lf 111063291478076) (lf 66528037642341) (lf 66528037642341)) (lf 3408183)) (node (node (lf 51131384569877) (lf 900805693018800156) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023109831) (lf 93465468461098) (lf 127008023109831) (lf 127008023109831)) (node (lf 16309182643) (lf 118759873151036) (lf 16309182643) (lf 16309182643)) (lf 3178861))) (node (node (node (lf 1089541) (lf 1597484) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 900822184887795764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132995625029) (lf 891816085010481160) (lf 51132995625029) (lf 51132995625029)) (lf 141304224719069)) (node (node (lf 13892722831) (lf 16644333688) (lf 13892722831) (lf 13892722831)) (node (lf 1581239) (lf 136352864600136) (lf 1581239) (lf 1581239)) (node (lf 16980353243) (lf 9002893894868871446548) (lf 16980353243) (lf 16980353243)) (lf 3326221)) (node (node (lf 5838659603) (lf 864774695634239512) (lf 5838659603) (lf 5838659603)) (node (lf 532543) (lf 1004410478975811604) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 13288407110) (lf 15772246187) (lf 15772246187)) (lf 3547567)) (node (node (lf 103914654638221) (lf 900815587817930796) (lf 103914654638221) (lf 103914654638221)) (node (lf 14564270277) (lf 1004418178778546244) (lf 14564270277) (lf 14564270277)) (node (lf 1135043461982863588) (lf 1098986069003403332) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3408249))) (node (node (node (lf 13355901063) (lf 138549404860468) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 14362001460) (lf 25841409253391) (lf 25841409253391)) (node (lf 135804250415315) (lf 81373255860236) (lf 135804250415315) (lf 135804250415315)) (lf 974959)) (node (node (lf 10805715085) (lf 85771570872336) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550665754) (lf 16912449620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 12616957990) (lf 1925349) (lf 1925349)) (lf 3522841)) (node (node (lf 10330320810210796666888) (lf 119856968712216) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581217) (lf 12819251250) (lf 1581217) (lf 1581217)) (node (lf 16175194343) (lf 14764834908) (lf 16175194343) (lf 16175194343)) (lf 3293515)) (node (node (lf 778273) (lf 12482723884) (lf 778273) (lf 778273)) (node (lf 1663117) (lf 118760812568650) (lf 1663117) (lf 1663117)) (node (lf 16577781975) (lf 1098993765584797778) (lf 16577781975) (lf 16577781975)) (lf 3408255))) (node (node (node (lf 5033385995) (lf 927847087293972544) (lf 5033385995) (lf 5033385995)) (node (lf 1466419) (lf 8043645209526441345082) (lf 1466419) (lf 1466419)) (node (lf 136354006221000) (lf 6936777489418304241676) (lf 136354006221000) (lf 136354006221000)) (lf 1958111)) (node (node (lf 14161207443) (lf 9664102416) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 81370235961352) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 120957688315946) (lf 7852597349) (lf 7852597349)) (lf 3326247)) (node (node (lf 6107389979) (lf 1134992876326256668) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 1769663) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1657395039200706664) (lf 846770195682263082) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3391835)) (node (node (lf 1826971) (lf 113255335444524) (lf 1826971) (lf 1826971)) (node (lf 16040714439) (lf 134155385634932) (lf 16040714439) (lf 16040714439)) (lf 16712114393) (lf 1116982327450206224)))) (node (node (node (node (lf 1335429) (lf 1116982328255512604) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 113261375242286) (lf 417827) (lf 417827)) (node (lf 102157552558725185994768402) (lf 12616957960) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 68727329366109)) (node (node (lf 86321394720901) (lf 1597524) (lf 86321394720901) (lf 86321394720901)) (node (lf 11363716799950764785684) (lf 119859653066816) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8191345281055680184474) (lf 9932996628) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227907)) (node (node (lf 86321931657349) (lf 7379400274593406222360) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723570810909) (lf 1004418175020449804) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282160193960349040712) (lf 12617318460) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391803)) (node (node (lf 85837127663781805736280076) (lf 9298059818845317169180) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7896134315035445444742) (lf 118759201955890) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 64329148440629) (lf 8117459212916736180292) (lf 64329148440629) (lf 64329148440629)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 138549404860460) (lf 1409392645) (lf 1409392645)) (node (lf 1053944579064422562) (lf 900825483422728244) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 46734814781461) (lf 118760409694216) (lf 46734814781461) (lf 46734814781461)) (lf 1153060609606975708)) (node (node (lf 13892968591) (lf 1117024659922944112) (lf 13892968591) (lf 13892968591)) (node (lf 2039991) (lf 1135020364117213262) (lf 2039991) (lf 2039991)) (node (lf 138553297944732) (lf 8117513229723985657876) (lf 138553297944732) (lf 138553297944732)) (lf 3457297)) (node (node (lf 12282175639) (lf 1080947480969248792) (lf 12282175639) (lf 12282175639)) (node (lf 1581247) (lf 1004418175557320724) (lf 1581247) (lf 1581247)) (node (lf 68726792478765) (lf 13556842570) (lf 68726792478765) (lf 68726792478765)) (lf 3260741)) (node (node (lf 121506572181645) (lf 105557411659820) (lf 121506572181645) (lf 121506572181645)) (node (lf 50033081278475) (lf 107764958167108) (lf 50033081278475) (lf 50033081278475)) (node (lf 138555110105316) (lf 118760544206918) (lf 138555110105316) (lf 138555110105316)) (lf 3539321))) (node (node (node (lf 13745036271621) (lf 107214598209590) (lf 13745036271621) (lf 13745036271621)) (node (lf 11745452175) (lf 16643981364) (lf 11745452175) (lf 11745452175)) (node (lf 135804116164807) (lf 93467883945996) (lf 135804116164807) (lf 135804116164807)) (lf 2105595)) (node (node (lf 1204243) (lf 864770297587662864) (lf 1204243) (lf 1204243)) (node (lf 138001394393267) (lf 138552827412566) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 1769510) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 1261025489527668744) (lf 85765396987932) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 581699) (lf 13154902084) (lf 581699) (lf 581699)) (node (lf 16040943791) (lf 16375513196) (lf 16040943791) (lf 16040943791)) (lf 3457359)) (node (node (lf 188431) (lf 105558753935404) (lf 188431) (lf 188431)) (node (lf 1810573) (lf 111057922941002) (lf 1810573) (lf 1810573)) (node (lf 2039929) (lf 1098999263142936668) (lf 2039929) (lf 2039929)) (lf 3539327))) (node (node (node (lf 11476770955) (lf 12885450816) (lf 11476770955) (lf 11476770955)) (node (lf 32439150206995) (lf 9298023806540972556346) (lf 32439150206995) (lf 32439150206995)) (node (lf 1117012018962432152) (lf 882782499758440460) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 8658067577)) (node (node (lf 7748434236364146507923) (lf 864770298930003984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026781) (lf 6375653384) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 103366038880306) (lf 7852564549) (lf 7852564549)) (lf 3457325)) (node (node (lf 12550643867) (lf 837755298235498524) (lf 12550643867) (lf 12550643867)) (node (lf 1026930679425286276) (lf 14764728412) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852679251) (lf 846774593728774194) (lf 7852679251) (lf 7852679251)) (lf 3277149)) (node (node (lf 8191210140627507527822) (lf 138546787287084) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113813078204559) (lf 9395339272) (lf 113813078204559) (lf 113813078204559)) (lf 8389615707) (lf 89620398637080))))) (node (node (node (node (node (lf 90117) (lf 89620667007004) (lf 90117) (lf 90117)) (node (lf 4362346521) (lf 16643981356) (lf 4362346521) (lf 4362346521)) (node (lf 13893181585) (lf 76972793364488) (lf 13893181585) (lf 13893181585)) (lf 16980599003)) (node (node (lf 13624500363) (lf 13423108168) (lf 13624500363) (lf 13624500363)) (node (lf 133603213598867) (lf 131953878499386) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398212635) (lf 9932423188) (lf 51133398212635) (lf 51133398212635)) (lf 8657969217)) (node (node (lf 46732801122323) (lf 9150485859658302554128) (lf 46732801122323) (lf 46732801122323)) (node (lf 33539064438813) (lf 111057050353672) (lf 33539064438813) (lf 33539064438813)) (node (lf 6912794663) (lf 14496972850) (lf 6912794663) (lf 6912794663)) (lf 3506479)) (node (node (lf 14698111115) (lf 7379562406379015110684) (lf 14698111115) (lf 14698111115)) (node (lf 98530627489893313900199942) (lf 1564780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846332147) (lf 882808888037507132) (lf 16846332147) (lf 16846332147)) (lf 3228003))) (node (node (node (lf 1597575) (lf 102265520603180) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 9298276001523035996206) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 133605092909203) (lf 851976) (lf 133605092909203) (lf 133605092909203)) (lf 114852675792889672658288700)) (node (node (lf 1140973579) (lf 14362894422) (lf 1140973579) (lf 1140973579)) (node (lf 65424633258023) (lf 13422461000) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 972880883537641492) (lf 68725718605909) (lf 68725718605909)) (lf 3350935)) (node (node (lf 85771907383428) (lf 83566373732376) (lf 85771907383428) (lf 85771907383428)) (node (lf 139101174472861) (lf 9932890132) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315742795) (lf 115461874925636) (lf 7315742795) (lf 7315742795)) (lf 3350935)) (node (node (lf 121506572230805) (lf 1116978477548601372) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259987013) (lf 1004413780195098684) (lf 57729259987013) (lf 57729259987013)) (node (lf 64328208916533) (lf 9002956971651933814852) (lf 64328208916533) (lf 64328208916533)) (lf 3482023))) (node (node (node (lf 13221666949) (lf 102265520603188) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723179) (lf 109956800512052) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135043605) (lf 990907372917112840) (lf 64327135043605) (lf 64327135043605)) (lf 1056891)) (node (node (lf 1224988445433233416) (lf 684626311150501904) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2039961) (lf 138552290541646) (lf 2039961) (lf 2039961)) (node (lf 1827035) (lf 1098997066267262996) (lf 1827035) (lf 1827035)) (lf 3293461)) (node (node (lf 14429642887) (lf 900803493995544600) (lf 14429642887) (lf 14429642887)) (node (lf 1441187619047702560) (lf 81371108990996) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 13429734148749317144620) (lf 14093746258) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3227975)) (node (node (lf 8117414157133615939732) (lf 426028) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14698537163) (lf 945864779774967878) (lf 14698537163) (lf 14698537163)) (node (lf 7986667575) (lf 9002956974950468698186) (lf 7986667575) (lf 7986667575)) (lf 3416479))) (node (node (node (lf 9740205143287027277830) (lf 1135007172595253302) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1581231) (lf 113261912113206) (lf 1581231) (lf 1581231)) (node (lf 9076798002144061571222) (lf 115458116829196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056439)) (node (node (lf 3422773267) (lf 1116971880478507024) (lf 3422773267) (lf 3422773267)) (node (lf 138001260109995) (lf 138554572243056) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 97867943788586) (lf 1925315) (lf 1925315)) (lf 3440927)) (node (node (lf 119307817394325) (lf 7379481341585722294300) (lf 119307817394325) (lf 119307817394325)) (node (lf 1663171) (lf 13557555274) (lf 1663171) (lf 1663171)) (node (lf 1974385) (lf 108858899480614) (lf 1974385) (lf 1974385)) (lf 3227987)) (node (node (lf 1319067) (lf 109956800512044) (lf 1319067) (lf 1319067)) (node (lf 43435743043599) (lf 115455969452114) (lf 43435743043599) (lf 43435743043599)) (lf 1693423836756623464) (lf 864780748316999696)))) (node (node (node (node (lf 90119) (lf 864780749122306076) (lf 90119) (lf 90119)) (node (lf 12953329821) (lf 11677368366) (lf 12953329821) (lf 12953329821)) (node (lf 16174882961) (lf 945837291111350280) (lf 16174882961) (lf 16174882961)) (lf 16846250203)) (node (node (lf 24740152582149) (lf 13825761358) (lf 24740152582149) (lf 24740152582149)) (node (lf 1089973376418857106) (lf 109964048269376) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139091) (lf 107762072190996) (lf 138003542139091) (lf 138003542139091)) (lf 17249018097)) (node (node (lf 46732801155093) (lf 117657408552976) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738221977629) (lf 120952655151112) (lf 35738221977629) (lf 35738221977629)) (node (lf 66528037642343) (lf 134152364916786) (lf 66528037642343) (lf 66528037642343)) (lf 3424565)) (node (node (lf 15944730714125) (lf 9150449837458353291292) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486189767) (lf 16375513183) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577880243) (lf 9002956967253887303740) (lf 16577880243) (lf 16577880243)) (lf 3178857))) (node (node (node (lf 1335443) (lf 117658683621420) (lf 1335443) (lf 1335443)) (node (lf 32438747504683) (lf 12214255668) (lf 32438747504683) (lf 32438747504683)) (node (lf 1089988771729391762) (lf 891806189405683720) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 139105067245789)) (node (node (lf 5301985295) (lf 1135026963804553306) (lf 5301985295) (lf 5301985295)) (node (lf 12282388631) (lf 117661166649416) (lf 12282388631) (lf 12282388631)) (node (lf 1567320846287716436) (lf 972885281584218132) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3326217)) (node (node (lf 1677910023) (lf 981868287690637336) (lf 1677910023) (lf 1677910023)) (node (lf 1135012671898730652) (lf 801722103908155412) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040943787) (lf 13154222148) (lf 16040943787) (lf 16040943787)) (lf 3473729)) (node (node (lf 88521223348365) (lf 136349911810076) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512069) (lf 891820484734795844) (lf 13490512069) (lf 13490512069)) (node (lf 139104933028083) (lf 990899677141106756) (lf 139104933028083) (lf 139104933028083)) (lf 3309941))) (node (node (node (lf 4764803079) (lf 1335348) (lf 4764803079) (lf 4764803079)) (node (lf 1351139265865949226) (lf 1080977167783411764) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12618104422856248672278) (lf 120953259130888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1007735)) (node (node (lf 9731956877) (lf 702640710196887568) (lf 9731956877) (lf 9731956877)) (node (lf 32439015923739) (lf 1135026961187029076) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 1098959680724369428) (lf 942181) (lf 942181)) (lf 3424537)) (node (node (lf 13745439023113) (lf 1080947480969510936) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441222253865320480) (lf 1826854) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7584210991) (lf 1769580) (lf 7584210991) (lf 7584210991)) (lf 3195211)) (node (node (lf 270363) (lf 12214255660) (lf 270363) (lf 270363)) (node (lf 8634058124478159274122) (lf 108858631249990) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130743) (lf 1098997070428012626) (lf 16712130743) (lf 16712130743)) (lf 3539325))) (node (node (node (lf 5033271307) (lf 1080966176089964602) (lf 5033271307) (lf 5033271307)) (node (lf 1974465) (lf 136351656640566) (lf 1974465) (lf 1974465)) (node (lf 119311441666201) (lf 9396125708) (lf 119311441666201) (lf 119311441666201)) (lf 2023663)) (node (node (lf 12013707411) (lf 837748699420852240) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 1564767) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 111062083518506) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 1269787) (lf 900805692213329948) (lf 1269787) (lf 1269787)) (node (lf 11953868501719538221060) (lf 14093639762) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1657386792662171752) (lf 7231970447087142141994) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3424599)) (node (node (lf 1269911) (lf 1080973869248479276) (lf 1269911) (lf 1269911)) (node (lf 13893198023) (lf 14967046248) (lf 13893198023) (lf 13893198023)) (lf 16712130777) (lf 9664225296)))) (node (node (node (node (lf 1106053) (lf 10469531676) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 105564793733166) (lf 1335331) (lf 1335331)) (node (lf 47834460741651) (lf 311304) (lf 47834460741651) (lf 47834460741651)) (lf 2072701)) (node (node (lf 9887652997285959254020) (lf 688163) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64324987412501) (lf 12885590080) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855771) (lf 14496727060) (lf 138003407855771) (lf 138003407855771)) (lf 3187075)) (node (node (lf 83418980840614172431630340) (lf 138548129792016) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723839311901) (lf 9396019212) (lf 68723839311901) (lf 68723839311901)) (node (lf 66527500738633) (lf 115461338054716) (lf 66527500738633) (lf 66527500738633)) (lf 3424567)) (node (node (lf 51131384569869) (lf 8043681221830785957916) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393151111) (lf 882803389875388466) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224480056519836713138) (lf 1098997068951617596) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3244397))) (node (node (node (lf 872488965) (lf 131952334995500) (lf 872488965) (lf 872488965)) (node (lf 102816082649227) (lf 12482723892) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045651) (lf 118759872757768) (lf 64327672045651) (lf 64327672045651)) (lf 141304224719037)) (node (node (lf 11745222795) (lf 16644595832) (lf 11745222795) (lf 11745222795)) (node (lf 12953510041) (lf 138551887888456) (lf 12953510041) (lf 12953510041)) (node (lf 14832853149) (lf 972886381095862292) (lf 14832853149) (lf 14832853149)) (lf 3375377)) (node (node (lf 5838921751) (lf 900803493190074392) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 891794096455729172) (lf 516155) (lf 516155)) (node (lf 1126030764498567338) (lf 13288439878) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3178821)) (node (node (lf 121506840682637) (lf 927837185984806956) (lf 121506840682637) (lf 121506840682637)) (node (lf 118760746303684) (lf 118760409915460) (lf 118760746303684) (lf 118760746303684)) (node (lf 138555110105330) (lf 972892981521170502) (lf 138555110105330) (lf 138555110105330)) (lf 3424633))) (node (node (node (lf 108861718642823) (lf 138551552344116) (lf 108861718642823) (lf 108861718642823)) (node (lf 61026049810471) (lf 1080981565829988404) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441748119) (lf 666609713215078412) (lf 119311441748119) (lf 119311441748119)) (lf 974943)) (node (node (lf 10805715085) (lf 8855139796094808195088) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550600218) (lf 119861129461846) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 13153894438) (lf 1990885) (lf 1990885)) (lf 3244315)) (node (node (lf 1261025489527685140) (lf 131951596797976) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 2105537) (lf 14966734898) (lf 2105537) (lf 2105537)) (node (lf 16175194319) (lf 134155183489116) (lf 16175194319) (lf 16175194319)) (lf 3342667)) (node (node (lf 221207) (lf 1116994970222805036) (lf 221207) (lf 221207)) (node (lf 14832722117) (lf 122610043666506) (lf 14832722117) (lf 14832722117)) (node (lf 16577781943) (lf 120960775422044) (lf 16577781943) (lf 16577781943)) (lf 3441023))) (node (node (node (lf 5033517067) (lf 981890282822516800) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 105565599039546) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311374549144) (lf 972880883000770572) (lf 119311374549144) (lf 119311374549144)) (lf 1958079)) (node (node (lf 12013756563) (lf 7896026197850478526480) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 1564680) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 11409358890) (lf 7047258181) (lf 7047258181)) (lf 3162411)) (node (node (lf 85232590957988797898440714) (lf 100066027552796) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 15369576645) (lf 1769567) (lf 15369576645) (lf 15369576645)) (node (lf 1974511) (lf 7305793452179133595690) (lf 1974511) (lf 1974511)) (lf 3490139)) (node (node (lf 1237135) (lf 13825065004) (lf 1237135) (lf 1237135)) (node (lf 13893165199) (lf 120953259155548) (lf 13893165199) (lf 13893165199)) (lf 17249018073) (lf 1134996725959720976)))) (node (node (node (node (lf 1597573) (lf 1134996726765027356) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 11677630510) (lf 1400995) (lf 1400995)) (node (lf 102158438002440724053245970) (lf 13153894408) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 68727329366077)) (node (node (lf 10537279629) (lf 136352529055828) (lf 10537279629) (lf 10537279629)) (node (lf 1387172460461703188) (lf 131954281152576) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 9224371956933029675162) (lf 134150351650836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3285391)) (node (node (lf 702645114753925252) (lf 7600761203478323494936) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 68723570745373) (lf 122610043158540) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196222757368004680) (lf 12617351228) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3440955)) (node (node (lf 85837127663780156267462668) (lf 113260167282716) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486430125394151096454) (lf 122610043469874) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727597867093) (lf 891820485607211076) (lf 68727597867093) (lf 68727597867093)) (lf 3375473))) (node (node (node (lf 4630618117) (lf 138551552344108) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 105558753935412) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327135158293) (lf 990899676335603720) (lf 64327135158293) (lf 64327135158293)) (lf 1153060609606975676)) (node (node (lf 7600842263877932630150) (lf 1135039058432458864) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711606425) (lf 117661569302606) (lf 16711606425) (lf 16711606425)) (node (lf 1826911) (lf 945837292588253204) (lf 1826911) (lf 1826911)) (lf 3490065)) (node (node (lf 14429659287) (lf 102264782405656) (lf 14429659287) (lf 14429659287)) (node (lf 1564859) (lf 118757188689940) (lf 1564859) (lf 1564859)) (node (lf 62129722662957) (lf 134153975529546) (lf 62129722662957) (lf 62129722662957)) (lf 3293509)) (node (node (lf 121508719730837) (lf 109955995041836) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175328519692063694914) (lf 107759119622212) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2023543) (lf 118760544239686) (lf 2023543) (lf 2023543)) (lf 3187075))) (node (node (node (lf 40133315338245) (lf 981884785264377910) (lf 40133315338245) (lf 40133315338245)) (node (lf 16040452267) (lf 16912449588) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 97865930522636) (lf 118211661586583) (lf 118211661586583)) (lf 2105591)) (node (node (lf 1543675923) (lf 900799095143497744) (lf 1543675923) (lf 1543675923)) (node (lf 103916399583387) (lf 131956025983066) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 14764703782) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 10268893333) (lf 900805692213264412) (lf 10268893333) (lf 10268893333)) (node (lf 614467) (lf 13154115652) (lf 614467) (lf 614467)) (node (lf 16040911055) (lf 882808885621522470) (lf 16040911055) (lf 16040911055)) (lf 3490127)) (node (node (lf 778263) (lf 12885426220) (lf 778263) (lf 778263)) (node (lf 14832672909) (lf 118761349439570) (lf 14832672909) (lf 14832672909)) (node (lf 13872528070710259515496) (lf 134148204101736) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1335363))) (node (node (node (lf 11476787339) (lf 13087801408) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 109963645616186) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136354006106264) (lf 972886380558991372) (lf 136354006106264) (lf 136354006106264)) (lf 8658067569)) (node (node (lf 1220629) (lf 105562780467216) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 93464864047112) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 107764085456946) (lf 16443547845) (lf 16443547845)) (lf 3359023)) (node (node (lf 14698127515) (lf 102265050841116) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 14967079004) (lf 1630279) (lf 1630279)) (node (lf 7852679219) (lf 7305793462074738245692) (lf 7852679219) (lf 7852679219)) (lf 3318163)) (node (node (lf 2214830105) (lf 14362001452) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 882782497342062600) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8389615675) (lf 13087473688))))) (node (node (node (node (node (lf 155653) (lf 107212853051420) (lf 155653) (lf 155653)) (node (lf 4362346513) (lf 16912449580) (lf 4362346513) (lf 4362346513)) (node (lf 1974473) (lf 9932275720) (lf 1974473) (lf 1974473)) (lf 16980598971)) (node (node (lf 7453250302387237781643) (lf 13422362691) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837769598262853778) (lf 136351925076026) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 50033349713947) (lf 93468420816916) (lf 50033349713947) (lf 50033349713947)) (lf 17249050873)) (node (node (lf 29139004497941) (lf 113259361976336) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723570860077) (lf 115455096930312) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911047) (lf 120958225186866) (lf 16040911047) (lf 16040911047)) (lf 3522863)) (node (node (lf 14698373275) (lf 864776895999770652) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 884831) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443662547) (lf 9002893916859104002108) (lf 16443662547) (lf 16443662547)) (lf 3260771))) (node (node (node (lf 1204363) (lf 107214866432044) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 837769590141796404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133605361344659) (lf 884744) (lf 133605361344659) (lf 133605361344659)) (lf 114852675792889672121417788)) (node (node (lf 1140973575) (lf 14631067738) (lf 1140973575) (lf 1140973575)) (node (lf 65424633159703) (lf 1117002666804412488) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398294557) (lf 9002857866071852417044) (lf 51133398294557) (lf 51133398294557)) (lf 3178761)) (node (node (lf 85772108734596) (lf 864774695634173976) (lf 85772108734596) (lf 85772108734596)) (node (lf 105565801365660) (lf 14966489108) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315742763) (lf 14497120324) (lf 7315742763) (lf 7315742763)) (lf 3375425)) (node (node (lf 103914386186381) (lf 117658213859356) (lf 103914386186381) (lf 103914386186381)) (node (lf 40136939708425) (lf 990895278490615868) (lf 40136939708425) (lf 40136939708425)) (node (lf 112434676557187077582389332) (lf 990910678431400004) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3506545))) (node (node (node (lf 107762072780933) (lf 105564055535668) (lf 107762072780933) (lf 107762072780933)) (node (lf 59926403964941) (lf 13422362676) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761367) (lf 1098993765584617480) (lf 1761367) (lf 1761367)) (lf 1056887)) (node (node (lf 1224996691971784716) (lf 684626311687372816) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 136352328237208) (lf 9298276019115222040654) (lf 136352328237208) (lf 136352328237208)) (node (lf 1827031) (lf 990873288862040084) (lf 1827031) (lf 1827031)) (lf 3326229)) (node (node (lf 14429905047) (lf 109961363914776) (lf 14429905047) (lf 14429905047)) (node (lf 1441222253865320508) (lf 516134) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 13429788191944845590572) (lf 134154512400466) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293511)) (node (node (lf 8117414157133615939724) (lf 131948911951916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15772377291) (lf 118760544133190) (lf 15772377291) (lf 15772377291)) (node (lf 16712130803) (lf 118760812675146) (lf 16712130803) (lf 16712130803)) (lf 3441021))) (node (node (node (lf 9740205143287027277828) (lf 864793393975787578) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1433745) (lf 12214501430) (lf 1433745) (lf 1433745)) (node (lf 9076798002144061472918) (lf 14496661516) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056431)) (node (node (lf 5570453523) (lf 1134986279256424464) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109979) (lf 138555109113976) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 103365502009386) (lf 1925283) (lf 1925283)) (lf 3473695)) (node (node (lf 14563877013) (lf 95667980976156) (lf 14563877013) (lf 14563877013)) (node (lf 1728707) (lf 13556768842) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 14496366630) (lf 62129856946281) (lf 62129856946281)) (lf 3277139)) (node (node (lf 1319063) (lf 963880277192015916) (lf 1319063) (lf 1319063)) (node (lf 12322920488879339945998) (lf 120960775348316) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1693423836756607080) (lf 981874338628845584)))) (node (node (node (node (lf 155659) (lf 900805692213190684) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 1080959575597154350) (lf 10805780625) (lf 10805780625)) (node (lf 131955221397648) (lf 118757188075528) (lf 131955221397648) (lf 131955221397648)) (lf 16846250171)) (node (node (lf 24740957921293) (lf 13825065027) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929061901273685835922) (lf 9298059838636526469184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 108861583835156) (lf 121510733439131) (lf 121510733439131)) (lf 17249018049)) (node (node (lf 46732801187861) (lf 119856431841296) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723839311925) (lf 6980100104) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129454243913) (lf 107764756545596) (lf 62129454243913) (lf 62129454243913)) (lf 3506485)) (node (node (lf 33537050976269) (lf 9298023790048298139676) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023060679) (lf 16376389748) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846315731) (lf 990910677894529084) (lf 16846315731) (lf 16846315731)) (lf 3211625))) (node (node (node (lf 1597587) (lf 119857706909740) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 1080963973643681844) (lf 58827831877675) (lf 58827831877675)) (node (lf 1089990970752647314) (lf 93465468026888) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 139105067245757)) (node (node (lf 9731956875) (lf 16107462768) (lf 9731956875) (lf 9731956875)) (node (lf 16577388723) (lf 119860189937736) (lf 16577388723) (lf 16577388723)) (node (lf 1567303803656110108) (lf 8117450179329202356244) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3178765)) (node (node (lf 3691192343) (lf 10200907800) (lf 3691192343) (lf 3691192343)) (node (lf 138551351550108) (lf 846758100181942292) (lf 138551351550108) (lf 138551351550108)) (node (lf 16846250187) (lf 134153572876356) (lf 16846250187) (lf 16846250187)) (lf 3506497)) (node (node (lf 103914654638229) (lf 138548935098396) (lf 103914654638229) (lf 103914654638229)) (node (lf 119310502125765) (lf 909834883244310596) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104933028069) (lf 9003002007648207601732) (lf 139104933028069) (lf 139104933028069)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 1597492) (lf 4765048839) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 688180) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12618104422856248573974) (lf 1098999263142838280) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1007727)) (node (node (lf 9731956877) (lf 7084252365015470014480) (lf 9731956877) (lf 9731956877)) (node (lf 67623924949019) (lf 16107044948) (lf 67623924949019) (lf 67623924949019)) (node (lf 106994141370981130044981282) (lf 11408850982) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473689)) (node (node (lf 18143619751945) (lf 1116976278525345816) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581245) (lf 12819185706) (lf 1581245) (lf 1581245)) (node (lf 7449731119) (lf 16376332404) (lf 7449731119) (lf 7449731119)) (lf 3244363)) (node (node (lf 270359) (lf 864793387331960876) (lf 270359) (lf 270359)) (node (lf 1663173) (lf 108858899685446) (lf 1663173) (lf 1663173)) (node (lf 16577880279) (lf 990907373722501202) (lf 16577880279) (lf 16577880279)) (lf 3359103))) (node (node (node (lf 2885804043) (lf 1116994973108994106) (lf 2885804043) (lf 2885804043)) (node (lf 1974417) (lf 7379562422871689527354) (lf 1974417) (lf 1974417)) (node (lf 136903762043033) (lf 134149814779916) (lf 136903762043033) (lf 136903762043033)) (lf 2023647)) (node (node (lf 14161191059) (lf 864770297587728400) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 14967046207) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 115460130095146) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 3959660571) (lf 10469408796) (lf 3959660571) (lf 3959660571)) (node (lf 11953940559313576148996) (lf 14966997074) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1657395039200723052) (lf 7305757423382114566186) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3473751)) (node (node (lf 1269903) (lf 1117002666804314156) (lf 1269903) (lf 1269903)) (node (lf 16040714443) (lf 14496399455) (lf 16040714443) (lf 16040714443)) (lf 141303956283609) (lf 13087408144)))) (node (node (node (node (lf 1138821) (lf 13087506460) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 7600959373956556062766) (lf 319523) (lf 319523)) (node (lf 63227757748243) (lf 11408850952) (lf 63227757748243) (lf 63227757748243)) (lf 68727732084845)) (node (node (lf 86321394720907) (lf 1335380) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299797) (lf 1135012667535818816) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407790235) (lf 120956211920916) (lf 138003407790235) (lf 138003407790235)) (lf 3195139)) (node (node (lf 83418980840616371454885892) (lf 702645107706527768) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538661785629) (lf 14966423564) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642313) (lf 14497054780) (lf 66528037642313) (lf 66528037642313)) (lf 3522871)) (node (node (lf 85835946946058649289785356) (lf 109961632350236) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127008023044231) (lf 891810589130145842) (lf 127008023044231) (lf 127008023044231)) (node (lf 2007157) (lf 1098981670956924988) (lf 2007157) (lf 2007157)) (lf 3309933))) (node (node (node (lf 1409359877) (lf 136350381572140) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 1080966172666970164) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995624981) (lf 990895278289027080) (lf 51132995624981) (lf 51132995624981)) (lf 141304224522429)) (node (node (lf 13892706443) (lf 16912769148) (lf 13892706443) (lf 13892706443)) (node (lf 16711688375) (lf 9298276015816687157320) (lf 16711688375) (lf 16711688375)) (node (lf 139103053766813) (lf 891794097059708948) (lf 139103053766813) (lf 139103053766813)) (lf 3408145)) (node (node (lf 10268893331) (lf 83568521281560) (lf 10268893331) (lf 10268893331)) (node (lf 516151) (lf 909808494965243924) (lf 516151) (lf 516151)) (node (lf 68727060930667) (lf 134153707094086) (lf 68727060930667) (lf 68727060930667)) (lf 3195205)) (node (node (lf 121508719763613) (lf 11677319212) (lf 121508719763613) (lf 121508719763613)) (node (lf 1663051) (lf 122610043617348) (lf 1663051) (lf 1663051)) (node (lf 136355885498596) (lf 8117513257211776352326) (lf 136355885498596) (lf 136355885498596)) (lf 3449251))) (node (node (node (lf 13745036271623) (lf 837769597188259894) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142328850567594852366) (lf 14630469684) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415303) (lf 972858892767887372) (lf 135804250415303) (lf 135804250415303)) (lf 909407)) (node (node (lf 1187981) (lf 79168327221264) (lf 1187981) (lf 1187981)) (node (lf 103916399648939) (lf 131955757547606) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 13288128550) (lf 1876163) (lf 1876163)) (lf 3391773)) (node (node (lf 1261021641035644936) (lf 136349643374616) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 17248559265) (lf 12819333180) (lf 17248559265) (lf 17248559265)) (node (lf 16175194287) (lf 884840) (lf 16175194287) (lf 16175194287)) (lf 3359055)) (node (node (lf 221199) (lf 1135009369000722476) (lf 221199) (lf 221199)) (node (lf 1810629) (lf 990902975072010314) (lf 1810629) (lf 1810629)) (node (lf 16577650871) (lf 1098999269853921372) (lf 16577650871) (lf 16577650871)) (lf 3473791))) (node (node (node (lf 9597722763) (lf 12885426211) (lf 9597722763) (lf 9597722763)) (node (lf 30240126951443) (lf 8855301948771138011194) (lf 30240126951443) (lf 30240126951443)) (node (lf 136354006220952) (lf 846753703007846412) (lf 136354006220952) (lf 136354006220952)) (lf 9445859000902036996286)) (node (node (lf 14161240211) (lf 100065222246416) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026805) (lf 778248) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852630117) (lf 11409391658) (lf 7852630117) (lf 7852630117)) (lf 3309867)) (node (node (lf 10537361555) (lf 7084387479601361141788) (lf 10537361555) (lf 10537361555)) (node (lf 13490495621) (lf 1827032) (lf 13490495621) (lf 13490495621)) (node (lf 2105585) (lf 882798992432857130) (lf 2105585) (lf 2105585)) (lf 3178845)) (node (node (lf 1564823) (lf 688172) (lf 1564823) (lf 1564823)) (node (lf 16040714383) (lf 120953527591004) (lf 16040714383) (lf 16040714383)) (lf 1153058410315284696) (lf 89620398571544)))) (node (node (node (node (lf 1138823) (lf 10939170860) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 131953073193006) (lf 1466531) (lf 1466531)) (node (lf 102158438020455122562727954) (lf 13288128520) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 68727329235005)) (node (node (lf 10537246853) (lf 138551552344148) (lf 10537246853) (lf 10537246853)) (node (lf 1387172460931489812) (lf 136352327729216) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 9224371956933029609626) (lf 846758097832951828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293443)) (node (node (lf 702645114753925252) (lf 85772107743256) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115557187741) (lf 990868890211549196) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925227) (lf 134153036005436) (lf 1925227) (lf 1925227)) (lf 3473723)) (node (node (lf 85837127663781805736230924) (lf 981870486714220572) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466154191170060422) (lf 882808887433527356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727597867061) (lf 972892981386952772) (lf 68727597867061) (lf 68727597867061)) (lf 3408241))) (node (node (node (lf 4630683653) (lf 11678277678) (lf 4630683653) (lf 4630683653)) (node (lf 1053944578863022218) (lf 12885426228) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045637) (lf 107759387836424) (lf 64327672045637) (lf 64327672045637)) (lf 1153060609606779068)) (node (node (lf 1187857) (lf 1135043456478969976) (lf 1187857) (lf 1187857)) (node (lf 1581209) (lf 119860592590926) (lf 1581209) (lf 1581209)) (node (lf 778331) (lf 9002956945263654748180) (lf 778331) (lf 778331)) (lf 3522833)) (node (node (lf 12282159251) (lf 864774696976515096) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 122610043224084) (lf 1564855) (lf 1564855)) (node (lf 68727060930605) (lf 14497235026) (lf 68727060930605) (lf 68727060930605)) (lf 3342661)) (node (node (lf 121508719730829) (lf 113254932578348) (lf 121508719730829) (lf 121508719730829)) (node (lf 12175256455500754599946) (lf 107759388057668) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147507) (lf 990900776652734534) (lf 8121147507) (lf 8121147507)) (lf 3219847))) (node (node (node (lf 40133852274697) (lf 12215148598) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040452239) (lf 102266795671606) (lf 16040452239) (lf 16040452239)) (node (lf 135804116066455) (lf 103363488743436) (lf 135804116066455) (lf 135804116066455)) (lf 2105583)) (node (node (lf 1812111379) (lf 927820693310373904) (lf 1812111379) (lf 1812111379)) (node (lf 138001394393259) (lf 136354072559706) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892547) (lf 852006) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 119307280507029) (lf 85767544471580) (lf 119307280507029) (lf 119307280507029)) (node (lf 680003) (lf 14966882372) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 891816085010481190) (lf 16040911023) (lf 16040911023)) (lf 3539279)) (node (node (lf 516111) (lf 1080969471201902636) (lf 516111) (lf 516111)) (node (lf 120959836651660) (lf 122610043732050) (lf 120959836651660) (lf 120959836651660)) (lf 13872528070710259515496) (lf 89619861700624))) (node (node (node (lf 13624270987) (lf 1080969474624847936) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 113262180548666) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 891789699013197836) (lf 1794139) (lf 1794139)) (lf 8658067521)) (node (node (lf 29138736029715) (lf 9298023783451228373008) (lf 29138736029715) (lf 29138736029715)) (node (lf 33539064504365) (lf 105015977410568) (lf 33539064504365) (lf 33539064504365)) (node (lf 16376438980) (lf 108863597101106) (lf 16376438980) (lf 16376438980)) (lf 3408175)) (node (node (lf 12550627475) (lf 8855274910680699322396) (lf 12550627475) (lf 12550627475)) (node (lf 47834058006599) (lf 1564776) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255332403) (lf 7748515319844572790844) (lf 8255332403) (lf 8255332403)) (lf 3514795)) (node (node (lf 2214830097) (lf 14630469676) (lf 2214830097) (lf 2214830097)) (node (lf 1695945) (lf 891789696731021320) (lf 1695945) (lf 1695945)) (lf 8255135803) (lf 1080953530968047640))))) (node (node (node (node (node (lf 286725) (lf 89620667072540) (lf 286725) (lf 286725)) (node (lf 10805813401) (lf 1135043453861691436) (lf 10805813401) (lf 10805813401)) (node (lf 1646737) (lf 882786895388639240) (lf 1646737) (lf 1646737)) (lf 16846315739)) (node (node (lf 1155085) (lf 13423370312) (lf 1155085) (lf 1155085)) (node (lf 1089973376620322978) (lf 138550948364346) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825608357357961242) (lf 97866467393556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050865)) (node (node (lf 46731190542357) (lf 9664364560) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860061) (lf 14496292872) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781959) (lf 11946229810) (lf 16577781959) (lf 16577781959)) (lf 3162419)) (node (node (lf 8043618171440365453450) (lf 105563585773596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821732469624815622) (lf 1826924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443662515) (lf 8117459208518689669180) (lf 16443662515) (lf 16443662515)) (lf 3309923))) (node (node (node (lf 1335435) (lf 105564055535660) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 100061195714612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1089990970954113218) (lf 16375513096) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 114852565098911132447113276)) (node (node (lf 3154255887) (lf 14631329882) (lf 3154255887) (lf 3154255887)) (node (lf 11437512784544503578646) (lf 1135017065582329928) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 68725718605853) (lf 7305793440084505690132) (lf 68725718605853) (lf 68725718605853)) (lf 3211529)) (node (node (lf 1237015) (lf 900803493190008856) (lf 1237015) (lf 1237015)) (node (lf 138551351550138) (lf 81370236108820) (lf 138551351550138) (lf 138551351550138)) (node (lf 7181262891) (lf 120959433146436) (lf 7181262891) (lf 7181262891)) (lf 3408193)) (node (node (lf 121506572230797) (lf 119857237147676) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259986953) (lf 105015977771068) (lf 57729259986953) (lf 57729259986953)) (node (lf 112434528969722038816768052) (lf 118760409989188) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3539313))) (node (node (node (lf 1105927) (lf 13086916660) (lf 1105927) (lf 1105927)) (node (lf 59927477723149) (lf 1135017065582231604) (lf 59927477723149) (lf 59927477723149)) (node (lf 65426781003847) (lf 120960775323656) (lf 65426781003847) (lf 65426781003847)) (lf 1056879)) (node (node (lf 1224996691971784712) (lf 684626313834856464) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1531963) (lf 14362001492) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 9003001981259928535060) (lf 1827023) (lf 1827023)) (lf 3375385)) (node (node (lf 7896026202252887867526) (lf 113259898847256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806492703664705601568) (lf 1564710) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584211051) (lf 14765719644) (lf 7584211051) (lf 7584211051)) (lf 3342663)) (node (node (lf 8117414155484147122316) (lf 138546787024940) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14698504331) (lf 122610043633734) (lf 14698504331) (lf 14698504331)) (node (lf 16712130791) (lf 990910679370924114) (lf 16712130791) (lf 16712130791)) (lf 3473789))) (node (node (node (lf 1006739467) (lf 12483584058) (lf 1006739467) (lf 1006739467)) (node (lf 1974447) (lf 117659958689846) (lf 1974447) (lf 1974447)) (node (lf 9076798001593970114710) (lf 120955675049996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056415)) (node (node (lf 10134659219) (lf 7379481334988652527632) (lf 10134659219) (lf 10134659219)) (node (lf 138001260044443) (lf 9298276037806919712880) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990851) (lf 107763548586026) (lf 1990851) (lf 1990851)) (lf 3490079)) (node (node (lf 14563942553) (lf 837755296490618908) (lf 14563942553) (lf 14563942553)) (node (lf 1613893) (lf 14966931530) (lf 1613893) (lf 1613893)) (node (lf 70926084186217) (lf 14496399398) (lf 70926084186217) (lf 70926084186217)) (lf 3293523)) (node (node (lf 1319055) (lf 981894675969933356) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339913230) (lf 122610312216668) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 136905775554777) (lf 9663963152)))) (node (node (node (node (lf 286739) (lf 10469269532) (lf 286739) (lf 286739)) (node (lf 12953329817) (lf 100067235512366) (lf 12953329817) (lf 12953329817)) (node (lf 1728595) (lf 990873288056143880) (lf 1728595) (lf 1728595)) (lf 16846119099)) (node (node (lf 9887580933094851559428) (lf 13826023502) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538661834773) (lf 927847081992372288) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407855819) (lf 111060607123476) (lf 138003407855819) (lf 138003407855819)) (lf 1157563659344281792)) (node (node (lf 46732801122309) (lf 131951059927056) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738221912093) (lf 7248535560) (lf 35738221912093) (lf 35738221912093)) (node (lf 66527500755017) (lf 108864268189756) (lf 66527500755017) (lf 66527500755017)) (lf 3359031)) (node (node (lf 51129237020685) (lf 7600959364060951412764) (lf 51129237020685) (lf 51129237020685)) (node (lf 118210990497927) (lf 14967046182) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846315699) (lf 118759873118268) (lf 16846315699) (lf 16846315699)) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 1335340) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 864793387331960884) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 882808885621522440) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139105067049149)) (node (node (lf 9731956871) (lf 16107724912) (lf 9731956871) (lf 9731956871)) (node (lf 1107989974220161174) (lf 131954818023496) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1567320846287667228) (lf 882786897804951572) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3293453)) (node (node (lf 5838675991) (lf 95667712540696) (lf 5838675991) (lf 5838675991)) (node (lf 1564735) (lf 882786897200971796) (lf 1564735) (lf 1564735)) (node (lf 16846250155) (lf 14497136710) (lf 16846250155) (lf 16846250155)) (lf 3522881)) (node (node (lf 121506840682645) (lf 95661001654316) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564270279) (lf 945863680263340100) (lf 14564270279) (lf 14564270279)) (node (lf 1135043461982863588) (lf 107759388131396) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3375481))) (node (node (node (lf 13355835527) (lf 131952334995508) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 131948912214068) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 7248609288) (lf 119311441748167) (lf 119311441748167)) (lf 1007711)) (node (node (lf 1187983) (lf 702640712344371216) (lf 1187983) (lf 1187983)) (node (lf 94905178124558541550665770) (lf 16643981396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892581) (lf 11945787430) (lf 1892581) (lf 1892581)) (lf 3490073)) (node (node (lf 10330320810210796666888) (lf 1134990677303263256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 17248559293) (lf 14966669354) (lf 17248559293) (lf 17248559293)) (node (lf 16175194347) (lf 14764802140) (lf 16175194347) (lf 16175194347)) (lf 3260747)) (node (node (lf 270351) (lf 900822184887795756) (lf 270351) (lf 270351)) (node (lf 1810635) (lf 945866978798223434) (lf 1810635) (lf 1810635)) (node (lf 16577880247) (lf 9003002015344788996178) (lf 16577880247) (lf 16577880247)) (lf 3383707))) (node (node (node (lf 2885902347) (lf 1135009371618508858) (lf 2885902347) (lf 2885902347)) (node (lf 131954281660560) (lf 864793388674187322) (lf 131954281660560) (lf 131954281660560)) (node (lf 136903761928345) (lf 846753699786440716) (lf 136903761928345) (lf 136903761928345)) (lf 2023615)) (node (node (lf 12013723795) (lf 79170474770448) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 76972189384712) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 14496907306) (lf 7315726437) (lf 7315726437)) (lf 3309863)) (node (node (lf 6107144219) (lf 1080949679992504348) (lf 6107144219) (lf 6107144219)) (node (lf 97926681115941660810297348) (lf 1769535) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1657395039200723048) (lf 846770195413827626) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3490135)) (node (node (lf 1564827) (lf 1135017065582231596) (lf 1564827) (lf 1564827)) (node (lf 13893197967) (lf 14967046252) (lf 13893197967) (lf 13893197967)) (lf 17249018101) (lf 1080953530431176720)))) (node (node (node (node (lf 1204357) (lf 1080953531236483100) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 109962840309806) (lf 352291) (lf 352291)) (node (lf 102158438020456222141603906) (lf 11945787400) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 70926889558125)) (node (node (lf 10537246859) (lf 688195) (lf 10537246859) (lf 10537246859)) (node (lf 1387172460931489842) (lf 117660629778496) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 9224371956933029675210) (lf 9932963860) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3219847)) (node (node (lf 86321931657363) (lf 7084252369413516525592) (lf 86321931657363) (lf 86321931657363)) (node (lf 68723570810925) (lf 882782499154460684) (lf 68723570810925) (lf 68723570810925)) (node (lf 108807751488355205487820872) (lf 120958896275516) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359035)) (node (node (lf 85837127663781805736280084) (lf 9150485866255372320796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489772093634) (lf 909824987639660594) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727329415221) (lf 972886384317087812) (lf 68727329415221) (lf 68727329415221)) (lf 3342701))) (node (node (node (lf 4630585349) (lf 136352529055788) (lf 4630585349) (lf 4630585349)) (node (lf 837765199679471754) (lf 1135009369000722484) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135158341) (lf 103361072824328) (lf 64327135158341) (lf 64327135158341)) (lf 139104664395965)) (node (node (lf 11745222791) (lf 16913031292) (lf 11745222791) (lf 11745222791)) (node (lf 1499289) (lf 13825114190) (lf 1499289) (lf 1499289)) (node (lf 16980353181) (lf 972892978165727252) (lf 16980353181) (lf 16980353181)) (lf 3440913)) (node (node (lf 10268893319) (lf 10200973336) (lf 10268893319) (lf 10268893319)) (node (lf 516143) (lf 1004413777510744084) (lf 516143) (lf 516143)) (node (lf 62129722712109) (lf 14497169482) (lf 62129722712109) (lf 62129722712109)) (lf 3227973)) (node (node (lf 103914386137229) (lf 102258474123308) (lf 103914386137229) (lf 103914386137229)) (node (lf 58829979639883) (lf 990899676537126980) (lf 58829979639883) (lf 58829979639883)) (node (lf 138554908754148) (lf 9002956972751445442630) (lf 138554908754148) (lf 138554908754148)) (lf 3506553))) (node (node (node (lf 40133315338247) (lf 864791194952532022) (lf 40133315338247) (lf 40133315338247)) (node (lf 11142328850567594819598) (lf 16107044916) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441649815) (lf 9395552268) (lf 119311441649815) (lf 119311441649815)) (lf 115457138689183988937637950)) (node (node (lf 1319057) (lf 819734300642869264) (lf 1319057) (lf 1319057)) (node (lf 103916399648923) (lf 136353804124246) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876131) (lf 13556596774) (lf 1876131) (lf 1876131)) (lf 3440925)) (node (node (lf 1261025489527685128) (lf 138548666662936) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 565315) (lf 14966816828) (lf 565315) (lf 565315)) (node (lf 16040943823) (lf 16375513192) (lf 16040943823) (lf 16040943823)) (lf 3440975)) (node (node (lf 778267) (lf 900825483422728236) (lf 778267) (lf 778267)) (node (lf 1613965) (lf 111057654505546) (lf 1613965) (lf 1613965)) (node (lf 9150697582724241866934) (lf 134154915053676) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3506559))) (node (node (node (lf 10403029131) (lf 12886237248) (lf 10403029131) (lf 10403029131)) (node (lf 63225610018867) (lf 9150449853951027707962) (lf 63225610018867) (lf 63225610018867)) (node (lf 1117012018962432152) (lf 7305793435686459179020) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2105473)) (node (node (lf 14161436819) (lf 102264245534736) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026797) (lf 1826824) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693637) (lf 134151828045866) (lf 7315693637) (lf 7315693637)) (lf 3391789)) (node (node (lf 10537361547) (lf 7379535384781250838556) (lf 10537361547) (lf 10537361547)) (node (lf 15369543813) (lf 14765514844) (lf 15369543813) (lf 15369543813)) (node (lf 1990771) (lf 891806191687614506) (lf 1990771) (lf 1990771)) (lf 3244381)) (node (node (lf 1564815) (lf 136347495596076) (lf 1564815) (lf 1564815)) (node (lf 131405532717255) (lf 7248609375) (lf 131405532717255) (lf 131405532717255)) (lf 2056315) (lf 107212584615960)))) (node (node (node (node (lf 1204359) (lf 13086654508) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 136351119769646) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020456222074355730) (lf 1769480) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 68726792364093)) (node (node (lf 702640716170477700) (lf 981902379597906006) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1499191) (lf 138551351017536) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 891794094777745428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3318163)) (node (node (lf 85772108734610) (lf 8855139800492854706200) (lf 85772108734610) (lf 85772108734610)) (node (lf 139101174472891) (lf 76973062479884) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449976939) (lf 108864805060676) (lf 7449976939) (lf 7449976939)) (lf 3506491)) (node (node (lf 86322065875085) (lf 10469670940) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 1004410481660166204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528305913909) (lf 8117513256112264724548) (lf 66528305913909) (lf 66528305913909)) (lf 3441009))) (node (node (node (lf 10000375941) (lf 13087653934) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 1080969471201902644) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 108858899480584) (lf 51132995510293) (lf 51132995510293)) (lf 1139548161054572732)) (node (node (lf 9346855575561) (lf 1135043458626453624) (lf 9346855575561) (lf 9346855575561)) (node (lf 2040001) (lf 131955220676686) (lf 2040001) (lf 2040001)) (node (lf 778327) (lf 990910675210174484) (lf 778327) (lf 778327)) (lf 3178773)) (node (node (lf 14429642899) (lf 105563317338136) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 990873288258060308) (lf 1564847) (lf 1564847)) (node (lf 68726792429613) (lf 120960372670546) (lf 68726792429613) (lf 68726792429613)) (lf 3162439)) (node (node (lf 6936696433977169445004) (lf 5637570604) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328513094792527882) (lf 1099000917779185732) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147479) (lf 9003002008747719229510) (lf 8121147479) (lf 8121147479)) (lf 3375485))) (node (node (node (lf 9740205138888510980100) (lf 13087719478) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384971407) (lf 105565330604086) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571270) (lf 107761535320076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105567)) (node (node (lf 3422724115) (lf 79170474704912) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393243) (lf 138553095848026) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892515) (lf 884774) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 14563877015) (lf 10469343260) (lf 14563877015) (lf 14563877015)) (node (lf 1614019) (lf 13288333382) (lf 1614019) (lf 1614019)) (node (lf 16040714415) (lf 118759872757798) (lf 16040714415) (lf 16040714415)) (lf 3162451)) (node (node (lf 778255) (lf 1116998268757737516) (lf 778255) (lf 778255)) (node (lf 1695823) (lf 990907373118521426) (lf 1695823) (lf 1695823)) (lf 1693423836756623476) (lf 89619861766160))) (node (node (node (lf 11476885643) (lf 1135012670153392192) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 12482936890) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 990910674673303564) (lf 51133398278219) (lf 51133398278219)) (lf 8658034801)) (node (node (lf 46730922074131) (lf 7600959357463881646096) (lf 46730922074131) (lf 46730922074131)) (node (lf 33539064504349) (lf 107758515421192) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274567) (lf 111062620389426) (lf 7047274567) (lf 7047274567)) (lf 3440943)) (node (node (lf 14698111123) (lf 9150422815860589019164) (lf 14698111123) (lf 14698111123)) (node (lf 56630687948871) (lf 852063) (lf 56630687948871) (lf 56630687948871)) (node (lf 7718199347) (lf 972885284268572732) (lf 7718199347) (lf 7718199347)) (lf 3162467)) (node (node (lf 4362346525) (lf 1117012562409111596) (lf 4362346525) (lf 4362346525)) (node (lf 1974479) (lf 909804095508938760) (lf 1974479) (lf 1974479)) (lf 16980599027) (lf 1116982327987077144))))))
set_option maxRecDepth 524288 in
private def p26512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42348c69100213ad61f583ca85a30ccc16842d386660b4a243c4bd090d112e25f844a889b12fc22643e989820fa21f3c4c107cd0ef61ad83bc87830d6c1e043bb86b60eea20ec35d08393a8e10d8ea29d330cec74c412589860492734c4c51cd13a1e19d8e869cff026c73f4e9186ca3a42731c5271cc5394e2c88e529c4f0d5c7134e25843a389271fc3331c7d1ef61ac87bc9bdf12d46f74261867e09821fdc4c707f508de10d82368477086c11d4239843608e224bc4c3092d0f2e1b183ca8b7308742dc42af867a0aba213c365084d0bc619d82f085d70cec17542e986760ba211ec21b047937ae10d8dea850b08741424289843a0a22217c365085d10a61b28428873b0d841ce4467898a119a232c4c508c9118e2628462851b08741464287843a0a1a145c21d051508fe10d823e873f0d841cf439b86c20e6a1cbc361072d0e661b08398885b0d94216445f898a117a230c4c508c1127e261849e8937130c24d44998986126224ec4c309393a361b28e8c9cf3086c73c4e23898a388a71dc21d1c753ace0dd811e8d971ed43654eb183aa0652370c6e103c13abe01e836e9d5b136c2d8476f8efa1dba389c7b50e253aae0bc81be9d53169c1b78ea78e761eaa752c0df13a53a8e12c807b04753a8605b80b3005d0dbe1ab836e9d3f3a7c21d843719553a7e65b84431b3910ae1b2842a9b3f10ec6cf4e9d888610ec6d046dd8e621b7274dc1710bfa10442434e998c0a0baa74bc23505d53a167428d23191610d46934e95898a11c2749c5510a9e13aa3d9c7b50f65373e6638dad0872373a6c5c65b0cc618e24e9c357007a044c626836e88571644215497f93a6262c4bf82f712c1361626285d1071a1192652cca51b1610e46c2442b81ee10aa53bc3b307d60e7a4e9ca7713be0be44e94de5807e3792176c33b05d93a46076842c9d1f131423a4e8d89861314213427b843209ea745c439187129de181830f14ed3a261b280ed08553a1e30282ec9d0b3a14648843119293a1621f84391a7d3a0e1b2842a9c3b01843c7c78f0d531dec35446fb9c3a1bea740c0a704ad39fe1048321096e39ea177c33b05dd39f619d860505dd39ee0bc81c49cf314c4041823c9cef19e42ce86229cd739ac1174e7389e6146a2acc55d0ab213aa1b5c35706d508be10b8069045d369e1d983f1073d365e7398da7074e365a379c2450de539d66f383b29ce70ea41d28db89ce3244404689aa9cdf0ea4279836e9cdb0fb41e54e6b9c261ab2734c13b08c5399e01d8e609ccb078c0f581689cc7085c039822e9cc313dc1b846f389ee14941ab821700d200ec11786f306e11cee3bd873a8d871dec3614e5f8c6e16ca626c73d0d8b1c8c3624c45989a110421a8c44989b310c21d8c4c8c23136426d86109cbb04340cb4e5b8d1218f272cc54b066e029c12a479d8f821f0c3ce43478cfa0d1a72bce470d0a19d2383c7bb0e0d395669584f51a59394e07b842e854f0cd41534e518d4e1cd2727c03706d939361b0804f01720e7a725c4c51be600bc0ba81f89c931f3c37d46d58f861b52723c6010bfe13aa722c5290ac1390e0ea80c49c83180c25a863c9c7f17f40b882d09c7b0cec306854f0ce938ee2c880f7051107262c084eb0b8e16d20e3c1c703c60722718c4cd1c6215123dec503009a0e1a353c7bd0d4d38e630286749c6f1a1c31c4e358c321512719c73f0e6538c63c887bb0efd38be04f819f035607e2716c36d0a8a38ae39b87938f5a1e4a714c61b0b511bce71486f28e931d24714c7bb0e65389e27c803d08860dc2712c58f0c1e0a2a711c5d5028a118a710c0c70f821f0c35a46c18f321b0270ac7490f761ab2707c6cf0efa1eda702c335025a170415485e31bef1c3c3e787ae824b180c24d411f824a005c08f4de580f2027a3a2c74502c2046a3a2c05b03f2056c08d46f18a46151202dc0e901ce07e2004c00900b60f5c01b8d2a8ddb11742eb40078a02001c375c51b0c833854375405b806631aa004c0a70152016c32083d700111a5e263855f07f5002601b800900060f446fb8523077e1d2c34b86ed000e334a320c3d70de118fe31f86590c811bc601b8d288d4708746f2469f8d461bc2349c6ef06f31dec3a2405b814e016c054803318ae381428080070dd61bbc349869f0f161d1470783789c0338043794e1f8cae15bc3e68e1d8f9e1e6a70dc6ed0f7a1d2a70cc7bb0e911cfe349873e800f001c00085010449385e39f8e158f761e2a675c5250a4633aa709c7bb0de5384601281228ecb04ec0fc469b8d361d92707c0090002383627f83848f1b1a5c3c647418d2e1d021bcc037006600d40188c5118be31841af83ab06f213b428d85d918ca382e0b2847a9c131d343d687629c0f0d7c1bc4e05806631a2701c5450e9238063dd87909bff1ef43764dfd81d6048a3a8c69f0ea137ee33f85de9bf31eec3754df787ae34826fac0ed02451ae63d186b89be704fc0a1802e8283050409e802e9be304dc09a802e9bdf180c0bd849a9bdb029c06341dd83ba07542fd82d30c4a1c5c3e787be86930cc41a44deb80f6096411f45b981d60a222d9c5b909a616ca6f4cde906120bd44e84de994e60bf44ed4de7873a0ff41cf4de581d6161c1444de383ca07ac0e24de183ce07b40e24ddf807e048a6eecddd1bbe00cc6284ddf980a377601a803917f1) (q (ReplayFast.packedGroup 6 0x3f2619d833d01ee16441464fc786760cfc7df4fc58b0e0a1a7e1c06901253f0619e833902ca377e2f882c492e306e46ef496792d2259c17d89709f7f01e411b4fbd874e13fc1c3c04b070d3eee19f833904dd3ee62278e889f6f03b40904fb582923ece2ec82c48b4f15ec2d34fb18b0a3a427d7c54b0ad93eb619985fb0f053eae17d81330b8609cc15383470e1e1c927d4c6831da70814769442389b60e6c21184669e2b163c78a4f1781563c5a7d3c13b02d13e9604d820903890dae024803700c239441b54fa3830a183c24d40ad815a02bc0174fa19d7609527cfc16d0bf60b427cec5d3055d3e6e2e1813305513bfe18d822b1dfd3e6609785bf08953e5e389871a9f2b1c643c44f938a9215b27c8c4a7094a2b4262ac12d0b820aa20c8c191032631527c7c53d0c513e360a284669f1716fc2ef49c9825a04bc4e44f8982ea06fa078c0f501e207e27c3c2031f0b0c341a34f83867605e40fc4f8182f20bba7bfc17b078a12727bec05d1e513dc61158f709ef73a9c2d24f4f82663d3a7bcc2f71eef08ac7664f75835a016a7b9c04302413dc61398d689edf1c643934f399e720db278fc3211e3d3bbe2588eee9edb05e47434f6b8b0e16d272ec16f094a39727b4c1ed1d460bba7b3c5fd1e89390e0fe86bb0db6390a7b2c4b702f6180c0e283d109393c8e79180c49e4307f4082805d1e420562736ce6d03293d667ac817f05093d8e02482269ec301740ab4f599c763d641434f5f8a5e08f27aec10503f6065a7adc5f90c493d1e7a381969c4b03ac1458e250b22126a7acc58f09353d5e1398e3e9eab03ac1424f53828a11920eec22b03b93d461b2836309313d161158e591e8a0b4a7a7c5c3054d3d361e38f4b83061272779c01f02351d5e77987569e931b740cc4f478db61c7a7a2c7190df93d0e36586d29e83059408f4f3f809214047164f3d807e027a79dc6b10e793ce628d8f378f1a1cd279ac6cb0e520952799c50707393b0e3018ec29e63134427085b49d9f08ec11b85311d9d3cbe1a481991e5b1b6c3964de78152379a77ec16d1df93cae0ba8177005d3bf61838efc9e5304b40ab4f2782f60712792c5851d113c8e35c86e29e433ba40634f1f82f239f2788c4fb0b691c162a580a70eba1d5435e87050f36396478880c49e3b196c331863c9e3715143cbc6b10f2d3c662e686749e2f15341f24f158b1619d2789c54d04613c46122856c9e1f15ec3744f0d814e152c6f34f0b83da39f2784c16d05f20662783c313068d39be73780c49e0b029c0624f038cd60982780c2291cb13bfe0b68efd8bf60b4a77dc4fb1c0d1d9626287649df319f41a486251def1ea43934ef58232045c0174ef38ed61132778c05d018d3bbe3018eed82f63b0a775c08d1dcd3ba636586b69dcf029c11580c51cb23b9672486b29dc702ac1f34ee18a7a379a76fc60f093d3b7608381529db71ae40624ed98b8604cc2264eb78a923ada76bc0a907ce0e9c2b74ed5814e3b4e1a48ebb01890a0e304817d05060bc2768ce970ad93b3e0c2849c8dc31b5437046dd8dba1f2a766c1710bfa0b4a765c1991cc339840624ec983ce07cc0b44e439c860662763c17b09393b162a483e49d870f0c24e41dd8bf618940ee87bf1c9208c2760c1850c1e12722b8c66b08c915ae2b886470ad53afe0ff8ebd8d060d2275dc6bb0e593ae637c872a9d6f02a41f24ea98f4215ba74dc60309393a5e39787a69d031b3c3964e6f8eaa1aca12bc54d04ad39b60648e618d721b62727c69b0e711e763ce86249c6b026c0e04e2f825e054a716c69d0dc938360f087869bcf03142b686bd0f4d29de27c8ea88fb302a406347d781ee164414547d58026007c09147d3807e38ba3e8c36314ed1f3e1b18e6c8f870d5c71647c189ea38d23ddc4bd1d351ed619f8e968f5b00dc73747a3866e3a021a3c331068d1df61ab8e608ef70d5c727434b86b2383212ac331069508c619b8254842f085c1184773840a37b21c0c35907010e1e1ac838685530cd41544227842a089a112c2150449088e10a822284af0cdc12b43bf86b60efa167c333059d09f610c827c868b0cc41a2434386620d0a398c3611bcd0db61ab836c86e30d5c1b8441b86ba106a1c1c35907050e161ac838487130d641c4441786ba105a20fc35d083d10661ae841887cb13041f246df8e621b7a397c7310e5d1c8639887208e2b1cc438a47058e621c12368c7310da11af639886bc83c31df40f046db8efa1b6a3adc77d0eb51c8e3be87728d771df435d46cf8efa1b3a008c72300211ac639186b08d571c8c35547098e461c2234ec77b0d391abe3bd86ae8ecf1dec3b347a18f461e823acc7a30eb11c063d187008df31e8c37c470b8f6a1c2a3b5c7b50ed51ea63e187c08ee31f0c3b847198f861c6237bc7c30ded1e0e3e787828d431f3c35047558f9e1d5238bc7cf0e2d1c3e3e7870e8f331e643d447798f321de20b9c7ad02e51dde3d687768e9b1eb43a646e98f761ba2348c7bb0d211d7e3dd875e8caf1f5432b47cd8fb2195a3c4c7d10cad1e1e3eb86568f0b1f4c32b47838f9a195a266c78509991e063c184cc8eff1e0426646e98efe1332373c78909991b963c384cc83c31b9c0f046e38dca078236fc6e903c11b4e37181e08d431b7c0f041738da605ca008c6a100211a7634e80108d331a6400846958d2a) (ReplayFast.packedGroup 6 0x2e1c4ce904317022d3c5658b7b01260f345ae40938a4a091403484ef06ae00ec3e08b8d20622db42188e670de61ccc39e8737058e1d7c3588793207e024c2a28b53094e2ee2580c4a715912b2e8218b4f07a62d7401d84ef15960db41d083a3075240dc5804acb8a4a0914034803b159539ce79b8e728f830d5c21e87c11c56399a82dc02502353dee39e86b11fa92fc6130826e966f03ac08d4acb89862cda4cec99d16ce0f545ae8acb15ed2fbe1d4877a966f1cf439b86b10f26024c2a28189088d2b2e5c08acb133a2e1c291806b166e13bc26183a90ef61f0c39e86130d62024c0c484b896830f545ae4acb970e26741ea8247170213bc4ce8b25166e40c42618b5d16da2d5c0dd84b90c2618dc5c68acb168210dc2bc8f7a966f0f5459b4b418bb241745ba4b3780762d72565c65f098a19b459b836d0bea0e845654b3d8a022d2a59bc36d166e0e8474a4b37976a2fc45ee843706e126764ce8b2495970594239499d9682267459e905b20622cdc5f886670cbe130c5ee843308fe18e45658beea0bb0594747505b966e2f4a007c47f06b63fcc3a787510d361b94007841c97cf120c2408e0c9683021c1ee8be7166f059482a499d933a2cdc59ec08707b92cde27d80431c0e0ec45ba499d9d1a021c0f481f109862d0459b81c1167211fc82d905d133a10c4598904d1679417659b8b411d1a2ce423f808d09862cf448684070be23a5282dc47f098627f282cc0eb05153cee7e18f3b0ef91e163d98784870b01342818384a0ab131482a50578d321d348045055876211ca829c76b0da541462618ac8a09f1d243be4acb8c322b2a826c5f107623a52825c4fb1fd7010c7f550498756381a823c08703d207c426180fb031e070423f8435133941161a6832c8f8309143e0411382261cf2821c4c3098e41060418531079540fe07584498b0e0a2a223c61309710f8e224844707c60f84706503d803a027a81dc2d5064d40e626284c31ca540de26284c3098e0e5c1cc84d9003a0f2a81ac2d5064940ce15782c49f2b03ac0904f138b0e16da77bc0ab1e25313662681109d5303842bc8e2c97d71a0c2a48205171f2e3c12a4bc78bfa3e547ab4b9b8d060d125c7cea90e551a7e77b86228a270e8426284c3098e2fac584850f0a260ea41d38bb5178e0e641cb8b8f008e007400f84d909b608541e5842f17a62f741ea83d706b62f9c5f78b1b08fe148c019806b07821d4c3a8869f00221b947b180e101ca15e414f8b3d17361a8c5f85031898a130c8174e8d8b0a3a32817c0ed0851394e1b28e529bcf08046f3502d8c1e0614177502b8a463fde27b8ff69c731a1c71c50299e6e1462813c0f11d05409602682249fe701ac7f950238e320b42810cc170526301280fc2c7045d4076270823ca0370d3419350198c06125a80bc14908e940560358090a02711ec807868b0ce940460b3815f03f1403e23d85c908e5403628080490449402e16a828aa01301ac1df500789fe0e9c0258384877f148c1df422f8a4a091411750058c0a18ea7b1c5011ec5400e27f83a70a3540066ff869482271b140894f8d8baa3e32701c06b0a46380c1df4fff8d82177a7fec6a10e493f7e2f88e5e9faf0ffc1374f2f83fe3cba5dcc0e50afe1072575c3a900c12896292854494130bec4dc476d89a216d2361c5f10b651b0639787b8865f1b0c5a88b5916221b045aa832f164200f43b6843908862da45c48b710b0a17c42da85b309da13443098af31fae2df45c18b4d0752090c29287c28edb2d5414780df16b20d5c5a3833b067a0cfc19c8fc7169a0b245048a25043e1db45be8af307521eb44e9873502921e3416288eb8bb2146a197c6c30d822d545a8832f05222ee2197c6c316a20cbc2bd8bb8865f1b045aa86c316a22d645888fc7169a0b243b68357168e0cfc19d8a09067a2894150821f04a20ce45178b1115d6085419780d5170623ac29282051e46038c384c27d0e121b9a7edc6811f83177c3dc8e298e5e095251bc68104a91b063618b5116b22c4419d8339064e0c940db81bd164219a43308639007a037c51b833b067a0ce419286c103121cf4362811102923f7c16246c18efa2e0a08ac1150d821ce41b84a37946e10e421b8b2117732dc47e08b88946f2da419d8339146e2ddc0de8324946f10fc590803f146d29062688fda946f06dc6fa47ab8d3e1cf2361cbb916223f2419d833d06720a147aa828701b2161c36183270cd20cec3308339064a06f431c46c397122da45ac8b2116aa1eac3618b828f5719a4330863a8d87110c01e833b06720a5430d8e29146e29043d582f90d853fee6fc822497733fec27884f917713fee19d833d1f8a2e227fcc5250a853fde1b88e2b0a853fd619d833d1f8938a621d85791c513f5e19d833f1fad1f0629287c09fe711fc1e04ff1874e3f727f7c05f0f1e14627f6c06b077d3fae1d88e069fd313fc28c4fe78026381a37ac6f50d5e3f0a7f2c5851d053f8e06f80e116a23f245b44fe1806e0dbc728805e8edb2df42798b588eb31d643b64e0f9c1e054a37dcfaf0df61e8a7efc5f116e13a962218ea49fbb012c0304fdb89c216c27ecc013003e04827ebc079047d3f5603480909fa714c4041823e8d871b0c08a4fd1806a2c827e7c7410d293cb679681969f9b176423d438189fe0e02293c0730a4e0f027e5c06b0125))) (q (q (ReplayFast.packedGroup 6 0x2a6287fc505072d299e2678a66929b43fc086894c9b7f34bc60f83a71a91260617a830b061a26026b0c5011ac136f649f81fb130d369e6d385050765299e2688560946b19f45724a298b82299a4bec5bf145125be4be896f05f228d24bec30b05ea25f26d6cdad1bb20e8c6df4c4b8a2a312c6de83a51b55455e03b807503f14556020809ea2a7004c00a80baa2a303cc16b8284a1e7013c1cd444d8b7e0df4879844ca29f14ac11d514d80fe07e28a5c4e90859452648e810d126d1b1e2ca85e08d431a843635147803a0e6a540c5f91501451685a85e0a28714ac11c51418ede1cb289fc30f020e12947cf50d7825e16fc894508182da167c086908121ae065276ec1fb1db9375e2d98dd6a1ab04b42e090d4a27b0874157513b8616397289cc75b0e590086010839aa26f07fc18583488d4305bc35049b3814e26ca89ac4db09c21582899c10506163e7e0fd8f9f069144c60838203062612a41a38f9f8e521cb436586db1f3d44be09685c11c1d20161858804a1ef1c4c87b50a785d6429c17650e7830208ea369d0e70da543a687482ae9fff3e1c2ce8ffea22f12a488b512d875e119a874c1eb05e13e7e87481529e8f3e7c183816d1e8d155e2ad8556a25719e42cd85dea24f05148938f8c978f1a0c5e351298216167c70751278b220aba08ec03f02394496231845f02860e6a891c36506c2117a3fbc7f50fee13aa41bc835106e13aa418c82f106213aa4aec2951a9924a61498d02890f17f40b88486922b34c41d28d288c8b25744918929021a24522f2c5850b6917862f286450bc144860bd81c0a23f166c311511d817607e288dc4b109394466190863aa1fb119487e845e956b01ec11d4aa7956a2a9c2cf8a468eaf02ac0998756a22f188c36e8196a22b168452c4ccb8b42332a889c7b30f52192e2ce864a8eaf0df42e18756a22312dc31e4ec7896a3b1a707ce0f0bbd443e16a8238a21b12f45e3510b804a007c05d5109a20e33f41d39020937f04cc22549a1937e26844b749bf820a041c52749a1821626824aec9bf12ba25624dfc105020e26fa5e3c335178d441e64b91051aad2b2e0258fbd1596017a325c6210c96177a882c2931a0d440e18f828aa2031ef481250ff8292041449047578eae0f9a85bc67f216d43f609f842c996732ac65983a3198142260128177211143ee0f582aea1f304b415346a78d4e1a5287bc271054d125e24e849702fe3a0a87ace81134543ce0ec83e6a1e30c544c450ef87520e9c68f50ed80b6051a7a1cf4302a5370628183889b5f06140be842c989f313c6d783a51b8143ae332865d21b30c8431e50258a0640927a4c0f321b10676078842c833705bc7a48f5a82b3066c0e5819c82ab05640e68154a1d3074c0cb50e78e260a9a872c1bd0659438e6aa8c25075234aa69ac293190933f669a8c8d052633f2870c4b10c71437e0c282f09ca3394403250dd809242f286dc501201a19063208518a0434084613417386921b042f140718b3a19e405484c10402177c3db87af0d9e1d6c0f08fad0f06054c0ab83e501ba01c42fc8105021201540b98698a1b30b5c14550d78e161b5a86ac6cb0e261ecc15381530526177a869ccaf210e3322868c6790b3a177a706c5c1025a3832867c5f109f940f6009903ca18b00fc86247bd8dde0de43de4d979b2e307a866c0351835432e16d823ca193016c08d4d9b874e0ea46cd50c78f1e017a4fcc9bf13f216744fb50c5836e046c861c025013d2576085895ca18317c423d50bf8b82178a85ec03700be42ee728877aa17305e417647858f0a178a85bc5690bc642d63d9879e93c31cec5f749d593c20c3417a89d493c3273418089e0940f16842cf8a06a16703bc14450b1806e0ea4857c049201a42b6830805e84fb15ec06f827ca05340a41b650ab8f560db2854c0df04f5429e03f823aa04f3a3481347cf8a521f3a3e1c4f70f85411e25090468df7152c37d4f8f8cf63e3a7bec2011ef93b561028ed4a0eb13cc83a4e39867638e2852c03b06e1428e27b86f0a14308147824f9f860e3e7a7bfc4b31efd3c1e0ff8f069d8712c47614eed89663bb23dac60d0f69399e1ab8e668f5b0d5c3d64def898637ba84fc327065a42760bc82f097df13cc5f7509b80b6048a7a9c5d51ea50a9e2e082a6a13305ec24d509780a20e6284ac1eb03ca0702211c01f027e108a849c52907954246282839aa11f19cc33584c502861194846c04f03f10fa6055854d07d1422e649828f1a05422609081c0a10f10f42218cc4a10b3c5414540b1898e02c40fc49a38406054a49ec1ff040a080c46049219242042c4d14931a10a24c451d8105127924c608681071261421648b896902162612841c411094a32e2840c27305313b5e2a480a90e5a1cac35d875b0f423b5c06345578aae13aa83fc53d0cf615b283ec0a90a920f9a83dc079047941e632e86650c713c2634285f49cc307fc04680a91cc23c2213dc57b04f541de1498b52a0eb0e8c75750738b0e16c2838cb53051e2d5a837c73306d94156262905507620b0c238506d9d1a2db2835ce8d086a41345ee4fe79fce0e62834c3ab0819419e0db811ea0cb131426383ad072d418e133840ca0c337e4352505f807e048281bc0490a3619041124f3780f208ea5dcc5f120b92b2e3558746933b0a2417846f382a63a041a44093964a) (ReplayFast.packedGroup 6 0x29c79147718b92117a3b4c7710ed11a863508152a4230cfc2ae8674a41f161473451ff89623d320c1c18323fd481609d8ba5840e05a25ced2050c412cb65d28b9d087e2cb25f0c43117c148360488e22a417041452643c98c0e13ac1e4849ca413160c2c29098a40f061430782eca40b1f2c3978348a4072f8c21c8bbca40313ec703801909d547fe0bf802e9dbf061476f4df7897a2b22305d0bf1bee43e2303c6070c1613aa8fec0431c0d393e27c8e4ea0b7005482d51fb89822ada001c4c1097a000a8fcc43d17c947de01d91e10e920db28fac44f178147ce1dd877523c947c634585c90be947be7dc8be2a3db12f42598aac80071d0c39f874d0e660ef4001836ca3c3130425e91e0a3d710f48f2c4bd23c9393e21b836f1c9e47a625e84bf0af2105a8f3c01f1d05478e25e84bf086e15e48f1877ca3cb186425551e39c9e105a1ddc4c1097a148c1dd4381898212fc1c051e180d60ef28efce4f23b912b60c784aca3bb12f425f80e1083143be1de87759c321dd26bac04b07051b4e29183c081bb11b403140db81ba036c06f86d29ae716ac2d6855698530cf42e58674954f35cc6ba83a71851245655390ef12293d7e0b29108954f308c60d83a318392a962e88464917f0b747af489d99160a4c67d489b9e2a0a1a429caa7222a290c2ce8aa4908f211c44e88bf0b3e214a423d1151136167442351158b3644528edc58d0b1219d28ecc5cd0cea163423351d78b06160433a51d5840a3e2e3408f8b04a9474e0fe831b011a06628e8c60505e1473e102831106910b3e7b782ce84af02ac12b46518ca2178a8e6c6d50e4e0d0a8e5c25503b21ca43658f609efb081479a8f7ca3933cd40a94fa1840a3e828e3d0151c2a40227d0cfa1018d471609785bf0d02095439486cb0ed61ecc4d18f990876177a7b0c2011ec143f674091788bff180c2ff866308d23c242d690fd071a391a8e1c6850c7134d6328856e98b731441498c5a80cb34d467140638b921192000c0650002018a8e0c4cf09a6449487e842d003e0e6a8dfc39721fe46f6283867494eb13442708a749bdf37bc3018f250c7146ee08c8117067e3a840fc81771de929d63008a74a37307140bb83caa36f39e413051b5838e07040bc8326a28b14548a28cb89e073c0c15751b3809e0e628d8ce65038146be1028348a35b0af41374ed7840a1a0c76b8348997319fc65c444d8a9219fc28a856f0f3e1e943b5844ca357081405491a99f42031285ac51521691b0610286c09b4336ac21a8da0889b1d6c22651a78d023b4a8d2c585084d33266648db08043137c01049efa34626ec4eb830d13dd468e8d18a390622291a8d1c309062e2a328cfc54918053ea60548fa8a16b467c2b74a0984863462363c5150cfe1b1c85a856e936f128c2cd8dce854f26dc50489c6833707f418d808d0335072e0e681cb054d466e77b8f170e071d6c3814ed18d063b441a24d0986c2466a388c7111a11468656d8ae3094e26a28cfd0b50bb5459e1009166929b19fc4a651278baa449a771c54d1dc5108e2e684229d8f180c7634f7f8c163dfa7b6c3211ed92f9e25e8be687c713041f1470984321c2273ad1711ce9369e8b88da6a33b0fc4848519b8a0a13aa7bdcf7b06d9466662c8d1aa32b317c1228ce698b34654123824318b146568ca8c5ca32f055c6e8ce8106851dde3bb87369993374421c8cc8a317465c8c58c9aa32f10dc2218c90a327464c6a546718ce23a5e74b91789c531a0c1018e290f4d4656122824719c946468c88bf8a32733bc1228c64a323091460a51818a0a0fc42b05173a2ea4602601ce971d792ff65fe83a318053a5e74b9172a15b01248564e2d809a38b269fcd3f192a10ec6a9518f8092012c66a49d381c210e44e9518d89ee13cc6aa4a77806e29da8c5c4391a8946266918c8b087634b28c3c47b08e204ec233518589de35228b1c3f71c8939463bd80371ca13c6e8488673003e10b26b1c04b0092358a048c59122c501a6292824500d23c6c048518389ee39528c0d181130d36f617c886892ef25dc4c189d7060629b2390c7211b794606539830313b525de4bb830f05f2273a4bbc95b05ee25da0b9c1ff02e545fe10191788d831a043608254885303c4214517d84563bda65cc5150add19ce3358505224a43fa338c203128906763398671033932b665c8437195945ee56a8f4f14d145e63418254945316fc5145177861e0d0a63ec3a518f945d68ba897b05ee257a8bac30f05f227427e0c6810b823f02873ce9921ce3a1a8b9c6830ad945c61b0835f07651c8610181ff12391c4638882fb062625ea388ca8705f226b2153c711054d0b4619985c104e61f3438a872103a70a9c0e982d08d831b042f040718b7e04bc038516f809a089a811c05d02a91c468118710a2db14142b0498d85fe0c044c6516b8152029c50c5169a26a299c2da4f8b8d823e2a8b3c20303f62332538c5f914e145961cd8466a2c703dc21641738b8205ca6e0c04d1b8123ce2df88f29903148c7184c7b98f60e9c64051618a4a1f0a86bc67f21ad34264c38a73060e2a7a53ac5b50c7128fe64c82931a111b1e36391069313161c144496f92de28fc53a82ff131125363408a9a9243253449041738d0205ca057c0af00a53ffe2df8ffea2bf037c348515d9b1e35fc1d48c32a2b714ac11f5159894a)) (q (ReplayFast.packedGroup 6 0xd941af84a324cd0d7e20488991166166c33c802306c60d944348dd51dbe229c2fc862306be1f12204c4e709aa138c26e840910f60c4441844099166375493486790812130444c83411b8e20fc2a68fad0f5e44aa204c02311660d8c1b2888f10d249a46ea88b707fe0ff476f8679115e221c45392630a2a12f42fc8e1e87c31704895432b9f1a11c20e6c5c10bbd008e01181cd1029008e1958c3b00450cae2598023865622cc011885f03a621321afc7b32255008e44c836106ca3e3444f88b3065619e42fd84e709aa008c2d7833306c6166c4518dd5114e485420887231b8636dc3c383e124c6223c1ff88ae8657008c45b41cd804622dc0c48dad060e22cc33c85fb00460cac0e688470c461f143d985de8657139c26a80230b5e22cc204835f060e166c1b28ca50cf217ec31187bf0e2e0624163844b06820caa225cdc709ce135427184dd107e3bfc4184409831249ca011cdb500450f9e3538060841f16d44db41cd91660d841b288588047229c0e682c7005a008c01483ff081210141f38dc710f602ec19c844b22de061c238847b041e1d921f3c4090fda0ffc4478171058e139c26a84e306be13741b183e707ba128492f8e6110610f9e2048341080a221c44c88b3010e0f644c683e705e6469a4c6c08711661a0444c88151b7a1294797444b86c20d944c6866324e9073645788a71b9a0ccc459836106ca12f42fe81711baa226493187830f0e1c943cd876f24f249dc42f8f8d114610447cc844b039a3d748bc887aa4ef12f46e69263116637543c3876f0f061e6c3e68899137e228c931927b080e49da93dc7ed081a49846cc87fb04021b7a4dfc411137d49e693183fd24ef32e444348598b7e170442c5275a30e45ba70bce17200549ce016801b0245469e3f69261234e21ea938c31d24ad3eb61b183650f063eb42fc9266a4df05bc92e4dd586c20d942df85c11ba9227e25f84bd113d49b629e9014a4c302a405392609b7b36f440a526b8cfa3e82934c331066e371c41f5267914e3b7c43452658d0615ba931c5490a9649864478d87107d497e25b88149e5b3cb48d7525d811a3cba92dc1f10ce9496627384d50b69495e0bc82e8883f12fc25e841e903f1ab470c8ff2900b201440f516f86be0d846cb916ea2e313fc739516fa2e2221a85dd0bb00c1149e23f85269d3f140c8b747ab8ef61eac8124cc39d3e36a466184391b954956331863aa4a709ac43d51c984763c7a6dac4b11b69077618281dca24711cc8078466a22f12dc1ee4f5d90be0acc3fd4f51825a0cd43708f5c9c170d841b2812d025e375642f8f8d1145332e09185b7021a332a6e6c8b30cfe22ba6e3c26310f536d61b18365203136b640a84a91131369623485c92245104e08685a1222d04c60988413089536661b08365027611ac2304d878abe0d841b180b907f5310e44c881504d60f9a61acdcd087233124dbc35f06c230d46d6836106ca10dc6da83a5188522466e38da5086e37521f3c89107ce30ec1d084e709aa0d7c1b288a7116e361c4518d990b5e22cc4db859b1c1637526ccc36106ca3e3442f887b0cfa1d642e487fb08ce080c09681eb03ca070c07d91c89b0f0d841b284111b6a0df46c0c3ff111d224634383e70c7a181443d886909ce135427184dd10620bdc44843e79876139c26a84e306be13741b0836306ca229c25e84a3116e1a1c1ee8f1d0c7a021c04d83ff0c0a1fb4418888f10d202a4199817104d621ec10282f7018a3c8c76986b3024e191c3aa846707ce0df44514c3b82f63d4261ac35f06c236ac61d83a71b3122461af83611b02361c1d28c348d2f02e434b485990b23e34448525184ce08ea927c4490fae03cc092458d8b1a109a926c2071f0544861039120859f17ec167524ba496326c1488c86a4970a3c14a8d0aa49319d42478ebea23b02041e5489d913a34b249cd1572239247e4d0891f021a24e2915d22b1925491e6928d3d0872324a922c13f2471490e2c2842ca483463469584ef1a5148fe2d585ad09d540163449004a47b08ec11b852f05d948ee1cf84d9079548e62e48462a46f325c1478d06a46b13cc2809028a46705141cf523198d2063c64b475982761724236846287cb16fc097854901520f943ac844a9ce70ea47398bee8deb1bd41174f97860209cc7ab8f971e9d39161f68e44a2231e3c28d4531a00e1a4c8064083810614c411d4ebfa3b610b2061cebb0185398e17c8ebe9c03090c2a28e011cc5263634483232221260626884e10b6d259e4b38981131a25d2917c0d9085948b62c285b684f710f485242218e0e08542bd80df0dd21a44110827a9e3313842164d35898a3c620e7cf15051903260a285d5055d030e06181cf0191178e33f87290e561ecc3d08d350bc51b7e19a812d0dbd48ae6a384411a9948a61d783faa44f181472d5077964a41dc5c6522589e60ea47f05223899e136c2db41d38602074a8a6c23700f64532775c1fd1dd548860488f8c9e6b080c79a50eda1da07e28a5c0f522963caa6edc4f709e613e46ed521f8436098290ecf2b037d46568ca8d2aa0034004112521b9d02054a90ccdf90445485e101820511911d5e2a68756a2271e5c7e14e2d842a38b21a3c67d068e1ca488987268e1f15e420e41d384e617042fd81d30f5e43420e5c2730395074e387871703a5485625187baa427) (ReplayFast.packedGroup 6 0x102c4168e5d10511f3616588390e2a209c3e68823103a1fd633e821d0ffe208406482b9056e20ac41a8fff0fe91ffe10e87fd84e633e23e6c21d0436495a38ac827043a086c38a831305d205e440142a385461e0a38ac87b104d1c0601d8fc28caf087410d82eb05d2198c87d42cb84d209e410e821b056220c4165826b10c2195c9388855104214f4182822b1ae1195e41882cb05622024013821b0032027c410831b23310b2e4188279066e0af415f87fd0a9619ec3ff87df14b21fe405385c10402201c40c88430bf620f40eb86570f9a1c0438a8e59059643e241ec2790a96029c100881910863d1440e481984f20cdc10e821b08160bac174883d1091201e4188819100e0c6c40e4819843a086c40c47ff857a0afc26b84e90b620874015821b00321ffc925811b103349c445347ff90620af415f84d709d216c43fe821d04361ffc938881903a61674411853d1b29206613c821d043621b41398d69045620d23ffc02b0032046c68e859d10321ffc40bc10519111ff640b826b0ffa1fba40bc26b109d1ff613c80a7043a086c13587fd117208040e9886b081649c417488a9102e05ac25e84a706323d42418c2b10fe6218c15e883104d622ea418c80104020afc45e8279014e213443788311071213633f82790a960cdc10e821b08160bac17488ab107b17dc0b584bd1c1920c640082bf117a09e41158e590dfe1c4c87c827310a10dfe1058f2684f320f413c826310ed09e641e8267107a09944568683107a20c44458549105e21343ed821d0426086c3f482051f52300c76b91af0116023404482450a7a1cb44088ccd19c622d435d875b1eda1f6483e886710960124880837f04f1213641e82f3109a219c457887711670bdc41748af84c620f2453c8a7103a210c1828850914f229c18083171045229e41c82fd10dd037609d80dc91470ec488b489fa08a474419248998cfa473a447c0a91f41221e10e821b213921a64528869102121ee17d882290d3129444a427984f2400242fc20522f111de064847690b3209c43f830510c9213610e821b05d20bac0f68665243d20fe00c84d71c0d20ee102919e906302e42af921e904b17f40b88769840219fc70646438ed21eea310c67b0a7a1882205c185081518a63408fa08c4f18a43218626902b0c8c72d42d382e217f4169824d0df21c72402c2ed05d21fee2978f368bcf179c2f686748fdb38cc1b647878642070a370c66b0cba17d2350c5c70a111a7e01e80e1189a0dba273c67d0d3e0d12271c5031c59137625284a915bd13560ff81fd11f5102e10e821b0c1e0bc21b2c1ff03fa1f8a1b1c93d06850b063418b8e826704cc61783a71b0504ce1d283a3186d00b610190fd1345006e00d884c805338a4932402389f20dba00dc02306ca1a843ac8029114604cc0c4801b005a048c45b8899021a36d44538411192104ce014818909ba04cc273802d09aa006c309853d19962262014c4dd00520c5c099853d0816498c7684029916e205401480230d0a0d8c76382c10642181492f863c8583008c35082bb06ca1d6444f84dd0266498c41f88a3114e21a442f8dc70b860bf45e3402989ba04cc01484e306c6093c11d82c110f61a0c18483450e4a1c5c40a8ec71e3e229c7bc886885831a8416080228d431fec20584dd02661a0c18482031c161bcc085889889bb139c26a84e309ba20c2225c6831ef9102e43d82bf004504ce2258133081601743f6826d115d102e350840b10991a8692988ae88171e1c42f844b0406139c3c3802d05123ca436587291f0a1a84184840a8d43112c1018dd11e51112e01183650ff61d644578d8102661e1c42f88a30eae1a82205c80505ea20ec7b688248267221c8b788af004611bc2258787081609ac43d885f11461fec90b8899109a04cc370810b2435211e34585f48f0f0ae401146e189ce135427184dd068620c4184884c8d4f170c4df46a184ce20fa2edc23b2325112e6d2802288134644612435f875235da159c0a70dc2474a107c23b05dd008e107835f113249a47058db5114e0acc3f6820124c210242258dc7004621a41af802909c6472440a444b85661fb410782011c1622cc6ea88990d0244a44264409897a1022159c35f1b6a229c107802310d2226445984e709aa138c26e8e7f102a0acc340913f10610ace1af8db5114e008c4348e7f102a05bc1078899020e07ec200888f097a382c9348dc7107e02ac7a1420f841e101c011886905660d7c44c820f116600a42718f1f0476371c3f685db08950ace1af8db5041e22cc44c92691baa1fec3f68815114e4984225816f03fa12f4159885f137e04cc82942b38fda22cc159887b0bb721342d7c59f23a9112e3fd8d9911450d8601b90ba841f221c10788b304da373445792630a2a15bc4598dd511321e7c3d985db0b3e2132107c20f110e06241af8023096e0d84621832110d10d861af802909c610346c391c90b5d083e40a820f08e245ba107c44b0052138c1b0836306ca3e3409d84670cd6198c107840d1b0e0fec2d781ed0476139c016899c841f083c1b08365089604ec23386630cb60d7c6da925309420d7c27384d509c6137492c863b05e620c445986810fda49bc453420f86be36d4453820f113116be0118868841f129427384d5041e221a225c47b22dd102608386a086bf22dc44c802306c6)))) (q (q (ReplayFast.packedGroup 6 0x2d9a0f8c1f109862934564847f0fd22db20f8c1f1086a41b43ed44118152152477041f188222c920f4c411094207c40f483d103811f6e25081f103d210440e08b25088210fc1eb8bbe882310440db84a10fb520960498b1890470aec2d9441183e212840f481c5098620a4208882507ae0f445cf88231745104626284c313f627f420889f4904b20944148827062e20ac2518a4c9057130c52a4829894207a40f881c320622db2413c4c509862b6456f841115a1209625086670cbe18f2411c47f08622b22410cb7502ca2c92408cbd308fe2f723f4c4c5098640c481c91a520ed1f6e0f481f103822c5407d80928ee701245a546fd89e22e3235ace171f79117e22f813f08c10a8e0c2860f205a0bb40418e3b1dbd01c603882a28907180c870440b848a35620ccc78d1ec60a7c0cc437d81920b12038c3ff00e10a9615f826e8547094413c824f04af0d341374213824a0f2a038c071069a0942038c27900e2158c15141998a363ed403040718fd2084c038827904a20bcc41788671022023420581fd1e0a229435a816f0daa21a40cc42138fd201c413c888b105e204411581fd011a3bdc7728f0480e301c413588ac80e31fa4128827900e2084c45a888b0642219c417822b23363bdc1da86fd1d8e1c647bc88a484270944179827910e221fc1908865104e08ac8cd8ef7076a1bf476387191eee21ca038c2a504a20bcc13c8877111619f476a91af0e5a1c9435d875b1c921dcc77182570066087442e80c911420df413c854d0fb60cdc1098e9f05721bbc45886a91fba01c442542a584a20bcc13c833710ee222c33e84c10a9a3b548d7872d0e4a1c9c3ad8e490f523c5c77b882110ce221c205882f0bee229412287831eb6120c152482184f208ac4174819896605ec40c44a780a242320cdc4a7033520760468ed290371fdc0e0478782f21e1a40cc2091c6916f62de86e482af34741498cf8813307640ab4095840e07ac0df809501321f7a2e6cdaf1d0d117e22f8f530b9a0a2220ec0e10839202e085812f21ea0d0a404c0431f6d1ef63de8e9e900f14148de46938d264092321c6430d4d200e18b8e768037006c91f48018036452a3ffc01b24010f2600d83c88c0f006c30341838036060a3fcc01b24391fde00d8f2a8bff006c2ff47f5803646ea3f9c01b1ae5155e00d8556815b006c05647f180363bd22acc01b0ab11fbe00d8e928fcb006c72b47e38036392a0e4c01b03911f8600d8e468283006c0a047df803637c23eec01b1be500be00d802e89d7006c275402b98b631b200cc02b003204823e6cc57048a33323d1c203232d1da60f7925a8e2b081412a4657816e014a325c603223509ee27c827a8c4b01e445f44df8036093c13c8ea086cb19e432542eb874e2b2a159c585204d0a860ff913a84a713dc2a04251843609e41b2882f0456094c1288d6f233210141ff83d7004235ac6b683a311050946417821b04a60944150809b233109461b282530542094413c821d04360acc3448e4105d60ac426f88611ee2213a175c2eb0542094415986891c820d941298279043a086c15884df045635a4272885b04e62122272c1711ecd0bae15982790fde152c15f82eb0cfe1fc2175c365054209443448e410fca17f425e8253057e0ac43f887e105a21f7a129c82f06ca09e411582eb0542086c04d8c5904a50d9610e821b04a23a6443342eb85d622cc1b282eb104e0bf442242eb843a086c1288e9906ca0bac432436584d6087410d82511d32219c12882a105661a24720836505fa137e13c833709d2135c27284df057e0af415887dd106620b441b87f71042029c2a584bd10490d96150825105661a247208279066e1f7c4278849014e152c25e81710bfa0afc15e82b114b21fe43b4884085d7210c18488228597152c60142a1905e0a8410e821b04a23a6413c822b10cd0a86150882e856709e4151c24f04dd0a8610e821b04a23a6443388110606086c6724253843633d2128c25110ce086c3d182790f9a1c52128c21d04360ba40bc840b04a2094c150881084a7087410d82e902f21fcc043825304a219f40b587a31e5e2042150c4a71149094e10e821b05d205ac0bc865708161e8c1288715059609e419b8027003221cc42b880b097a129c12987e3013e0d9404682b318de0a8463842538596087410d82e902f2202c128840b10e6129c25e865710ae0bac2fb87a319a21e8c12887150596086c1298d710a7a09b443e4253859609e43d182510e2a0cdc10e825304da21f433d853d0c4a35e415187be8fe71e8c38a821b23311e8e12887150596087410d83110636216492b880a84a31c54165821d043621fc12882f7061e21bc92b881a84a31c5413c821b04a21f34437425184363394165887f04f2087410d82e902f2206c0ff83430e4a1cb420588ab097a195c431816b05d617dc3d187f3066e094416188bd0d0217043c1854b04da22ea128c2cb10fe206c0ff885104f20cdc01580191002046c096810503c2094464e47a384f21c54165821b10fe1e8c43782f70f9b08ac67247a3859621fc1028279014e02f438a8337043a009c10d801908160ba432b8179115605ac431809f103612f4187808d18de31c41508ffd06850a963928e490e5a0cdc05382050f460a940f047158596209c41c87150f9a200c783872d0db607fc40e87f51046) (q (ReplayFast.packedGroup 6 0x24a664989291a9924f62518a9880c34184030493998f63002467ca8b00ba24fa141c28305e2183c21340f181e23a0a463c6350839231610381c0917b201c1cd48bb917632bc60883a5196922ee45d83a90746302245dcc07074e329a2e7c5d30b9e13aa146c4e1051922e62f485ef083922de60f8d49116b0ea469248b3913a40841d49106828f00940a348b19a4a324c21f8d46915f33f444e91712041221e28b81ad0342221a456c2db064922ae16d81f891531fd416288a78bd617cc20e484d80a22132452c207037d22865ac8afd07522e9a44dcd8d087e328a43ecc4f1b3630f41d18c3e86bf2a9c43e835f185521f61d183a5185904ce099887d1af5201628487e0813f01e4402823680ef01dc04f40018d560002352c6850c7506ce0f681e70385069e0d981a703f1132601b804900be42f435284c91ff5221e0a381f890ff14046ae487d9b120ea4618487b840e1d92439c4ff10e521de3ef882088af115c1cc487389e640a2438cd1907523062437c0490a023fba436c7f703f10346075802e8197034406581f890d713ec916486990d221ac462810d118121ae083810b119521a646388ef020a233a433cc6b09de31a2432ce6b1fa9218e1048179038121863f0863890bb1f74233449b8306126a42dcfa31fa521662e4912490af197c1444495892a14b629683ca8927124c3b4485585ce08f23c0c5251c011336303849c847f0b9c11f44bb8fae3b04729447f89ea148c1ad847f0af21e04266874d0d3612ea428cc611a660914674484f99e2319c1228d5082fb05f4017484d88ba3cca400c17b1001212e19e813903f12126104851282af055c644484585aa1f5a421c41d01264672420c4df04c120f627c8eae90730a4c8544837804a048241ac69f033e07e2419c833106a32f421e8ca8906b10c42198cb0906732b4663483180fe07e2416c20b02f20c740df44a783f21fdc41640938126129a403c093100d179e04985e6905f024c44d482d81264322415c093127120a60499248904f024c75f482181264932408c09321d91fd604990108fd3024c8a641cf8126073a3f2c093242110a604984288fb7024c8ec47d3812642123c6c0930fe91dce04991568e8b024c8ed470f8126475a37ec093237d1ba60498c288d3f024c84d4675812638e2336c0932025197e0498f148a2f024c7ba451381263e0a078c09301e1131e04987d2898b024c3f244c3812638f2242c0930e89016e049805a883b024c33a41f9812607e220dc679223d0f8e083912e854307fc18591cd054107a604984a7073505360418ec081b7161c805409396ea024c82a8b5c8127036c58a8af716ea05341f185d90be22e040498b8d075207a42218a7687c72bdc5ba8b8120ba2c941b384c5202e0f8a06dc0db07b22dea1f1c14d16ba13cc1d489d316da3a3481c8b8d16a613e432f43d389b616d214ac35b1901053614a80db16f62dd40a681f183763d020a6cb750e1e036c5bd851303e22e34592843b07a617645c086fd029a2d0459e81e901b62dec263803d20ea0e8c39e87390e6a1ac43cc878d0b4a145c2b1840d017a0f641e78b15170e49b45b3414d8bb205341d88b5c829b0e8459e80e108762ba40f480db16f6130c83a87330e721cd439f875f0f321e3420e841b0b4a145c30985f90cf612e40c4869f079e2bdc5b39007029a12141f143d395ee19b41d08b250e1e144c5c6843b03d207c45ba84c516960f4c80b86e887a7085401a804b01c20d7406d8b7b0d4a1aac39f875f0d221cf41c2841d07722d9c5c383d30efa2d72374c1f1164a2bdc01a804b07420182336c1f106f62dd43f4866d230d07c6387851306ba2dd426284c7171a07a45b08b4b164a10ec5c08af70dfa07c439987ad16ba41941d684cf1fcd07c659e82150dd207c45c3470f852a036c4088b7a852b2bdc5c082950ee61fa43ed84c516a62db44108b75006a17c474a84751ed60e840a484fb00c22d7435584390e7a1eb214acb8d16ae036c5bd8295164a024c58a81b90e1d2096012823c8fb71f6c148828f171a20865928bb916e91f6e13887db20e21f6c07d827101b62dec83b88119fbe2dd23edcb57164a036c5bd81bb0e1d1ebe0098ef28e1f208408f4667848a3cea32fc2931d49144e26184c520ee394c5b644bb8da6003438741e98af215ec0f48b6c83e3148c2928b6720862d3a0f4d03916a5044e713803d0225036e06d81f10be23a3c3ed865f0b2a07a415e82b7152612ec5268681039a1ee43979137133d12ee32f8a6481b720443ed81f1169608545c08b3d0cce197c2ca84bb0a262ed45768b0906ae1eb42798049006e0dac39987351fc237e43c682011ec6403428c812d0b82029c33f8e0f0bbe036c3db87af0d220784724806f1cb120462ec8b81167a199c5da8e7316111f6e32f8ace8ccf199c3ed8b25079a0f5c0f88e8d17ba2f4c8238b1a8fb71f6c021866703e213ec74681e90986131c0918025104a0b0c2da84e107962042412c65f20a11f6e0f4811e8ccf41340f8465f83e2199c32f843501262c945dc83d71635199e32f8431086a07c45988bb91769197e0f88e8d0cbe2ec421f8b3917722f7232fc1f11d1a197c1eb88248cbf41ac0f8c65f0cce128431c81e90fb607c456847db898613743ed84a313591f6e26184dd134d07c60f4899f09862c020f4c1f103d2) (ReplayFast.packedGroup 6 0x380668a8dbd9a9a0a446814bb997720a226cec4331b39332668b8c89031e31722a1cdbd0a8521566648e9d197610dc6574825933e023448342e380fe21520e7c52f05c620940e74df3896e070228cc0490a0214626f8c3f303d137be3f0863a816b024c0fc81e9016a00ba6ecc7df00a537561338f36906301ec4184dcf802e430a6e6c09d012e1f7a0aec15d1b971dcc79e4dc781d61f4a6a1c43d0c32094a5d8c4511051275600f80bb01dd26ce0e183d9037d0e2e1c5839108e521fe27f887e818f1f644d980c68b8f171c6a1477d97623092349c08307b9094e129877c870b1a4c1c24999933227525c3cfc7170e41ea6e1c5251fed36f6715836c9b6f1c5475d90a09b6b18141924db18cc614226d7c1fd1191094e71582529b5b07b402945199c3a1462684c745084d263607782888ae304ec4c685710cd6483c6844da580861a7a6d1c62d15ee10726a1c6630b8a291a263c21b007e01e47e387df098d33b61c7805298c733b463182451a85367e2af8697017246da4f0d00d13c21bba6ccc55f1b31366e136903d07fe0e6a6b9cd731a95366605c82609b2b0ffc1cb4d89883a201c2eb4cf78802035c0f4440b98da102c67b4d879d8202426c1c11d20b603a407380cb1e79360629e8ab2833714f433d819a8c9b1cac3d0864c9afb41f40548e6e9af701e46bcc25b229d35de29e8a5a9ae733bc1218d148c430c5c310907e8c9b14f42b546218c9a18826b8c0f305dd35be077828a9adb0a2471d92449ad7315c0c68c8285f3267c54982f914fd32fe8bc8255151b253457042fb94660bec52d499993322a3418c8982996f0c345684cab995632dc2188cbe9137226c6bf4999861a0c2c4cc430194e60c0454f4d359a9634d46324d69a3164622402d0791009357652f8a99152e190c539443b9a7a324c21d8d4c9a7711a40314d35848e3452696cd3d0afe340a120cc590481341616e832699eb3dbc7664cf185560b5c0fc4ce99a5a0a4467d4157a496055a671c1f31f3a3932627c1eb189d06d60da81a903f1332e0d881a503f1173e33585ce9823488423a49d3851644d43e940ef81de30424dfc05b024120ce4df88330882274a032c06519ed331e6478d3b052633fa65ec62b0c0614b41ee4c818c5a16da62dc9890b0e2ee607980ef17720a1a333c18f0ccd26468698c8118b5250e4a18a43020a264265ad1350e1d32c678c83ca995b14b484986e8995304140aa48658a4a2192653c62d18ed32763158c76954b14bc29588b88ae315c45524c81a1a6421c21f8dd898ff193477c4c7d83ce0fea565c33d159531ee63f818d197d31e625a81c698ef198c32c85f498e310c46e54ae3953626a44a9913115c5316e6d884411b550a3e67d8c8b051e343261ec0df1879313e0f281be87c707ec1f1481d861e2072626c20318751fe612887f88f1b081c3c64c4384064712376c5070dd92c960fa8b24839b1a040e6409584a20252333c03b0ccd2ff62c78bfc945b19fc5164657826e195a61fc1fd1e5930f610a900088270c642094c3b8a963a5a379c2030de530de17f908098630c3c92e46f5848a1bd2616c4b51bdd30ae10391b0948f09b40388a46862730ac616830d062625b2617c2911a09274e21a89d31b4530b651e8319130d30ae4d68a9f0616296a2c8c5911b5e1f5a614ca491dc6282a608c0f303f105ce51e8a2b14b205cc4b64423850a108c1434c09a1163452603cad114fe0bec5494b9d8cfa2e725a0c7dd08c5291e3f78b40937f373c4df8d9f106527564b58a390626291a4c6c98d08390a9e4ea82a6868f0c341a34c018d0e18f25fec2d9050d21261968849064d2fee332863c97bb27240a949ff888610ec6be49f78d020d124efcfa308562c6a4b0c9df12c227dc15089fe97a7136427085d709851d5e4e589fb0eae27ca431c863064d202e101880a978f128c4fe4969860625a25dfc33d028200bc0fc80f3055d2a963ed8aa509d517462e88508884b10940924bb9867607e25dac251003618ea320c5010c823d8a5d8cc1504863062504ca0919e509068cc8c6b048233d20bec7e900fe05f25d3c4cf1d59060e040818307952e8e2688e06973f33341218cd081e3113c0784b8f8a5e08e25c6c04b00923572271c35909c52e1e297841c96db1a2c2fa866f16d92e06634824519e52dee5b3833b08ae0b9c45344578126115c0fc4b6d8d1617d48f88b6c96eb29dc1af824510f92db633186fc94f30e5c84b8f9c85b72c545b3833b100e2d9c16d81e892cf259c187831b060629e25b3c239046e13648a34b618d0e18ea5aec47912512d5e10088d096a701fc8654b4f85aa0a1c270907a8227110c0894b4b88b210725a0c53309d5294e03f823c94973d240fc4a2d8cf22b8a506ca0d145a292c3ab8a52967b13e48c18d5896731c3c2da4b31a0f213124cec33b083a130c4ce45cf8cc6173a455c8ab0fd12c562978b148b9f14cc2e74b2581de215a58dc60f21bd051e00e81469633115423c4b1585ba08e24a5c7451d05247e4d0891f12952c26049839c9603009405d4af78e1e16d426785d695db08240e04ae98cc60b6415748c78c5e231a24bc497084d2b2e2e7841c954f11ac9024a7794ee2ff41d48c7c94ef31dc63c83a717f5117e71d845e93a710fc41949bf9066110c6e749b781f200ba4cec60909d5263669a85d109d5))) (q (q (ReplayFast.packedGroup 6 0x39943ea8325030203a458d832d0c0a052405e87690cb618d41ee8d71196239a23b4c8bd122a25bc4f4434f8c6a0d3a11fc07f0ed214bc11f4a0780d61b4a2f0c5150bc1271e88a8a07138d05ce06a81729b6b3cdc04f84e11771356651f8d58977f08ac0324b3d815e2efa57ece8d12ff35a4526497789f647f24bac63f062525be2049195167a39424b4c89f05d1258600a8e109143091c60c487d8c7236d431f460f881246541d48b8087a7133c1e9449f8c1e127a3b6ca010a2a280a000cb810812214477080011f79127e7d183cf093d0b7e196832505be18e2363c07f05c240746b7442389f63daa0bed159130d05ce13282c3057a0adc067817315fa382c0b2820d0802101c238817d1c76108c62d833b0fea3bd412082c19ad227d20bec40102be0594136817d0b6612c4318876d058225dc4ba896f12fe25a436389b485834904106814904da02f416087e916b2228443e476d8676439c65a876c858309044e189e912c23c1c68c417d88e209440b2804502be08341368157058229645228a4d14ae090428a88551a32113c4ba80af067605f2705cafd04ca033c0b982c3056e382a0bec15f02fa1fd2705c4071c1616cc309847102ca377405e924107ba020c12089e91de6113c74246c78a961b1a742ce8513e9382e0b283dd010609044e18e0b13e92bf60b2815f041a0994067817305860af415b814904da02f41928afd06761fd48a88ef91cbe101c78a82c114b23b5c5224f159bb622cc7464ef9857a0c94067833b0fea061415b9151030208340af826515fa05cc16182f302ca100420383dd1df23cc41e5417385860af415b8f1507aa0ec4238815f02ca083413684011e3218fc0b9868f08460cec4c6c0ef13193c6627d85b31c0e16d478e801309b616148b2417384da18fc0ab831302e53c560af820d064a2bf419d87f522a206141ea832506760cb417983b102ca09b42008ef91dff18cc65a8f109df311c42228ddd04da02f477c8eff02e6408488382eb19fa113c63189e912c23c1e28a8a0098c7318c219840a9dff213c4e189610b3e354a0b9c1731489149e0328cc70a4e318a77ccacf149a2b34883851515452efe89e8bbe982f305c60c4ef585c23a4a4adc98312b60c2c4eb498386120c544c14e8d913a3944810498d931a44d442b4b75a46e346257ec325067622aa53bcd971d1a291243ece5115f921961308d9921fd00e653b88bb00720d7e5ba835f14ee219443e4ef390fa29dc034835e92eb25d44b44ee1970210241d38850851b0b54146910e9daf2e0428a8a569da31d1c6aa84f51aad1d1e27884ef1ab1000600087469ae3464c3abc75713d1178e28a85e28eaf1d5c4da417394b205cc52b4959848e31a2160c9c512b226ec4dc89af14b2152c28a81ff05812e065c08d54941b24a452c8a45141a05ce28a8172956b263455a8d709bdf485c6f7820111f523ce2e088f29b5f07ec6d74dc7933a371a6f7d217127d36c6100833693a318ec6d88dee860f257c502830713a1117e7a9845e9d1b38042dc895c99d333a46864e0b9c1620ca46eca2b1db2294242bce8d10ad02ae05380ab11b91f9603a80ba8ba7174c3f24dad808a42540e08dad10353b2e25f84c115753afe23785b2936f1fdc4db4a818bf62a02303c41d0a12181a6afcd8f0a02357a251ca4d14b6128c52a44258aee109a208c67b08210a0e215828282ff05fc2124e2d8ab638b224ac31f2009097e295825e8103020424a40d1843a0342110c29304412bde32d8af69d7707f4765447f886611fa41ac03f10692ed63428bb4850703d41414e0d9c1a267a757cd79039d395e72b84d31d113ab62a48a189d4b02344b64975862a45d417e89749d4336641374e9f9af210726b8c2891ae20a1a73ece7d062a0c2c4ed4e7d92be0c244c34e4da1e2277270ec0eb0b723874142445d88ba07e20e7c1cf083928be726826e81e70a2414380f31cf925a68ba8a2f12d226e212fc25f15693a7612e826e8c8729345198a5514a2190c5154e95a0b216e409c8820987730ec51e4e9381de0a124aecd1512ba324a726ce4d04c135766ae8a929b0f361c3eb4e57a05e05ec72b4e558dc21a8223bc4770589376e6ed8e549d1f0ab416c841c9d1b0cec142434f869e1a3a4bec5c112f9398673081c69cdf01ec6ecc04f0175341e6ec802e8523341c68c82911aad2c063ea869f1602048a5a5c745169539ae14f82c49cc3048407481c49cbb00dc01e8c049cb732d42da4a6f8b6a20ca4c2ca3b14de0bfc4c24e579d1240bc26d84cc9ca705947ca4e4b86fa11d2723c1ed03ce06fa71ec3f307650b5e0f582d7055d38e641b8121028203ac15742e585560ab4172876903f130ee52b8c3b141538d60c68c969c5b0e442e84e2b8a963b42714c15b03f106be0d781a303f1389e0648c2f1c4520de00a88369c3f03246178f8c96973a442458b4b18e138762c78f80989b28f45058937189a295a172c1f905ca35ba70bc44f1a111636301858c9b53178c8bf4d9d850a20bc14380ef07ea44d2638c7451d1122464488c71087a3672638cc711b510bee17d830186020c3417a8a86996f32dc54942fb85f628f2707c17b093124f649e8a9e9c1b26b425189a6826b16e4144813502d130be048902d0fad309e6178d16982f309c1488c16866f0cdc9094e0b9c76055a617cc2f1aa5) (ReplayFast.packedGroup 6 0x1a4c50040958002047c104805b0242010c23d8401058a3acc0d0809503f227a40a290971b7d200604d80af0002360a3bac0af0002047a3b6c23b046e14bc85c463b8a5e08ea304cde31cf61fa20c8c609032231ea304cca318e6063c6c6458f92a20a844a44527800209b440d892c8a37280408587688a0b3a4c5dc81790c1236d417744af813e05e47df42df95160c3c4ca428d8a0a458a140c26904ca1db2057c269019e099406a80d7050202bc14682df080e090469a826d08022dec295916c85bf0b7c1d78d3485bf090400082c50b1e2002146c0af0502035c13280cf04d20a3415c825104da270c0ab8e931772136c27084d30c1246045da851b12b90a3614683af12ba270a146c00105ae270a057c4070502035c06a8265019e09a4057863b05720a342008685000209b405e82db131a464c22b82df095e295c50e8bbf15050b7e0f58b810e8e1024289860505be22f41ea80470c1e42f48ca44af8d0a0b6c8c984570c260bcc1928189096e05dc25184af147a29cc5df8a12895f464c1bd8b9b0e5a1d6c3ba844f1852213c2938c63095d1dd62399192895f1dd4257428d90921004196832702f2425484b845707aa04fc22d919319860a344948a4c8c7702bc14080d701aa0994067826910a2100431d88ab0b1e425a428c001058918ee31d9192815f0bcc1328269000209b405782b91386272c496812d103728043b4810b13e91da64ed84e38d061bca057c769015d0a0606b80d504ca033c134828109c60ae4203881b10a234d2402cc4f100a1fa2428c81b000209b42f98401131a055c522891507aa071c31f8721187629346bb8ae29037270c4ae815704da17cc200898c900b313c28944e38502035c06a80cf04d2000416284e30482163c20388008b170aac2c5480188f234d22c7c0c9028a162e36381f889c7270c203800105af11ec4ae428181aa035c13280cf04d20004136858b0572201416b84e308060a0440044e38b1e0aac0fc88ab1e92464c893847885af09b440d840309c60a0610e82ab055a0a040fc88ab069e0b5c8c98325076236b2271c0011c96138a40dc001148a3b844558145055611e42714805815e101c3b448018002392c494476993861a4e4da854b140627a44fa859f2289163e0648b5c85030aac07789d30502292a014c00104da29644d789b91376271449185150a9600a22c5c0d51bba035c13280cf04d2000405e82c50bb2162c2dc858f162a22ac3b481eb0d26101c1ea891514891db6000826d18991a4e0e091c3065916e6770885117021a4c204458b880e000416285d91bba02f44e18769043a45445dc84db09a6162c2dc89e907aa24522dccb310b711da667e9021220e4424349c4ff0096017c3a391108c77000423d414d829a2c6a271cddd1a96464c8c2808318ca33646818d4d192634bc69b857b01be01ac29184e285d721445c082eb081116e6576832c8b471724784458995823bdc50f42ff85fe0c2c4e6452d914e2c6228dc00104da229c162868f1595140e27f85031ac913a631c8d8b1009135e6cb89e8844f140411344a3890614b431c442988b2141c2c485d6804300844e8420da0f21a8459840af84da280201cd0c70a3500060008b7102ca00e400081ef015e229409cc08707ae0cba057c039013600040fa803903de2bb40fb8339096e2122056c1a11c5102563499192800303542038039041a000408c8117015e47f44bb83d509a6135c0568e95012a056c0fc81a102f618fc6a38e01094502be00080cf012a00e4106815b104207e40d08407041a099415e87e90482270c4f48de922b902560b28001858600e410680011f4e3b24615840110320f542148039041a05a409c809504da30ac1a78ec9029202f472f8265198626342744069940a2f1c4fa40218cba199431d400182be00e41068265056e00044528f8902f20a143f481c7096e16cc12081571385000615e820d056e09940af8407007209b405e80cf104206d442488ab1bba3a4c309802108023bfc23884450002113c03480af14b2291476b89c2815f441c0578c6315462b3c28a8acc815f1db44f44069817a213c4e189f51aa2354c03285a300d2319a000c149000227a47af89c28043083420380cf056e00e40af88211d260af442481b503f209940a4826d017a01142008471015e0084227845510360e542dc86330c5a0f748b1841c8b7320cc274cf15149902be0228039041a36b4057880109ae13a453788948b1f0b54749417394a6098201cc03902e62dc2107ce930b72163c270820e8eaf201c1ce464b81923e741cf407f872e43fc283823e807303540b982b7041a101c2008265007201fc0678da51f4e1da203fc40700720834132840105860af40b982b704da0bcc067832d1b4a3bfc7d38757232640d4506403984ca10042038039019e05cc325820d04ca0b0c0b982b71122399403f87d50476136426884e1073616d453b48918eca1da669a87568c97090445b89e88c6b22445514039880e100406782bd065a0b0c0b9820d029202f492080391156020c45690350276056c1ee864b212e10a472f8d9715f900e62038401019e0af419282c7058605cc15b820d029202f431a813501de38ec8a8898909b6162c73481f919ee1d5c0ad803912dd18d6196832504da227c58d86351cbe18cc1ee8e5b09a2447231ac173113e)) (q (ReplayFast.packedGroup 6 0x19b228bc0390a2d1e1601c87e280b700e402d441d807210720fcc03903f11da61e186968e3f363c6198d7f1abe39ca38cceb9049113767068f9109ba2b22226ca59137627144de844d138105fe0128f310b6a05fc1e547078072274c01289d4815f41ec057470191ce02344b146eb93c6279484189e68cd30f5c770466184023bc230bc0f31d3118561018f28890b00e47ec80bb137d02ce01c823d0472294c00a8025016612122d4c2710191169e01c820710d903c601c8dab132230d42c280f11ba515ee31b832c8a8b05947db451f811a263a013c039004d12764ad89bb14720c3c4b5433d80862cda19cc4011fad0cd601c8c6284bf080487e8f6083eb140437541ef8072097c3b44139851238ec00f8afd1b4d00e60fa8ff516a22e0c09c8b1100720cd44bb8af31fa22c847f18b7d09f62d1c10a866903de13bc1ea83cd1c0e2d8c24e801706b601ac29192431e7e15fc5b4427d80d6148c79f41f79e6a268a0fac03907ae2c445c48b7d09e22d1c2808039042a07d433481f70cc20ce45c1833d0c722ddc30c851f0ac60f345b1835b0a4611fc5b48fc916a215ec718827d10923eea28fc0390a3e0f345b1451f8a460d6c5be84f1168e140410a847f0c322da42a08fc90f223c3c5a8433f841a27a219ec3d500710cee1ad806b20ad0cd601c83b116e10cbe27b82450e023fe201cc03915e50aa62278470844313cc79c4039968e2d6419e833916fa088405e80011f6600e2110cb5904422df4154833f04ad0aa65a380370ac6329201cc049006e13cc28083a900710886110832f170609f61238b5484432d545c1833b067e088428e852504722d32110cb5916fa08843ca873b17de2bca110cb5916fa13cc19d83390a8a184c17d41e1889e3f920c5cc990486321208acd511a55044e19a85c10f09019e221803d06ae15ec06f85a91cce044c08a86170c2a1ccc39c81fb03161c1c3cc883904fa169c0968efd0b821c6c38f87190e2607843c482a900ce147c110478189ee1e02652c3a9246927fe4ff8ca48dbf1b7c3dc90be9aa70f741fe904080bf0e9c025805e8b5313d42d48ea71ccd201672388049aa3339c1218d0c8f3b41fc29e867b0f3928fe032840b0056091451f48a197f222846124d459b022aba69fc10506160a7267ec2b917fa229a67bc7e10c7932c625a809095fb491471182888cdf19ac3374835827220d2455c1ed115529be09c8a6e941b04e457e421b84362832263c001098d328e31d8ece8cb719ac32d4bb1863e489a00cc0191c712ce65d8894a8a8713dc2a14af789f62ce2337c66f15ed324609c8dca98f704e46c14c7385fa3b32633c01b2385318e418823a989b010c6fa4c0b8866302a61dcd3f1876326c21a8d44987710cc2208c9083bb19ec0ee450788c61184283839a9853121410380ac841b08344704bfb95621a045454bc7809200dc27b8bef075214043999235217a0d847398df90ace08048978f628f570e943d54bbf80963f3c7de4bb99b6631041d38dc8976b48c46a74b7b83da079c0e0486582ca43023eecd992366219239ac6652132424a272c2fd09c91aae01780930fba423c23241998e661cf439a8df90d5606625aec1b90c7d2cc65e38a048dd71bac7b14115807a04520dfd07b14a606fa540ce651149139e54084e6963300040388dcc85d305e470e82e8915707ac0f788aa88bb117420e465f9ad63342172c65f05c907762a5853d03b9051e0a388308cb7196c156885695fb06e40aec15d1b0520f6221883c95db06344af4ae380863e521f2d0031fd2401c7de83e51fb905760b1815c9507360c0ab415d8002057253bc1b11be2332a537d0c5036e05840ad8dca94971f5c06440c38186217a518c3af08f528362ac915a93d7161c74a8f9493af37bc06249d1a42e09524e6c65b24a926e634085dc8b5f278c4f288db13ae16bc4f649af8c0a43624c6c4d909a23cc4430496fa0f62d4c0e047978ab209ba3bbc77706e11c063cb87008a570bdc51844c5847a08dc26c852b067e1312491c5f11ed5119623284610cb6198c24e8826917f07f40468e6c82e707b40bc817285cb0b945dc4191838e06444af48959c763e8c7ac48918c7e22fc8e1485d8bc6217a40dc5c11003167c7ed47df84063e2a3c7cda30b651dd6100805d0d02472c7d042e78fd20b9c11f852b214d1da631d841c8d2722fc74f45d18b92217208dc65d17f5026e01f80010136046a2dcca671cb5149e20e82ad105d140e10d87df047a08ec26f882084fb0a4c13e44a3896e071a153c44f0ba1083e2818d611b71083602e892c815f39e41ee402988f644b423a4027804e1dd40148095896e18fa014c02710021dd4104826500520ae413480af0002033c04a81a3035e20dc093820f247a090417489c3054e149a04ac02710021dd4104826500520ae40578fa51cf618240bd8f550482270c0348c26804f02bc3ba81bb012a362c01486850bea068420082091002000420380cf0a2e115c7b984fd07ba083401384a286bf47f41ee4095805209a419382c7015e1dd40dd88010412099420082f30572176407d8001080e033c28b8513024e20dc7ec8121110e00c402183dd010602541cd845b09b23e8c75a4095800209b405e835f0b72249c3b489ea80bf017c3c79002805309a440080af04ca00041368407019e11ec04a8d350052) (ReplayFast.packedGroup 6 0x2e2c27c83710e721de40a891e517be2f545e4843717c90ef65c584f900462c7c58e81638eee47920a8d04f077501361ec8b1300472e2c0b184f50046013401d91e306e21d2439c877923ca05445e783cf17bd0546011804d00762e2c0b184f506e21ccc39f8749097e05441e78bd1158e113c5814151807613d41b887390ef247943a48bd5079e2de2026c04d02a20f345b24151809a2eb40118df7078647ea026c0231716058c26090090e9e1de48f2804d176e130425e8ab715920ffc2588acd15a214f44fa404d87aa1304804874f0ef247945bc402396e60ef45ad802302a201345c5816309ea00ec8f18443095a166c22083cf07ea2cd459991f7074a2bc2220c4411786186c25b84c1097a0f3c20084b1179e24344d3808d1c05186e55983a51609166e2278b6a895b12f425f8ad909622b4a244c4c1097e37021facb8b0886008c0a8804d02ca110423983f508a606bc08f4441898212f456184b115790fd623d81d103b6077c06783f509161a14559895714e2244a026c3bd009a2e2c0b184f5176e00ec8f18bdf1616122401d91f706da2f5439984370e7e0e0c5e44151877a01345c5816309ea021c0a88bb70076478c2208bde89130ea45f94441976e0f7421b8bc916160e943f6838282a32e2c0b1861b009a008c26084bd03ae07440ed8649088212245508947157a12cc4cd8107032e1b5c36a86cb0e4e054402e890504d20d24548448980462e2c0b1804d0882186c32a864f097a10041ff848909662b6c3ce89fc8913186c244859b020e12b434d89e900ba238234dc53d011a243a2cdc95f0a7a26a2256c1d703a2076c0ef81510d921b3436a86b9032e265433088d08913195432789530f3a24b2220c4410b3612f4000846d15ba12cc7388a02888312f425f847315a60004259890b134a02344fd43bd809a0e261ea8b78809b2e2c21e843308822dcc5b581630942008c043804d07122c8c8fe84d31f722d7a1c4cbab086e0f72026cb5b079a130425f8b6516fe402427f874b0e820e240268b4882c7008c5c584c1097a12fc0b18bbd17da12b41ea8bf5086611045f18b4323fa0f342698bd917ee3ee403583bd09122f32256cbed02c62ef401184ad179a0f345ec869b07aa2fd234dc06b1716130425e827b077a2d0c3a780430d36381c8f484d323dd12b65fb8163177a12b41e68bd8895b130425e84bf00d60ef4244c74b0e823ef4587427b80d6130425e90ef0959058e5f68b8b09f2008c2448bcd04f62f8c227843717b21d24605843d16863a245fa902f09b611cc2468163114d10de22783eb1d9509ee5c584f9086e1d248f48bd90d360f3c39c827b17e912265fb803b171613e401184bd07462e0c8fb8e4f087a2f645f18bf509122ab2011c02316e60ec45ad402380462f2a5b4cb7d16d1008e01183a1171613e48fb803b17822f645e68b83087a0f3c5fa4bc189f247dc01d8b690e661ce439f877907022f041e791eb17912f2e011803b07422f2c5fb8b0d16d238cc1c14c2987fa2ada011c3a1171613e48fb83af00462e2c8fc83cf17a1008e5c584f923ee00ec011873917da2f443bc91e5079e2f92245c74513c63a44228848b08392eee60783811775303e57f83a717752c0e5e08383160512b625e84ac9817110c3a4d1e10e9242925c4d1e117a12e0e1d1802316fb38cc1c04b7787460e025b8c03b16d313dc1b64383898212fc02583a5070529c602e86611dd205422fdc5fb14e1239e28988e696c705e418e81c296b3217c89c907c96ab08148d44b51858616ca5a6c09307311936326889896970f5c1d94b479292482c4cf449b805e108424d4b398b2207e2527c2651435179e29785e68a133c742848cf6947701c4137855917e1289e0258c9e926b31441228c8491df09bc2ae8260889728ec4778a4f126a112c5134b37988a326c6058c0e83fb257c0ff81fd11b12c8618a88169623325c01e8d28961331a471a8d18807300e467e46ab80721aaa22ec03908b926fe01c89be828f00e40a34b01807230a20aec03902b929de01c8a7685cf00e41734831807220c23c7c0390f1d119601c8464950700e4541469380721a4a304c0390c11201601c88048a4f00e4293475780721d5a2c5c0390b150b9601c82e495fb00e467845b9807216e2282c0390a092bde01c8e5a815b00e40564af380723bd2363c0390d8d2ad601c8da48a5b00e42964aa580723a4a529c0391d1d28e601c8ab493cf00e46e346078072181a4f2c0391d5d073e01c81ce93c700e463849d58072385a4e9c039169506be01c81ae938b00e458049c1807236724dec0391671264601c8d08834f00e40d340b5807202d24b1c03915ed15c601c857092b700e46c4494b8072252a473c0391add03be01c80ee836b00e40da48c780722a9245ec039199522e601c8cb488af00e422b48a98072231a453c0391611221e01c888690f700e4454486d807222f2421c039117120e601c88a6905f00e443d482b8072210a065c0390195129e01c84a683d300e40f440938072024a403c039100d179e01c85e6905300e44174827807220aa408c03910511fd601c88268fd300e440847e380721fd23edc0390fd11f4e01c87da8f1300e43e9477380721dca3a2c0390e891c3e01c870e8dfb00e437e40b1807202c234fc0390d3d1d9601c8764856700e4159466d8072))))) (q (q (q (ReplayFast.packedGroup 6 0x8c2ca86550ca619240eb817503b642d456e41db8b9217b4408846683af12f406e8401121a0ff4556801b038e0bcc0ed81c1105e082c4a88a9900ba1e8a09dc01b00c60d9c0118b43240610845f681e1179a0e8c5fb40dd898212f455e817b003603741e781c104162a448908947038e0bcc0ed86490de6130455b84bd157a006c89089470216292206ec4bd09822af4031836706ad006e09d801b01f6018c1b380230b2a193c0eb81d10c920c142c28e89060e0c6c200835707ba12840ee82f31d66397c06e83f113a61a3418186230f921f2c36d872f032e0d244c3430383ae19244d68913187e2a7a0eec01b00c60d9c1ee84a1004604ec18285851d120c6c1ab83ff060e0d5434b838d240e0c0c4d6897b135225940ee895e871b1a8c7a985b308da047a1aac13b0036018c1b3802306ae0c1c1aa92070d46208c08f435582760c1400d806306ce0f74246831b07e6008c2c28e8908b607e41f889d309420d5c1ff8307060626b44d4838d06aa1c421c6cb1300c600ec32a864f17421e74255435789660f7218dc3070036018c1b384c115860f742608ab70276193c0eb81d10c9212cc4cd841314910c1e09d801b00c60d9c25883dc860b006c031836707ba04ec00d8edf1626018c01d86550c9e130425084b109660c0c4cf841f101e266c4d6897b07fe26a418384ab060a1e72183c06306d2008c09d801b1dbe40fc1ab8bcf17b22e5c026857f0a6a1d9c372850d17ad0c0e09d84b1094203ec58980230b2a193c26081d703a2192418181970db61f243118ac30802244c0468a04860704ec25984b106062a1c18d8306860704ec25984b106060c1a09dc13b097a13041fe8abc827712f409d895109822af407d81d103b6077c556840114e2243209dc4bd09822af425f8ad300463ec42ca86550ca619243ac8add027611ac55683ff216a2b6a09dc4bd097e2b4c0118fb100362c4c71186a317a22f6c5cc91e11c12013200dc3cf01f6008c26084bd079204ec55e83bd14c6110400d838d128e11842e48fd9023e0e6c848817b2446049434280ed10210e3600d813b0002103422084bd09822af455b83cf0792008c32781d703a21924524838d158616cc911841308da2164879899b092220ba1c6c6870c06201c31e886d21e6004c00f87d502f62c0200dc4410276130425e8abd078e222c1e48b13071e101c482801b0fe2266c186c08d13e5006e260813b079e101455f844107920e341de8a63097a2af41e2888b01f6008c4a384610036292408f8ac3061a2a441a6837e861b076c18684e2888304ec26083bd14c60f2407d806306ce123c22083b2891f008c4328bed178a09ec5f4446189822b04011859503a2192489744418046165426081d10c9211ac2348947225e2b021dec3c9077a032209dc02302760f0c7d8413b87860fac1e783c901f6018c25e81d103b6077c1fe840107fe2ab44868adb0882119c09d8a7112a1110625e8aad15920d9c2e48add0a2a2f8462543c9897a12fc76583c315a50ef61e780230d4640fc1e484bd097e11842478fa308820ef4554448f804613047d883c31541118601186a3207e11842c38e891f620ff424781451b0a09c410e80fb0b2a13043248a49080e0f1448284ad056a006c5488ac3061a46bc394870b053112b626080230b2a194c0e885b315822ec47ed8a90891f194c26081d103b61924234846b1582251c8fd91291491118625e84bf08c10f261e4806317ee0ea458743c980460f3c81f86a3097a12fc1e484619f4611041f58f8d15a5110626084bd15790f260118063079e2c4c81f82c701d600ec7d8848f07860f1c1e484410312378437a80db15f60ea45c8444180461a8c15b811e8793008c35185871d1205142c881f90792058408f43c980460f2400985910d46161c744814503f20e8410e84c10fe206b47d28947081a241402e8c010d862c1a1e4c9eb1bf90ef61f58f8c84f72c4c031803b07462da2031cb1300c62d6c1e68b7f00460e844bb8b2307aa0ef45bc827b16c90ef601184fb0742381c00b8b79086a008c57a8b7316d60e9c2c28e83089e2d7a1c8c43523b90e261f583dc80c72d6c1de8023098212f425f84fb08820e2425083cd00c62ab45508aab110648240bd83c90aae07041c88c7c80c7128484a802307560ec403183fd1d95018e27d846100c61792255d1e11c2a3f2a220cb1307aa2c8c20f818f16f1107e260899507fa266a1dec02316260ef45ad83f5875625da1dec023098212f41de8bab209625dc1e683d507fa2af47658ec11ea640fc53e8a63172a09cc52443bd96b6008c82583cd07021d0c3a68b8887030e041dd8b0c809b15fc072841e8047008c58983d700990eee26084bf1ae901360268b5a82c70eec5d6404d82c601345c5843d16f1058e57a84ad009a186c01b83bd07ea058c026861b15ea00dc1de859b17e9058e5c584f906e21ce43bc84bd02c612ac30e8a6f17510fd6026861b15ea00dc5c5869b0d9211043af91e907ea2e12364c61b15ea00dc5c584f90e660dc234dcb8b167e058c5a1461b97162ef40268bb723e62eb401183d1162d166e0a8861a895b12b406a802315dd12b60268023095a008c5c5859b0d3610f406a8b1c8d3700dc5c583bd02a2058c30dc3d117a9058e27c81628b37008c06a8b1e895b035458b4441874a0e0c719883c87eb) (q (ReplayFast.packedGroup 6 0x2a4c54d8a9d21ae28f21c7c19d13f627d44968c4314050a6e1c7819d058a09fc2c3842d1d8e0ed46588605180209c42ca8391127e2a4c54d8a3d11f6042c14d870d0eb63adc7768a90853709c42ca829a872337bc65f872d0eb61ca438586051d8e0ed477683911d8e0f4463c80fb05350e4652b88f11d6e292214cc30905310e3e0ce82c5055a0aac0148e22871b15cc20e4383840e3a8c4258c5a870326bc81f81c685d71df408a83a91412438a146c937147a1f7c528427b833a3daa104c001235906762d585ad03be0c8431b85f107020e0c1b48279058606740ed82a5051a02f41048e4506e2156c39a909310323c944048fb7088a101c6cb803105d627a20edc26d00e21fba0cec1df06420e0c1b4862d0b5616b40ce8551148d06760ef83810c6e0f742d685ab070609e40ef82a504123b1c16182b906420da41c085f106460bcc8c9892d13ea033c0ed819d04f648e44e189c90a350e0e0ef862d10850e060ef862d0b5616b41c0827910850e060ef862d1086077c19185ab0b5a035403887ef04dd09e612782790ab10dc600a908886d3096c8a141df8d0a077c25b89ae83bf0afc1b4837103be231c83d41df831a03542f482510b5616b4342826f147615640ef81b286e30da404382bf05720b0c2f885e90d0a390412885ad01f63f6441b8fb120be067c01f81ab098a491407384a7019602846b98def125a23845ee8ee901890da615f82c30bd21a1412885ad096e046c31e81c71bc2142441b84c504c20fd419c8cbc86af056c3c64113935e2e1a001c00302250d5600186de80cf000c0334337800636c218dc003066d0b4600182d0861b000c791430780061b8a182c0030f050c0e319862d08390b963ba89da855332c487587d684f7313c31b909483c3081c418850283bf18ac20e4199809214040cc41dd8c0a44620edc40712ed075e0db8b5c83a309bc1ff8484832720740ea8c30831b1a2c13680710b5616b43f785f10bd2210c64e862d0c060b0c0c6803f106e3ec47ec8b41080a0ffc1cc8508831b09b42d680710b561fbc34585e90cea2e1c421862d0be206320c7c5070731063615c80f302c730246b989c282a3056c0b0883481eb30e4623843f181901360ab8a4480470ae442b401b85ca055a002c1a514ed000e0018b5f0046013400285f100360ebc0c78865176e2cbc07a8baf072205443b140f5831e0ebc0118585089e078421b8427003e03d474d8ba70739006e00d802300820eb477d404d809a2dca09dc3d10d5501365bf8023075e21940c785f115ea058c5b5813b167e10c40264163875e0aa209dc43923be1eb2026c023097a12fc3d687331bf21d7c20c804d01b22cac4c4829f02750376028801f007e067c0d580b4800b03745d94003800600141d183a51619001606e8c0e800700145b580dd00062bfc1dd874302a31d3400d83d102c62ef2001c003004616145bf84f309fe2ddc39f878b004623ac2da400389da0e0400d800307a22d9206ec3d70035001600d83d7000a03740a88b2e81bb0374002818d23b90376002801b02a2037421a83d9176d063e1ec801a82a300145d9840f06f6006c5068151009a06363b087411775054601184bd097e2e4c351903f1f1a3e8c569413b9ec62c9a06ec01b07ae2cba002c01b000a10c406e83d917c903760028431087204ec1c1873f0e662fbc00d80dd141a2fca06ec0dd003504ee00d8af1141a2c2a06ec3d9167d001600287330e7e0372002c4bd097e04ec20c8417000a132c1b8413b8ec21d0406ec48907062be200dc4bd003603744d38b1309822af4200890d011a27f200dc0dd1626130400d8ab70802018e41289f48037006c591819302a2063c25883cf01ba2c4c031803b098212fc4d2899b083e267c4d6813b07fe26a429e81dd095610e45e74151831e12c41e780dd098212fc2078151134a266c20f899f135a04ec1ff89a904f6076a0a8c023031e12c41e784a11626018c01d85950caa193c32481d123f62b441ff8acd03ae063431187c70f422d940a8874909e615a20ebc01b1626018c01d8b3502a22d0a0e8c01b1646064e58984c1020e07444a38001032507460318b13031a075c1b4818f09620f3c25086550c9e10041ff81d1011a244c3ce890e83a3128458980630076008c2ca864f098207440ef864916ca2e148e38e0316fe188c1d48e2083af075c0c784b1079e128458986550c9e13045508ab306060ffc0c68aaf0f3a27a20ebc0dd00360e841fe841f03ae2dca181c01b00c62c4c59a8b4309ee47da0ebc4c1156e3b2c2358947020e2c8a0c7c18f04da037458984c107fe266c0c9c30d1209063e031836703ae0c0c06e8b130982266c55f808d120a00042038947060a0f1c0c7853d048a2b0c8fd81930036018c1b38023165a041c3198b291676403c349430580c60d9c1ee419380362c4c0c68193167d0c0e0318367098227cc0ebc3c307b9063e00d8b131686063c5fa40dd81ba0ffc1fe818900c60d9c25e84bf03ae0f3c25984b723da2b4c56d8adf1592077421c81db04f62fdc90183a3089e2f3213dcb1300c600ec29e84ab17ae2f3c13d91f483b72c4c031803b17da076c5e841dd80362c4c031803b166a2d0c0edc53d0955075e06e83fd00c60d9c25e83dd07d60f0c5568d97097a03741e183ff15b60ff455683c907d60fbc1f6801b212a) (ReplayFast.packedGroup 6 0x25aa066c3031a0a210a04dc09b01a6033402d40f59ae627a2026c163031a09ac202804d07ae17c46cb89ef07b217641368aa30e3e083c5378d4901ea39cc6924163809a0f5c1ec83ff07a210142b984fd04d6099c345826d00e21a8427482b90586058c2fa91f11b2e171c03c8ca3132218d20b1c4fd0d1609b403885eb133a406c41482fb026629145418157013a025c0d5848481bb276c027c68116a9013616183d707b20ffc20282ff003e417c06e85f107ae0f641ff840505fe013c028801f02c60e5422782b9009a22f46cd404d87b20f5c202868b0ae6215c177804c82c70374202847281bb0ad41eb83ff080a06342f4868b05520f641e882ff00a2007c00e826d00e2260491185b7072e470476084490656001406e823d02c50cae202818d2446366a17fc68b055a0e6c17f85f5031a488a17fc68b073613644368399089e11b42f8826d04ce0ae479b82ff065620cc551883305d627d2195cc7b20be20dc0d580bb00b50bbe41982ee85ff29bc5fe883315460bbe4598a4c856b10141ff8b6c855b198c2e4875685531c3c2c285530ce50a2e50b8db712010a1e64984431a9909ee1398d0a843726f44a587f5099a1144249417f86263e0417d41398fee209a077c3690f12009414680ee81e704141858c88805309a406a802881b72e7c66f4029800203cc1328029058a0aac79880d7066900a600080f304ca0b1415582ad01b602c41208139099e13440588c2f000200a481f84a312be19144e182ff191100a600086051f020bbc7b4811f03c606040228029080e0ce459e8e27072d04e67b580f38162161c2f48685057203ca06dc0b10b0e108c34285e901b603ce14480f3004a279207bcd350321036e15c84228163161c7a4817f016203dc06d83d30272086c09e834d055a0c9418185730705086e1d980d7019e100c049923303f104e610e86370c66036c4c680f7016205fc2c38f4921660e042c38289004a22541d981259d6a0f7206dc5870c6605fc05880f701b618b42d68fc505aa0a2400f8e3b216648e410e83b3100e13ac09c87d10a65036e2d680da81ef02c4203828681b7161c15c85b4816318b4319817f016216b407b86e901b6086c13d819d0002049213dc0d52325086e05885ad0c6618b407b86e901b605fc13d919302fe02c407b819d0515036e2c382d501b6009410d428b85760496322811f192503de05885ad033a18dc316817f0b0e3d2431986a321663f141448e3b112a48e416a8017003e1d5c70380f7024a09ec8c9828a824b0494145c95f0c8a32cc37541258196464a07bc0b10b5a18dc31685870512005c7038895000209ec01282b5108502c60bf86370c66161c10e80b11f8a0a2444a831f004a16d44c684fb058a000413d83dd1d6a1f3c22f878e816302c41568302816302c4143827b027a03dc0bf85871e9218dc215812505520a2c01282b58f9e0f72154c2d5063e15cc13782b70abe1f7408f9193089a191465985ae816318cc132826d0b0e3d242dc82ab01ae02c207bc17f0c6e18cc3168587043a17547118f53060603dc3eb8807131a10b476083f7055209b4132856085531754181817f1ea6388c3eb86370b0e03dc2168ec107ee18b4319886d05521f54422827b056e464c3228c9282ff05fc15a832b01ae033c57e844882ff0ad42c38f490c6605fc00b844922060e3c1c843a39b320ce21c8c17f027a047c13d828700890e3e52987e30ae63a721c0c0cb04f50ad62c38289056a0cae06b80cf01dd0ad62c38289002e05fa13fc45512b505fe143827b0b0e3d2431b862d07ba248c268817f1f8a0a2444a831f004a1f3c1e583ef10f505fe49185ad050e09ec31b83dd0b0e3d240bf8ec307fa0fac048832a82ff0a1c13d863707ba18cc0bf8a530c6e09ec14383dd124605fc13f82d50b5a161c7a4862d043a0ad420283af14ce137c1c081251e9a277c24d845319d90e0615b8c1082ff18dc31985870516493c0bf42b58ae61032143c6330b0e0e04143862d09f60ad437485b4856b0e3c2c38381050e13ec319813d043a15642ab87070b6a0ad415d8210871f161c1c0828b002e0e421c0c381002e0e3c1c8c4fb080a381a1c7c2d509f618b410e838f060607241e68532871f161c18f84fb043a1e5a1c0c31f09f6161c10e83810f2e161c14482d509f6087418183cd0b9d0e062c3828909f618dc319862d043a1fbc374898d159509ee13d831f0702161c09e8dcf051218cc5298383856e3a741088afc87030e042b98302870304f46e78587055a0a2213dc587027a373c145417f804a0f2c65684d102fd04f613d83210b0e18dc927828b004a04f43e786330c5a149a09ec27b0b0e0c841458287027a007c01286370c6618b419182ad0a4e1a4c1c088bd0ae628ec27d83dc8703097474e83ff01750a3612c823684f70a3481f83a30c5606cc32c83810cca0e0c13d84fb071e06742c38287055a0a2c09e87d709a2133c83d8391005210147118d731b2a270c6cb85ae874709ec146838f207e134425b811b1802071c0d98391a0f62fc21c7c58705620a1a1c1c587051a0a2c0ba903f040e0a6e25b81c2851b09ec26885871e3e18140bc829b07060a3214dc20b04c60ac451c428d853606746f782710b2a0e741c8838f197e1ca4385828d06120a5a146c28d14b10e7630284b718010e466f78a97127e))) (q (q (ReplayFast.packedGroup 6 0x40388097013a37344ed8877117a03d45398a3d05fa1ff203dc071027101e6549807905e6011c1038a3d015a2a7c2d080cb038244840ba8179153224f42fd8a7300f6027c15d8a9d08361f243918487081e30ea04fc09f147901ee54f85b3057601ec52f40cb815a2d44065407b9532490c03d40cb947a2a4c0568a9f0b42011c64d80cb13b6043c081800111f621d443c8149204231b4670804901120f5445983e681972a4c02382b71c760f546b440ad896e01e41908a3d008e081c0e0912102ea02b492186330162067453a84c500f20c8453989db1526011c15b8a5f109e0e9413984351a0102b61038047038201e41908a73147a2a4c1618a9d0b3e0adc04fca5f22a209ea03dc7591f2e2a5a03cca3d008e128c02388a502f6071c25082071d5639941808a9914e6011c03c846d0576357203cca9f0bfa2a742d98e770f7e1c5c71f827102ad00fe0238c2a800f035401f8007036e067c0d5804700f2098c158835300f6027c6b9812100b6442c1fe83f307ae135a03dc1b7035603ac32d8e1d00f6141203cc0cb01aa001c0db819f008e021c05682670aea15cc08c8d7300f2494404f84d909a203ac32d821c823337bc4708a03136a029c4eb86b90e5628dc4ed40ad8196035400381b7033e06ac023803f04de04646cc80ad1f2a26fc162837d19c5032e06a8007036e06e40cf81ab0bb2013415f82b904de032c08c82e905f60f5c38f4119807e0f4403c841904b235e404983fb0159032e78e819d1e1102b65a5840c800f011c0658007009a11d2003c0cb008e11d406a80cb015a011c7bf80970be2075c01f81b7037206ac23983a1137e0afc2f885d91ca60ec41fe8ddb090a093c3da8259000d02b61eb81b704a2032c0dc803f07a202b408c85f11bb60e840eb85d91ca606ac15f826f0736093c92b800785f6346400389f51662345a003c0db022a140400382208233011c23980cb8196011c09f905e819700fc2a2819f0196011c01f81ab0ee606dc12881190ba211ec7298e4b04c60ff42424119808e28c415f803f033e032c72981b70356024c20c80470ee6392c23481d11b32418a08bcc99190a32246438c8f05921e0207ac513154902d609e85b2815b395c7074047808e045c05680010232056c05a81af09be068c4b882bd02ca081c13780f5048210140a840ad822e04640ad80b5035e137c10388310c7602b20a8c9e90ae615d46cb89d30126063a07ac3d5016b02d410480b502b6045c08c800100e2137c1ab84f908c2054400e817b040e045c08c84df0a26000407a82611b32424c83483dc81eb045c08c81e11cf20f742689048816b011c0ad81650586045c103840507fe02d431f8c01073a3c747b2826707a625dc9218b8f08c60e5c6cb80f4816b0ffc2028047057a059416181170232081c00085b3016a11840e284df0fca0f5c0498d9713de214c6c940b582f6067c0238165040e099c304851a815b011c0ad82b702ca045c08c820703c21f6c2708179026a0bb2023c0ad000201c40d08207008e024c3f8807d0232045c0ad81b7037602d41d583dc816b01c405a84cf06bd011e0008071015a0cd403e87f1008e045c08c81b702ca137c0418149078e0f3448a924113d210241b09194866b045c08c80ad09be06dc0b28335064208241468405232636fc4f443358376045c08c80ad09be0b0c0d081b7057a0adc0ad816504120c9c2ba85731d8211945e983350a37464c0348d468a0f0f541d94503959a2adc5f58a9289f3000403886570f1913de1238aec861f11f450341ef823e21a464481ef09e6235418788ca89e70c2c184895e83df23b446c8315119901ee03d81ee8287050c67644ed806e32921cec32107390eee34183ba851b01ec14644e389f61792266c1e3115512f60f684bc895b07b4256443784da10da265c8b909d50b9e0f182e680430944010421d843a279a263c359177d13164b781be893f061424f44c18cd614b225fc341197d02b60b080ac897b078c57944ad83c61b1a218c4ad198a32bc2188cba895b368421f8c34895731fc60144a784b608f4300841c84bf017493581d904bd126e0de889480af015c0528fa0892f3efc50442ad855a17d2249c07922a912467668ec714a90d261a48ebd1519123e3088382891b0c645024489a2a62712230c15b02c207e222fc18d183600cc62f445b833a048a229c02d13b511462c28496889b21f4196444b802a007441b87f8888304bc016443988de211a21bc5550aa6442a216c3a9006e13dc855442786b609f2195c6450655108e04e804488431a0433f89dc883f271c4fc441984a2379403c819f03560344017809f04b2016a20bcd19082725646aa44038a96029c6f68ee504610fde2c380b10b6d09f601984ef04f90fd61a6909e866b056c0b0833481a7034c4a143f189aa261a129c43f04a50fbe3b4840c879306840d681f8878f0f341d9403d807a43321e1c9a1023e32221dec863038d0eee340867d15cd0e9649a8c98831f0fcc0c7439b9d46131c4df439586a61a3a1c8ca631f362aea1c7cead18050e0e40383b28703444c7fc433984162d8a195c11f19350bfe2d08c9a85df17a418185ab0b5a15620c6c03b006e2fe2069c0d3031a246215ac62b0c621072154cc5719be091c668420f8896290a0c6c107021a24ca0b1cc0d1d163102069c1070216) (ReplayFast.packedGroup 6 0x7a408581a91911020616580cf01aa00c407d808107ba0dc40d74081879e0b2c2008407071e00c41c58fa5010205ec0bb89e90f9e457419a8132871703ec13482cb019e21241b8c12706e10b2e200840701aa09a4018800104da0b2c1ee838b155e2a842a48a8b156614f4338438b81aa00c413280830c1d0b2e1c780d7019e0a0413484a109660b2c4248513035e3224000838b15a2042c4ab438b84d200041c585a10216139c49f438b84d209b45278acd152614f471541e98216168464d922303d222ea165c1eb0942101c1c5826d1a8a0b2a1c5c031071624521c7c0d7019e0354140826905e60bec755851301f6049c1b88309062e2a7a1b8c26900020dc21c5c0d7019e1004203803108ae22da140c26d0502270c6bb8a5686ef0c4c0bc82fa866b000413681e10982107217bc2330d250b2e134800104da25145458ab3155e468c19a419184ca0b2a0a3c2f719e902f60a38692806300c420380012182009a018c407107e0e541ea83d7079a0eb400a80310086009c0c8838f01ee17a413480bd0716184c1778303229e464c8c28d370de21e54357901518c9064601383ad00860ddc018840704d20e541ea83d7079a100405e83e103220e2c1fb862d13d218cc06484510dfa24e45dc8d47073634da1f0c027075a0ddc1eb840104da099415c85b315ee18cc69a41459c4603240a28b38875b101c77d80268737148c40f9014871f09a442842cb85960e3a1cac0270002101c8608d4a87170ef4196437f8f9a337a1b8c26d1402114c496435f89be1fdc0fc4357869a03ac81a82d5035a0a342c58284867f27dc39487b303990cd610184aa80cf0a4c033430193d2276c8bc85e3140508761d6821c85ff042c17f42f9a0f22102176c5750d1d073e12d81ce85d3152c1c242e389c2160c2c390a685a7180c8ff42c9906e1a4a125d14903ff041c085896c834f16c4388858305d9062e6b98f371a6905b66b98fbf1a6905460c58c88829f08140ff88d281fb152407e403d807a322a07ec67f0add018e45e81a70c7d015e526814f14fe015c5648acd057e2a4c483820505ea3af439287171eae0ae4532405780ae1a14031819d096a180c31c405795a2015c0318a4d029e29fc15f89071526092c02382051f562b1c236920480af252452682bf1526053c6038ad1120e2b344fa815100ad018e4cf8acd057e053c53f82f900c629345498e630e5a1b6c0b68907040a065408280fc84970aec53241518a7a20ec614414f857e09bc15c82bf152603f4526814f02a227d418483fd159a0afc5498683120e05244e8872d0eb617642818ab71076223c83e84ef0d69054607e8a65159a0afc5498683029229344e887270dee1cb436d87290e261c942e18f4f02a2267c082830b13ea267c4838205103a2094758415184e22a4c34183311eda2b440a882c91592092c58d42c98bf20c142a48ab71b32092e11489f50a7a092a0a7cacd057e2a4c4fa8a4d00ae03f6161894880af241c10283091d7a1cac3d087270f521cb435d87290d962a8c3418893112e017433080570186076405188250116053c01c80fd15a20044310864d20fe13c42cb850d0a8e1b9a14dc11f022509ee0238a8084a320240238c4c843b113c09c420f800e027c63d41e18be60e520ebc8431481074e280822083a306643bd41cb86a208420e2d1730c0a0c4a089c319102d02ee6d78b568073067401c82bf03ae011c02d84b7081a025475081ad06e2224201cc0ad096e016c0ce86850c7e362c83c83230072044c750840c8073067434281dd1b16016c31f907904ae0c8c8e1860102e607040f38bf1094e009416182b90072180c3fa80bb20422cdc10740bb833a470c30190790d0a07746c5805b0c7e095c191860102e607040f38bf1094e00943fa80bb18762a8a05dc19d0c7e0c8c83c8d8b00b6470c301868503ba095c30081730382079c5f884a7004a1fd461d82c312920b0c02e81c511f5016e0ce86850ae6013425b8e370c7e180c63b826700720b0c58a81cb033a12dc161863f04ce074471b8c770d0a068441b8fd9017613f47b983ff2216016a05dc07110c213a41c580bb08ad07460ce84b70c7e06b41038e3718ee180c02685730d0a099c01c8b150397072c51f833f2041072e0268a4513863b8452689d51875071615f8def0572241c46488f111ea042c09681530d961ca44708309068506ee0238aa68373107c19541ab835620a20dbc5c50b2506ae14284371549068e0b08210833f011c5d2418f8a5e0b8a0a8ccb7149904e61cb839909b6479a087c46b0855040e0758f73008e048a07ac047040e070a065c34d041605ec1bf8007038502b60ce8685096e362c2fa40778082124c03b82f0813f00040b0815b192101e64ed8079013e08a41618a9d040e011c15b8a5f0b82021c0568a3d01963db45398e791f7e09cc17e8ec704ce2a6454d894d18e60b4c886871b0aca1ecc65091050bb9032e25e8b4f053502b604f8229056e0b0c03c8087153a2a7c5498a5f07c21ec437b8a3d062e092204fc2c3153a0adc52f85c100f228f404f8f1f153e43443d887a913b62a4c056902d09362c6a056ca9f153224f42fc8802813f276c04f82c3153a0adc52f8a3d14e6028403c800105fa074c54f8273010e23ec05685fd1c7e072c76d871c815b2a641e88ec6813f081c15b8a5f00f2)) (q (ReplayFast.packedGroup 6 0x9b4038814503da454c03a813a828b11ec0a282c4843b09b415882b900b61a1c0c9826708f208741ce828b07fe0712145c05b232636fc5c78237003a1d5a10ec2b904da0ac402d819307fe08720b7c5d50d0e0ae42b980c9083a180c0b7421d80b60ae41368479043a0f5c132d03d0732365a10ec05b1b7e0e641cb801d09b2099c2ed41c580b60f5c0e28d7304ce15d43fd86fd1b2d07160d881a5169a365a0c9ca0311c20b94496416f88f6483202dc26704da240450b826d00b605bc10e819313d20bcc16787270f521c94724872d0d761ca43d990a1148a2ac41ff8aa11dee45f41228a7b06ca0c84559419384da016c0b7834117f607144808995032627a20e2c9e904da05bc02d8341043a0bcc167832509420cb42ba844d0162053448085730cea16ec5fd83ff0e4a0cc40e2828b0e020234132899309020c120e2c21d02de0d0415585750942113415783dd12ee165402d826d05e60b3c39487b3064a15cc19686750b762ac44dc83ff0e5a1d6c16581c510ce158c6ee8cd710de2ffa165c7011e2e147c47f42af843a05bc1a085750942113402d8325065a02c40a683ff010625a453a911c8557021c136805b02de0a2e1a08bfb051508760b78341043a27bc24e82cb073a0c24295421d855e016c0b783410ac6346410e82d3041e1df464480db006a0aac2778d1a85a709b402d816f059e1c9c37b821d055e021c124c22904910b3e4fb8343040a240a10ec2af010e016c0b7826d11b627b410e89b0859726ec1a089ef05a61272157c2af048226ec0b7834105960b3c4f782d385ea0e744e742cf85960624157856319ca346c0078c5d065e3432165c2af048205bc1a08563093a339468d800f0a4a117c2a18d0c855f05bc1a082cb093a0aba165c05b059608e45c782cf1e622d82167c16f068227bc157cd190ac60aba165c16f0682158c1ce89ef1a320abe007845f1a1a48d466842ab8a3219040a48e6a838b08140e28b55018a1a0435c89970e5645da10ec6811da9020608f808080b70b0c15c816f00b62acc5518a4514c2251433e812d021607da0b7c26b1515016e136805b132a09b410e8901014e09b4135805b05562ab415789e902de023475d84a515450abe136805b09390aae133868b0906180c25885ad18020fdc0a68324843b099c50b413d807211ea070c2bf0b6500a6014813c811f3db4190813d0c7d012e10a8426802342b47b1400f9a2a003c1eb8c5c801f346460c83cd07620f5468d8d111a2e13bc29180111fd6412c2698d1d0c7e186455983a71a1e3ee46898ff3086615e43a7800f0f32143c2d240119a360f34688852300d60d6c1ea8d170762306401980871912071c664804b0556344c35686bf01c23fcc21a808f02221d4c02e8055101a0042025cd1b1a22317410e804b1a3108761578c5d1a2201ac019874b0e9a1d0410e80df19f210ac222844f1a1e3ef468c42af8092334210ecd1106b61a6410a8cd08097148c035835b09de00cc80486d307be11f410e80911a1e33e402584ff0432037c34e84c70dca111421242ab8a4601ac1ad80331c323fcc80486d31a260f7c23e821d0122343c67c804b0432457a14dcec119462e3c7a54287800e3792140c04b07cd09a6216900c8207010c0814265814e191c2a68a89103a263a0f4c837090907960239120838b029c0548a14825704a4095869c82730f6476040f184e60bd41678f8481af27fc64440d5850e349204dc03b1ef502060698c8880630ca43888c88804f0aac62d400181360004136803112a6080c5008a5706120d0c39486cb01022b34085880b13462b540968a69004e00a406440cf84962d1a018c401080e026c040826900620004067847b004e0b142ca802901920352067c40701360204134803100021a1401385ab0bd20674860802901e2035c0678d9681af1a0c0ce872104aa1ca43858595128a291469f8994819f101c20082af010209a401880cf01ae09940fc8139064a0c0c0c28f1a82734574173861722e503c6860819d0bd21a140f581e501e2365c415862d038a4572078c19d023e27a44a28a4511062a8c4ca898302160a846448aad113e18dc17782d31945035653c8d97128a2aac3ef8ab0813709a4000893f147a276c04080311526042c07880d5080e12dc73f8a8b07ba39e404d83a481e309a4000811f147a24fc549810b1cfa32241928031080e100454580f1094205f47d188bb03d204e42278cc081e309a4000893f1526101c5458081023e28f40858e7d191200c445d80cf01ae07a466080f108e6113c31b885483d309a42038a8b0062035c06a88bb080209b454d89db0102145454e82650d0a0b6c1d2409b813602040188e7f1cf2183a0c8c63d038a3222040c28101020644134832d0002261c49f829b153d0646165840104d2020418980010e4209b40f489a9135a14f40c841e984d200040408721062607a425082cb08020cb41408335000209b41e18952866b000434181910a7a255c0828f9e859707a4250826901020a04000826d1402257c4ed8683226624b20f4c26901020cb406a803107ba07a416589da83d300c406a83dd076a09a4040832d03d20b2e06a8265010609020f4c26900020204390831306861cb43ad840113e63c5c13289b481030e3c06b80d5050209a40188001080e10041658081077a27a44fa892d140a) (ReplayFast.packedGroup 6 0x11c0e3801701e904262ba838c8003011c10380f5002e07040bb8175021209ac1618c2b056e099c142823708e2005c0238ddd0d0e0ffc10381c102ea42540f282c30ac6062453a911d07ba15cc3fa81cd08aa0c0c0e28d59147e019488384ef070200020e6c4670fa63c446c541c598762932084c08f01eb09ac08482f306ee03d2084c109008e081c135832702f207042b180dd163222f43b983ff07ae099c26c89148213011c0e38d191832158c06e83a907ae3432078c995011a0b9a059c41b09d60fc2039c21103f1017e03981c50782077c0e6807300be07141e082ab07fe0cd4135826704ca0d947c387251c923bdc114840b041e0bfc157405f80e60734135826704ca118c1b285b300e607141e0805f05720e2c165822b01e1017e3458073039a0aac2f484c30be2017c133818a80e70f04135826500e609d4136407384d609941e08309039a118c1a187250e2e1cb4391839d071601cc08484a1096a05141578f571c7e1eec1658271016504261ce838b04d609941e08309039a118c1a187250e2e38dc3018109028907361e081cd002e09ac132830903de0e741c584b703ca0514139833113ee1c9438b81099ef20422139c19d0072362c21c41ef839a09cc0f7814484e709ac13283c104e609b213ac1ef028a09ce15082ae83df12c4301826b0d0e21f431e83250162099c0a641cd839a0b0c19841df8b420aba0e6c3c1038a0c5c2ce867904d609941a287290f660adc0e682ca82b7003c686405f869a05240e283c104ca3e1c39487130b6617c415c82cb00be09c42c38d6d1e9e0b92084c26706c901ce1e080730d1209ac1a682cf02b604240ef8f6d1c820cc41c581450cfe0bf42fe826305620d94165854b05a10426155810907810586253823682b70aac1e08029021309b404fc11f164101ce04f80b102b6017e2ca82cb058a377c2ec85e90bde017c2d585ad05de0c0c0ed826e80bf118c13283c106120aac1a187270f521c94724872d0eb61ca438586cb07c20f0c0e2832d064e05e40b0853d0a7214fc1678297053a099c1ff827504ee042430a8d4919b20d9419a805f1e7e3bdc03983e882c32e7431385f70bf21284178814505ee020c14d415b84ca165415c82ab06621f7c059c0c905c9027e1e0826506120abc2ca809f033a00a419880b30556118c4058fc105ca032416540b380523db41c583c104ca0c2467c8273056e0b2a04fc3c104ca0c24157859504da07bc086841b1912056c0b0809f05420d0c12081450e5220c4301870b1af20a6442182711e62481c059419185f60c9c64441878b063202018c2c304220ebc0188685030e327465380cf0321061e34283af07fa101424083830e62007400f8093030e12c480c83c5090900c60678030843703e401740ed81da122c10d408193320202275c20504d912ae08d84aa807b397401e44e99bf6295a272c92f12a2139449d44e7833a3cc2145cceb0f8501d648d89171f520a2a000c00100e9064e000819280ef000403b413d800204f2047c001011d137e00088ee850f000414341e9800207a20a7c001029d02d600080b480e301c44db435f80e20d7a26cc0011bb1068e00081a28177000405d40578002015a0e5c001039500e6000803883df00040f744cb80e2132a26bc0711a0d122600084888927000424943f180020fc226ac0012215134e0008a2e87df00041f742ef80e20bba10dc071043507f600081fc898b000441244ab80e21422252c07109d112760008a3a89370004737448780e2169a242c07118cd12060009068841b000410642578002095a152c001054911e60008bf088cb00047504463800237ba22ec0011b5d02ae00080aa88af0004479445380023a72228c0710c0d111e0008dce886f01c42b8418380e2060a21ac0011ce110ce000903c884f01c45654425800221a220dc00109a90d8e0008362883301c43fb440f80e217fa206c0710fe5101e0009166880300048a943fb80e21e120e4c07103910fde03887e0828301c40a0426f800209ba1f9c00108190846000821087c300043f543c380021f9a1e0c00111e100be038802e877b000446f43b5800223921d6c00111a90e6e00088e0873300044614397800223621cac00111c50e3e00088d68717000447b437180e213aa1b2c00111d10cd600089048663000448842e780022402172c00112150b6e000890885a7000447c42cf8002243a165c00111e90abe000890685570004464428b80022302136c00111a1099600088fa838b000448941b1800223f20a2c001121901c600080708033172c00c413f80d63f2c0c485230e661cdc70c87930782428c23e8446827710fc7fb4119956614f406ec05b155d01ee6668cf3182a13b4673401787b2101402683ff04ce0f5c00b8c010ff609ac02d808704da0bac03ac8e1136a280c05580dc802f0f5c343826d00e201d427e84e9002e1a1c133807504da0ffc135887d012e06c40d28dd90eca2d3203ac57307ae016c34383ff04ce09b43168075012e06c40d289150dfa376422e40758c5a09b4343903d10da245402d4017880a016c02683ff010e09b423d801700ea0f5c0e2826480eb099c03a4017809a099c043801700eb09ac1368118802f09ac136804d08f60ffc133813b00ea005c00f8dcf027e01ea09dc26d042206c41ce816c80eb013423d83ff04ce)))) (q (q (q (ReplayFast.packedGroup 6 0x18ec33641fb9386308c42a88b3041a0adc71d41e78ac6101406e83ff04ce15d42b981e7083a245437e84551a9105866348b81080a355401d856301ba09ac6798c23041a0e6c6e182c3138605845014083880a099c0418b8118d234a42b180dd1aaa22dc6118cf3079e0cbc1068165176907be4af830b138507a6018831283cf105c58a8b8083cb06b40f441dba1e6098203ec07d09b10676018847a83030234062416f9db20e147cd410182020f9a0b4c031194e470a0aac5150cfe05543d387b90ca232e20aac6bd0da219840ec8f60829b011c1038b1902d104de0b7801504d604dc0008155058904de09b895f002a053209bc0151e62067409b8267002e09047519251047206043f1847a833b099c00a8f31031604de00a868707a63cc42b180dd0ae61c3c3ff88b7002a0f4c79886870e1e1ffc31680b104d6158c06e8477056e04dc48a414d8ac603744e189f5029a280a0b7c5750ae61c3c2b180dd1302488c36187ff116d05560b7821c829b04340c4819d023e07940aa839b0bb206242cf832b0b66099c0fe811f021a076c51b84f305421ca464486cb0c6e0c940589023029a24aa0edc1db12490556086819d0312047c2cf81e5140210842f087b70f721b3c397913702aa408c49241e5874217641358a010a2a11ec660419d8b3e062415b82bd13b613cc19f89ca82c3167c36089da82ab0e5c15e839903f605541ca82b1071e0eb4135812d0b82280433f912882ab0e640c4811f075a0d340898031076903ce1d080390586047c079819d002a1a1424181e5002a1a142d186e11322330c4a440f385860e840ce816101e6055400a86850906163a0f2c3d5074200e40efc0150d0a21f20cec19d00ba0e8401c8149019e047c606419d80ba0e8401c840700620bcc0aa80f3033a374465441dd8ae620e20edcf210152029c1ff8a10833b05840798155020a017401882f31e42075445f89da82c303cc0aa893f152604342368a97007202cc01882f3002a1a1443e89db057612840468a5f02b21b5c36c876b0d721a9c76c8f0515320dec509826707dd055601c80b300620bcc00a8685132a261c0aa846d0576267c4d2897306861ca43b586a70906269a0aac26d123a01741a187290d96033c0aa40f381e600e44e182bf12da1a1400a803910fa1284059803105e60f0451e808d1c861cb41a140f787e60f3434b40f3857e11bc234803105e603cc067846314a224dc51e8e2f1d020d8a079c46f08d2005434281dd057203cc31c8603080a295c49b8a3d22fe1ca43b58a4d145629543538a5081e7128425a8642806300c400a80948063005435282bf139a3c2430282c31e82033c8b98c88802b0afc00a40258162227a00ac015004a0bbc1374015802a00941f980f703be16b40ce86850c7a1814207858d006212aa00ac5f1081a210c01286850cc61814079801502c2119200ac01507fa3bea079c2c30b5a0fdc07b81df01e60674716858d049632aa07bc19d0586047a012c1df0d0a076c31e860507fe17c400b826b01e6067407b8cbd002a00948b9845b113503de0ef81db0b5a10142f8801723fa03da0edc5f10b5616b40ed8ca71085077e2d585ad0c56077c0ed884283bf16ac2d681df04f20a920efc62b108503ce07988430b5616b40ed805681e7293430282bf033a03cc0ef898481e70afc0ce80b301e61c5c3928343152503ce30186050c5a0afc0ce8a93159229fc8b9899f1eae299415d811f01e625220efc2f5061625e20e6c1e7091107162798e4c8387233c13241c1808e221a0dac87102b506ae27389808353081454540bb829202ea0cfc3230d1239020c7c3a707c905d601b906e82e7085413e40cd8bd20332033c4f500cd04de13f841c826706ac4e040f58cc6130201fc2c3080a00fc25b868f007e12cc0238ec9240a12dc0cf8c4f026e0f541d98e75100e123c16e84de81af0b0c06b80f507420004179813281eb03d40318207008e39941ec81c281eb0e8403180d70002011c73288a505e60b0c09940d78586018c1d08001008e09bc0cf82b71632313c01f8e5f069e24a4592855f07e5018e1d08001040e011c06b803901ea018c1f984b709460f7c23287870382082473c8b53095a377412783dd0a3a13847888d59220e40840ba802b198e05cc641417582ea342c10c80df0056331c6708049067505d61498cff0056333c0b9cfed1c364032031c0d7074200e4000815f040e011c1f984b707ae1e1c10483a3017202bc798806281eb0e8406b80390002057c103804714b204cc17980f50ee60f5c1f984b71366025421181b302ea0adc2ca841909ae0e4c1bd897d09d21edc3b788dc81eb0e8401c813305e6011c25140d7840e011c06b80f507ae46d2099ca5914ae25342f18345147903d615b83a100020b0c347804708460004137815f07e60e8c05c855f0fc620842438173031e367c1c984e112b5035e0af83a100020fcc06b81b50172082206bc3d9008e22941ea8377183234641d48d0c80030ffc000804700b60f5406b819f240a425c6cb40d7808e000416184b70966035c2ba857307aa016c2d981a90fc60adc13384d50fea215c459897e81af0b0c000804704d612dc06b83d9114a0ddc1ea813300b5035e15b800104d60f6425b85b3040e011c4528f891d56313c1bb8285033e11c422783d502ae035c52640018002) (ReplayFast.packedGroup 6 0x296c13a83c104f209dc00a8a590cfe09f41378a3c84fb01e41e0834d057a0ac413189371456282c100812d1dce0cdc7828a3302d61adc87b8e8684ef09d413c80790a7a296c1e08277069a098c24a8095141628cc775896c84f301e429e8a5b010e08e425b800507b909de1e08079147a09dc2b3827504df09bc5aa427780f214f452d8275078209e413b834d04c6125424b427984ea01e41e08417069a09de1fe8a3d17d6292213aca4500f20f0413a82bd057e24dc0aa8a5884eb270c13a8a4500f20f0451e868310be030c7d087290472076436580d71ec224da13aca4500f20f0402e893705860af452c885d147909ce62a90f91b52140461e426f81520ff4524426b8bb244546eb4061a01a0124030426786c23432130c34d0899095e335825b21d107ce4908a58804f07cc01342139e62084c2d941779a66347c5b88c60800b0f4412a8253000a07b40bb817b0f9e075a002c25502120014335865d0cca0f3c1f685290aba18e4242802904ae098441b83cb06fa30b2130d0952065095e02388c4800b001402382071be5001612b825504a63c7c1338fd9106e3acc0848d9904c207cc1e68161058a00141d78e4b08ea449c82c4005876600143258e25247505860b080150d0a0ebc86784a484cf0954084825304c20f3c5bd425784aa094c12b84b7021237841304257879e046a12ac20b0646067c1e788150c020f441fe91b884a712dc0478e788497050445e4203845e14f4101423f929e14f411742399d4a0f02101c2db045e2a545f58ab8814702240518b548133080c12a87290d9602647d0412f825e1f7c7cc8ea9005908de085844081ef15241744001800203da118c00122f5053e000814e83c300040f0422f80022b3202bc00100ad087600084ca841b0004500420980020d220fec001077507ee000891e83df000426941eb800208220f4c0010939079e00091a083bb000412b41d7800211e20e2c00122d1070e0008452832700040e2418d800212fa0c0c001145905a6000894c8213000413740f580020fca079c001157d031e0008ad4818300044d440ab80022b6a04dc00114d101fe000895280f7000416740798002295a039c0011535017e0008a1c80b70004570404d96e21cdc3c9873d0d621ccc70984f50f82026c1178fc3144a03047a3401d8fc601ca00bc4bb1251004e17981e8800b292c7114001880a0004055805b031a36fc02d800100be01e41ff826704d608a400280a1051a3a8c20084d10c1a005c48a83d523fa3bec5bd8e37065a004a002c22904ce00140f181eb099a1f6c28980138156016c02f807907fe099c135807b22d6007400b808d114225944cd83a7018d0016055805b0002017c1ff82670ae615d403d8013021224541ea81dd000a258c6c5400580f6099c1ff80ab00f2017c02d801303ba45ac002862924d62b92002c07b04ce0ffc02f805b0452001200ed16b040a03140278b550d66191c33e8e49046216240798a20802f021c00b804d009e28d45aa401384521fec58a88a1000b01741d387e322d60072000c05f01560ffc13385730aea0dec00283af00b60004114849b00261f8c8b580f502121fec58a88a100ba00764a380c7125d004e03f8455047d0006002807907fe0ebc02d837b00be081405582670026090420482f300ba45ac1a1872d0d761d6c062808d003a3b8c497800112c900764a380011335004e1ff837b00f2017c10280ab04ce005c02680130d661ae43aa872b113228dc5628ee31445004e043807907fe017c102826722d60312002c07900be081405583ff04ce00146b982f306861cb435d9193010e428406280a9143100161ff840500b605a403c80ab04ce15d4009804d0ff63cdc14383d702121bf4436880709a2213422c843307b20014257915d20e60c444198ad080270ffc133840500b602ac2ba8d35162a21b4009801d0476134470388b682d3005c055816923260eac1ff82670aea2d9c302886d002600745d1823a82d3101445b805a80bf017c0554161802a05a203cc26b04ca0584055840500b6099c13580a91426070c0a48079032604e405986b30301070e23181c31bda1acc72487551dee3b8c114837b122a0f5c20441939c921d5477b8ee304520dec0c6c669122905861ff826b152104e649f8079130d031e2a68ee30e0608c2055c5630156101406e40ab8736099c4da80ab07fe27ca055c161040a01ec05583a71dc61d743978715068619f409c40ab87fe02ac0b0820504ce031c35c872b24d60d0c09cc161074209ac0f781391409058613589da827701744a04139807200040c9413787a204e2041c18d050e397203dc07b07ae31a46118033010601ec2b18d551a9e0f3469c835b00d6148c09d81371da2355c30c85410f2238645038ff308fa35042ba857319ba1d1410a922f0d2104ee0248cdc826f101409b408387aa01ee6aa8083041e01ec6948c97162205842b1843f0276370c28e8dd519e501ee6948083002e158c1358267184600dc0f3901b21ca353c6a481d71e6e01ec2928d430d86355a0ebc5630a3a153c30681d71a86355a0f3cd290106308c01b82670ac6346450482871e6e325c28e81610c3e094a0b0c3d91a9d020e69485630106101406e816118d2079c133857303fa07ec45b41fd8ac6355401d902b1a7107ee202856301ba04dc0fd8165106e)) (q (ReplayFast.packedGroup 6 0x8bc01680c301bd0376059802d0212040411780dd01be09246cc4101816600b4084800901e224fc237846b02ca0adc54e807914be167c0868c3719363224539832d0c6e0b4464a89df02f903c60848009016603c401683a1049e0d0c394876b0e2604040a3846f08d60adc02d8ad714d63ea40b74147805a0424004807f042225547d48469057217ac2f98947023e033c6cc80bd19110406084800901e2040403f8fa902630ff44a3410188d60adc03c8a29100103c6155826508de11ac15b833100f2115c40040df855e2a4c7d48ab681bb1be43958ebd152500b6262802d01ba0234155808702ca01e408683a505a2322206ec02d021200241d0826d0112022c05984c5101e261c0608813123a3af4237846b0e521cb421a89a50ed61aec3ad85bf02620ff44cd87d9050241f2016c02d098902961d883dc805b029404680c3005a266a061c10907fa0022016c407014a02344c383430e521b2c0608683101e022c0448b5917d6223c0ff802d1c5e04a426340a5821200241d88149021200241d780a504da030c08280788187490408f810900120e841278c8b0992289c85e40a5821200241d7808708be49041d0824f1836018e1b687331bf2304c028d0251839012e2af80b924510026031801b04c6002402880011a9214548c9804b206a035c052404b983e352406183a91a4a0f3468180010bb235344bb8c931a96037c66c8c651a6e012c2718d2c8187340c03c8d49183e0ea469280010a1e165449483d504a20f346a382191a9634f423f8d3680c7006c69a8051803600241eb88b68037079c02882630012006c03182d0814b01fc03d877500e501761e68c8e80a3002402882eb00a20f5c120400984c6002415d8a8a80132a2c06e800105ce217c39587a1001215ac33f856d0a8e1c9c37b883b02c6093c6b38aa101ee31246cc8dbb201a08a41f586ef049a37143a88fec8013046407a8d990452002425b8eef05ce046404780dd03522a2c5568a7b028e45e2004c99505ce0174059800101ba19fc2ec8a8b110a220416f82091546030c02780a30e521cb40ea81d9014a002436586db1dba04040ca405d823203d40b180f11b320f7c127825319b2307c69b805d1a91058e07a8d9900a201e4131800115160b9c102816302320d1c55941638002176413180dd0cfe0bcc54583450e4a1c5c03c847b05e60b4415b832104a63b1c5308a7b1eae2ab2028c01b02920964127800104c61f8c0af816702ca12b403c8b7500a2035c0da85150325014601783d7007a0144066cc1900c23342028c98305fa0c242898a6c805f22846ee80610551006e7e6800180360b0c000401b8036058c08481b103cd006e017801b0002419c60f84090be617ac164402f82c6042400d80010302079c15c825904b603340d8802f0d0a00e443e88a9042222b43d785c90fd100be084825b04b20cb41938d050a2e0f2411988391b7e352402883a9005e010c69241b18002058c00d810904b6033403c81cf207634140d841cf8002058c00d810904b6033403c8685007221f43179035036320e44944163869a006a09dc38901e9006e000818102c604ec0d883d7041e044c175907b06d20a342f3801a836304241eb8001030217c42f985eb05720bac0e78079041e055a09dc00100620604450829d057e0b0c03c8309062e04ec0d8429d836a0602149cc5f048e34aa0b1c2a5116e060202ed00d00d6386c1df4001852604240c082cf03ce096c02e8079053a035c15b81b5064a0b541688259115a118449483030af608d430280011b2e10a45678431116a058a000c6330e1e00044ad863309f610da168c10904b222b43f142cf853a0174149818101ae0cb40da429d80ba0a4c0c080d705390aee1848078854b0f5c69a429d853a01e202ec2a503020cc402e8954854b11ec60f42a186ae0df214ec4f3062a262a149c34d0302098c14e811305250a7615e834d08f634d214dc263069a0d4413b8293100a0902149cfbf07ae0baa0c0cab1030200e408c82bf184a337c6aa81df1da217c46a5419b9702077c1bf418183362ac415f82c3021201e40098181065a18dc14d811f0526441a14dcab10026060419686370e8e047c069829b03be320a14dc07902124084149d03503cf366407a41df8212093c280903683372ac415f80130302077c19641818062046468d411d9642066c03f401b86a60d4400d807880fb0fe403e4113869a044c0038179041626ca089c26305620a8c15e8447023a01e415f82930226060403f891d03370aac4ab819b12a1060659089ab030226b418b829b03ce14f468d429b81760c5c2ce80c112e63e3c86a87c482270a4c4af811312590a5e0148f6c85271254131831f05c60ac430b8f311e6d044e0898a04837316cc0dc427f869a1df213ec31700f109e625b808e84ef0ce41ec882c84eb388c5188f8c84df0d040844239800a3b1a0bdc4b302f6071c24c825107b901e64e18079078209bc51e820504723a5c2a48a4907fa09d2137c23900f20f041a682bd057e098c49b8a591416080433f8faf1e1a1e6c0438e491e02090211cc27500f214f452d827706ea09bc1a68351057a0afc52c827d010e08e425b8e6084df01e429e8a5b04ea0f0451e885f0e4a1c5c1378239048e091425b808f000a1244519426f80f228f4341827504de0f0213bc0790a7a) (ReplayFast.packedGroup 6 0x5d2006c0030212093c02783a1005e011c0058269009246341d18b81041e325c3bd87331bf2088c14f8ddf1aae110c101400ba31a04241278cdd00c6083c641877b0e661cf470986c500a233342928087168a00dc196832721ca06241638cdb042e10fc005800d00de01b491281110402052c186405182120144196406398ae0dfc016810904b609641228b45064e341481d8179046a20e443d8ccf00c6320c03385b319c1018e41c836701f616cc0f883c909fa338466d8127084e186421e8677047e07dc54a4051813a025c0d28d7b0c4a0964125887a809f46340018109049e0e84609805117f2013c5b8405198260d9c0018109049e0e84107803d06da013e39983af1bf20142023c3af00c20f5c92082f30006042412783a1008e1df460d808300c5011e03083d72482000c0238109049e0e8404f8243231e02840518cd319aa013c1a5873f02e9013e03083d72482000c02384ff006e0e8485e8873044202a429e804e81474904084824f0742077c80690db0dde10b429e837919ce347c8038287007a42bc054804f809e2a7a050d2411a6234a43d58cdc813f35549208cdf1ac6042412781df201a436c33f86ef0d5234cc695853101ee00dc8588de715d5018602382f30006042412788a118ae104c80683b1052610b46354047848e337c17980871142000c084824f076234ac4f08412806b3dac743402f88de05240018109049e0e8401780a105da027c02382071d7e01e419382fb032234640ab8d1b183200d403080ef173d027e0508003021200bc0be814912ce037404f40a180060424017817d0292006c03c80a1013d00be235816502be059c017801b00060424289825901460bcc05b81c308de0bb40bc818900f20adc0a483b108460d7c14180f904e20b6420e85bb027207f41a287290e4e1cac38987b30f521e8411880a70bbe188457240a7814e2b3c2d08ae4814f16742cf8ad0814705e44d9402f800601e401781490142027c03c81650212366405c82d10fc60b840ab40a1862a037204fc00300f2052473e8987005a027a017c14900063afc00d802f05e60b4401680dd0746261c04fc0f101be0302017c46f00060f4c79880791d7e181400d846b056e059c0b281490212093c1d08f6918b62dd401783d707fa0524084824f07422dd4017924108660e7c73e8c19171a099a04cc31f0061022e1558eeb00fd000e15f8003057a11d2001c04b08d211ac04c891d133e26ac045800304c62592001c0c10cfe204c13680bb0a96029c1588973025a17041aa860b1c0a087c00190b72252038c16685210afa14ec384408b809602640608469135619fc136899f08d6247405d84450742098c4b283fd13361c1483e80a1011608a4122822b1f261bec4bd879f0f7a027c3d985c1225626b2045c04b013209b4234846b123a02ec06089ab04c6259433f83fd1336028404580890e0a41f4407899f088a396420186ff098e1b2c07f812902a5028613680c108223c1477389ad0d6625ec7248f01013d026623584690132098c04dc92f013604c204fc113063e090204dc07f12aa19fc155808d08ba10447758f051e1a255c49d86b302260c7c7248e590452316204cc46b00960d3404f8078811f051c155407b90fe39ca025c26300960d34120820b100a011c41b876d047603ac27082b10511012e131804b041e0a6a025c1131f7e0f5c00d804b20360452025c07902263efc10783d7010e082c1a9834d056209fc01e815101b6490409980490ef643744d98b7506c21ccc100816b03a648d4285814b1bf20c6c112401b80360014451807b0036026c13280050212012c54880a900e615240c48139040221e443a82391532021c1eb80c50d661ae435d87550f4a3b141db83b9096e02640478161248200f45398a9d066605c42fe816901fa0c1c182850b025616f204dc09b0037006c01c81eb08f5026e25b83b1057a098c19180310416023c40a8b8f0482083c04b84750366108c0a183fa8133001404c407b86820424004800500f6026610788a280f70d040848009000a228c1a08109001200140258239010e0f5c05182f3034a06f40b0809900f61a0c06f8b9b01361ca40dd82b70fc61dac0508b55028a0b9435382ca81470f5c1a08109001200f40438005009600c404c807b0d06026c0dd82b700f20c2460c8683068a1ca43898341021200241d0824f2482346403083911ab63ea4728409b855646ac4a3407b8212002411c807f045e06ec15b807b0156031c04d82050d4e45040c64099800a051c04c805b01e602a402780871145026615d805580aa09e4084800907fa05ba02ac10902fa051c8bf872b0f421c9438b872d0eb61a0c0a48009049e0264051805900aa05bc11c812f1f522fac7c98eb720fa091427f847503022a147668adc83030dec39287170e521c4c0a483a1088a44041c38c550e861d345038ecd14ba3044064412fa2fe1c9438b87290e261dac3418109049e22344448ac114fa2af46d48e3f1d9a142c2888271045a04bc55d80c914c604b413981f682df051c0168fa902de266a0bec0091b3239e4025416f828e1a0c0168ed303b207dc083810082c70014451414780f60424004826502c611a402b814705c9058e1328683029245fc39482af08ea01e4385826506620524231810b0b3e435414c85a90595051e11b80788203))) (q (q (ReplayFast.packedGroup 6 0x2cc17980fb05860104250806102d622b48c9895f032e1b544ed8727031901862308e3d00c20732020c2c300b60ecc00d89610082019c7988125030a0c92033c041115a07b4037404180b6006c230804100c3096444f405b8036010c0d181230d3e016c12c810880b7006c074889e805f306c6948d2b19a6317c6918cfb1a420d742bf80e502e5006e03c801b00b600bc018806103960b146048109088e0f6403b863f0236112478581d680c300bc02d801b056e018422383d9131218fa030ce65029200bc00d83a11d0e009608491730049017e62d808b1311016e00d8d4b1926319427b8d14805f006c1898d14804b093c01b401b805e0ecc1bd82f3004a021c19683d907a20ff40b08325088e02cc760860500be18cc05880611cca227c1149243248e08bc00d805b0e3201a202fc2f301aa017a012c02f076601ec19680150c6e18b431980b1070600940e582c50192019c45680930e61019e6a58d471926319469288b10cce33ba012c62d0c660e0c0588015056e0094084806706490096732802480f700bc03c808d01aa464c4fa4063913a35648b0806480830ecc03e83dc806b308466d836b1a4d00be03c802f1cfa003a017c035005e04241968325002a18b431980b1058a095c4b1403580f22574084832d006a0f6c223849300820be201ac3d500f202348c9922b13e900be1618e6500f613ec031800f005e00d48b9407b80f601e40478975001d023e76482610cba075c046d0351251022e71e84d4806f056c60c8037019a3462044cf03016e192a041c9630b66047c25b811a80c70cb408480630649008e27d8074803f1b84011801f055901fe0f981fb084a24c442e80d280f70eac283407784b2162a03acf6b00623c4a039c95f020a000c493406f865a41e40eb406d89c60054435406986862e6c0a74067869a22b417b823304b2160437684290bae11840a180450435018e058863309f6018c8e882f7046a0722031c1e303da2ad4732406188660d340ee82c506fa0c942e980771ce9017e06f822e80b70ef44ec8b5913e101564ed8a031396206c4fa4003857a000a027c3fd0389000e027800300fe24b402a891d0116026c04c893a80ab0aac0cf84b700f22ec4272404f857a0afc496895500fe255c29e800b04d62522001c26f00be284c0018a1b009e0afc5108a1f057a125433f892f0b2a0a5c4b283e30562283a027c9b504fa013c1378a1300060d9402f853d022631d4046896500963642027ca1b04de284c001836500be0bcc18e831f12ca288403c89b5011a12a408685a102b21b747c7400380060af44974003936a0afc50f805f06ca000c0aa8a168007000c1a6816c8077062c0b681ab09290036052885b1aa500060b28000800b463c1b04001800a0004107811f02c61b0c01d4005823e083c000800b041a03ec75981dd069a06b40d080a5125a00140f08327140a19ec0068127025a07e44e581c304b22ba452983f48077047c107800100160e8403c80fb012a07841d883af2482117c27e804f19d20db43998df900aa01a461383cf06da1ccc6fc820d00f20a4460b918f217a0d84100803b03a6089c2ec867f083e44ba01dccdf19ae00ec62b4055812a481c25980cb02120bec1278d1918322e3443f822519a1013e08f883701d6196c02882b908ea304470f8d7908a10126106839b125a27a4502825f13b5000623d82bf0002042405c80f48003047c09e8fd9106e11ec02490cf0bd617cc10788650bb201e415f82b9021200041e4805119d2013c02a86650abe35e4848817f1a3201ec60c405581da0a9c4f1405193ca3872000c5d90002083407d8127125a281433d800c809f06bc09d9122809311ec2ec800100f2010c1eb8efb0206094408f8f73027a039c15f80490a2e06bc6138069079a05ea024d1fd099e1344751810903860e8c0ed9122808f00241068463060100ee39e86b1007604fa004c009021100be83981a6805b02cc08480090602083200dc22f05a635f4547400d83ee276a005c00b00360034001802d0d0a00541ec887c805b0e84001802f00160034043801b02ba00b473e8078805b006c02380c30059011e06e891c805b023c231804f08ea1114016805b00e605a4023402d803604241278055130e2a440838d7d2202320a006c00b00060ec40309241001a00b40248169153a015402d402d8016006c0018061005a00bc03f80dd07fa01d2027c01b0201012600183b124820034030800b005e0e841fe801b005a012403f80dd00e9012623a8445003600b404784630212093c0238073130e2a4c54881071afa4404637837f0542314a023c01b005a01545aa80a901e50036005801b00060184016802f04220e842ec84690d0a00c415c85eb017a066c5fc400b80060424127800b1aaa337c61289e1076234aa005c003008e042412783a100160124006808707ae083c60d8d2919a600f486d90af0a7a0ebc68f8a9f1f5214c2024c6c31da10036005800d042a000c084824f07420ec460d845f1a52317c024900d21b642bc28086ef1bf237fc29b808906f21aa439d87510f160ebc0bb835922021dfc34a84450aee036420a8d23031e0c3c217400d8762334a005c04700060424127804f001634641348cd08017013c8c68003008e00bc084824f0742002c024800d04b2096c19683271a0a05e443d829f2432) (ReplayFast.packedGroup 6 0x24002834d000601e40058031057a0034007847b001a22dc0118c08801f00c416b400b801200141a98351069a000c03c826305620af400680e1036a055c099804105460c5c08e89ac8013000c002834d0012003c13189e9009600ea004c005069a000c0058009033a003e03c8005069a000c55989e902320c5c68d400b8006002408f80d31925002615e8004800f25745718e00800b0014001800b0072001c00480488017003c003c00501ae000c00489e8800b0014003800b002606d2005c005000e00c400580030101003e0018046801b06d400088b712ee0cf46de40058016047c005800300f20034008800f0be211cc02b80cf180a325c1d383a9191a0014645400f865a1a1400a800e8023002c001847b00fe324a007cdbf003e24a2006c00b0006002403c80070bb2034c6028c99192e13bc1968613002a326c5518599190608542808e73052a0174645400b8586001e001802c800b113c1ea8c3a8007001c0058079000200141a8834d001a003c1eb80110d8606ac309829700520a3c1318255037e000c4fa810b022d0046000835306a20d3400b400f80f2001c000800506a20d34006801102c61b0a003c00506a20d34006800f000e006400d801d00f20034002834d001e001c604401d8b0e009c473401b87b206ca00cc00d001e001c002835306a20d3403c801782ae098c15882770265003e002834d001a09ec03c83510896003c00b8019057e02d40d5845f074216cc309819f1eda3ec411e8255048200bc1458d4a803320b47c484491811005e002834d001a09ec03c835108960d4c008801701d6196c1588050802f01e4002834d1c01003e002834d001a09ec03c8353001e005c27d8019057e020a00cc0752115005e1a6827b06a2112c0088fd9008603447004011905a3e240ab82b1050900160068011000a005c2f886c30052392a00bc01700220f5c03c8005001600041d7801b0bb20f441ec80190039006e1d782c508ea392c13a8c11026e1f5a002c01700220f5c9208079001a081c0af8773037600041d780050d8600a404e81090472195c8d28070800b0ebc0a483d7001600041d083d107b2001400ccd87187627d200bc017003201e40088001001a0ebc0b186c309fa006c2ec8469003a10ac6b48056803b22bc883401b80020b147258475182209d489384b30fae071c5bd82d503d1006603c800d002200040b186c3002e3b440a4800b07420ebc002810f0581001681080051139005e1d88011801a0e8400880070036025c04e810907ae0ecc01e83fd07b2005c92082c50282006479885b3052e00a40578088803300f406a8d2500320dba00dc00d029a0046008801a802f176400b401b88be49041d08d2506da00666a48c1f0332336200bcd4919b2074c69240118756003403c803f002202b41b98375078e0ff400b8f950242006491189810bde16dc10e85830e1e096c12e851702fe003a00cc2510ee2006472a86e118ee06dc1b885331c023f640e0825903c9005e1fe8507078e003401f8011015a0dcc1ba81c7212a2dec0298419002e488c4c0806d0bde17a47898187043a1074038825b0109005e283800d212a01e401f80111a760f1c00b843b00ad004623182c507560a7c1d083c70a0e2dbc6328d491a96307c66c8d2f230a351c69b8033231e3d8c10a80110c820d643de81f500d61bbc05f85650ace16fc35487510d3a3fc4503812917cd003603c801b0002002c00683d7003a00ac01285950c8a0082015c2bd003900961a6800102ae0ac4223811305090076006801b07ae490400580010742015400e4021980a320c0158c98803b00f43228c051906325c0e88c8a801b00341a6801b0016000401b82bd003a16544af86450cbe2c24602802519310076006803700360af41a9834d001613f415f83af004206e2006c01b001600041d08037003a0034322401da48237746028c831932325c6288c8b03322dc2006c00d04e2006c000803700160e840af8035056e12f400e825903d500d603c804d12be04344fa402b992e00965e38c8a801b006c03c8001006e011401583a102ae17c43618f311c9605240af816708d60adc012866f106200d400682b504b6013a006cf31075e00341fe80a50cae060c10940358b0a0acc2e68dea80570e8400d8001001600ac1389035006e013401a80ce809b37746028c831932325c6288c8b190a01345e340358056006c08780370016000401a80b1058100d60a4800107423afc1948d69093e137425c8034805701e400d8001006e011402a802b065a22b4084832504b2096c11981cb0c0a07e40a0887a805700046ee800b074200ac2f88e4a805700ac44e8d5900ca018c5b886130e660ca4709901e80ab01e400d800b08de02cc15b8054806f0ec400dc3a100f2006c1a68263057a000c01b820f022634547df8d7312be01cc1cd83d107ae0c646028c991916016414540378036098c158835306a20d3403c803700b604cc030805f0929018668a8d350081016e15e833d0046257201bc07900360d3415e8036808312344af4037823e302200dc01b041e006c08f8041074201e40a48109049e39f401b40259d320092020c01b065a0104075865b02060ecc02d88a909621f5408f80911cd2369a02dc0b1206a068c83c811f01d6196c15b81351c76136c73481ee8083006c08f805b0036)) (q (ReplayFast.packedGroup 1 0x1454106400d812a00a40da88b712ee422a003c005057e002c004800506a60d441a68079057a098c15885b3001a001c45b400d800209dc09981568017) (ReplayFast.packedGroup 0 0x18079000a0d34004800b000e00c404a8029001a00040258b751406))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26512 : (runProg 6 (evenMask 217) (s26512,get4 s26512 0) p26512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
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
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h44 h48 h84 h86 h88 h90 h92 h102 h104 h106 h112 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4118,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z6726 u44 44) u68 68),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z4573 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1274,(R (R Z5698 u48 48) u112 112),Z1274,Z1274⟩,⟨Z2303,(R (R Z7028 u44 44) u116 116),Z2303,Z2303⟩,(R u63 Z3271 63)⟩,⟨⟨Z466,(R (R Z4864 u48 48) u112 112),Z466,Z466⟩,⟨Z1507,(R Z5996 u68 68),Z1507,Z1507⟩,⟨(R u49 Z2598 49),(R (R Z7221 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3540⟩,⟨⟨(R u79 Z658 79),Z5137,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1786,(R (R (R Z6224 u18 18) u82 82) u116 116),Z1786,Z1786⟩,⟨(R u113 Z2940 113),Z7693,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4262 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,(R (R Z5505 u48 48) u112 112),Z937,Z937⟩,⟨Z2122,(R (R (R Z6760 u18 18) u68 68) u82 82),Z2122,Z2122⟩,Z3199⟩,⟨⟨Z300,(R (R Z4678 u48 48) u112 112),Z300,Z300⟩,⟨Z1355,(R (R Z5764 u48 48) u112 112),Z1355,Z1355⟩,⟨Z2348,(R Z7104 u116 116),Z2348,Z2348⟩,Z3327⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4919,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1536,(R (R Z6102 u18 18) u82 82),Z1536,Z1536⟩,⟨(R u49 Z2705 49),(R (R Z7249 u18 18) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3596⟩,⟨⟨Z703,(R Z5175 u106 106),Z703,Z703⟩,⟨Z1818,Z6503,Z1818,Z1818⟩,⟨Z2984,(R Z7756 u116 116),Z2984,Z2984⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4370 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1084,(R Z5541 u90 90),Z1084,Z1084⟩,⟨Z2155,(R (R Z6869 u44 44) u68 68),Z2155,Z2155⟩,(R Z3229 u118 118)⟩,⟨⟨Z364,Z4733,Z364,Z364⟩,⟨(R u92 Z1439 92),(R (R Z5833 u48 48) u112 112),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7164 u44 44) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3417⟩,⟨⟨(R u79 Z555 79),Z5011,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,Z6156,Z1606,Z1606⟩,⟨(R Z2774 u38 38),(R (R (R Z7280 u18 18) u82 82) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3644⟩,⟨⟨Z719,(R (R Z5334 u86 86) u90 90),Z719,Z719⟩,⟨(R Z1896 u38 38),Z6571,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3025 63),(R (R Z7794 u116 116) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3874⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4458,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1181 u83 83),(R (R Z5613 u48 48) u112 112),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2237,(R (R Z6908 u18 18) u82 82),Z2237,Z2237⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1490,(R (R Z5869 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2534 113),(R (R (R Z7187 u18 18) u82 82) u83 83),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3462⟩,⟨⟨(R u92 Z603 92),(R Z5086 u86 86),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6200 u18 18) u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2855,(R (R Z7365 u44 44) u83 83),Z2855,Z2855⟩,Z3699⟩,⟨⟨(R u15 Z741 15),(R Z5372 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1989,(R Z6663 u116 116),Z1989,Z1989⟩,(R (R Z3095 u28 28) u44 44),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4138,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z786 79),(R Z5419 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6739 u68 68),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u127 Z3163 127)⟩,⟨⟨Z250,(R (R Z4633 u48 48) u112 112),Z250,Z250⟩,⟨(R Z1285 u90 90),Z5709,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2326,(R (R Z7042 u18 18) u82 82),Z2326,Z2326⟩,(R u127 Z3294 127)⟩,⟨⟨Z473,(R Z4888 u106 106),Z473,Z473⟩,⟨Z1511,(R (R Z6012 u44 44) u68 68),Z1511,Z1511⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R (R Z7225 u18 18) u82 82) u118 118),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3561⟩,⟨⟨Z671,Z5145,Z671,Z671⟩,⟨Z1791,(R (R Z6230 u18 18) u82 82),Z1791,Z1791⟩,⟨(R u113 Z2952 113),(R Z7702 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4286 u86 86) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5515 u90 90),Z1023,Z1023⟩,⟨(R Z2131 u106 106),(R Z6783 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3203⟩,⟨⟨(R u15 Z309 15),Z4698,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1366 u28 28),Z5774,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2367,Z7131,Z2367,Z2367⟩,Z3357⟩,⟨⟨(R u15 Z513 15),(R (R Z4945 u86 86) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1549 u90 90),Z6111,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2738 113),(R (R (R Z7254 u18 18) u82 82) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3616⟩,⟨⟨Z707,(R (R Z5187 u48 48) u112 112),Z707,Z707⟩,⟨Z1834,(R Z6527 u118 118),Z1834,Z1834⟩,⟨Z2990,(R Z7762 u44 44),Z2990,Z2990⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4402 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R (R Z5562 u48 48) u90 90) u112 112),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2204,(R (R (R Z6876 u44 44) u68 68) u118 118),Z2204,Z2204⟩,(R u63 Z3235 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4747 u48 48) u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1452,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2509 49),(R Z7171 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3433⟩,⟨⟨Z565,(R (R (R Z5038 u48 48) u106 106) u112 112),Z565,Z565⟩,⟨(R Z1630 u24 24),(R (R (R Z6171 u18 18) u82 82) u83 83),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2814 63),(R (R (R (R Z7284 u18 18) u44 44) u82 82) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3661⟩,⟨⟨Z723,(R Z5346 u86 86),Z723,Z723⟩,⟨Z1911,Z6587,Z1911,Z1911⟩,⟨(R u127 Z3050 127),(R (R Z7834 u44 44) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4500 u48 48) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5647 u48 48) u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2276,(R (R (R Z6914 u18 18) u82 82) u116 116),Z2276,Z2276⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z4809 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,(R (R Z5886 u18 18) u82 82),Z1494,Z1494⟩,⟨(R u113 Z2538 113),(R (R Z7193 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3467⟩,⟨⟨(R Z613 u68 68),(R Z5104 u90 90),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1726,(R (R Z6210 u18 18) u82 82),Z1726,Z1726⟩,⟨(R Z2880 u40 40),Z7412,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3718⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2003,(R (R Z6679 u44 44) u116 116),Z2003,Z2003⟩,(R u92 Z3101 92),(R (R Z4034 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4174 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z810 u112 112),Z5456,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2084,(R (R Z6745 u68 68) u116 116),Z2084,Z2084⟩,Z3175⟩,⟨⟨(R Z270 u38 38),(R Z4652 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1295,(R (R Z5728 u48 48) u112 112),Z1295,Z1295⟩,⟨Z2339,(R (R Z7047 u18 18) u82 82),Z2339,Z2339⟩,Z3317⟩,⟨⟨Z481,(R (R Z4899 u48 48) u112 112),Z481,Z481⟩,⟨Z1515,(R (R Z6034 u18 18) u82 82),Z1515,Z1515⟩,⟨Z2658,(R (R Z7240 u18 18) u82 82),Z2658,Z2658⟩,Z3574⟩,⟨⟨Z690,(R Z5150 u106 106),Z690,Z690⟩,⟨Z1808,(R Z6339 u116 116),Z1808,Z1808⟩,⟨(R u113 Z2958 113),(R (R Z7725 u44 44) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3810⟩⟩,⟨⟨⟨Z35,(R (R (R Z4300 u48 48) u86 86) u112 112),Z35,Z35⟩,⟨Z1049,(R Z5522 u90 90),Z1049,Z1049⟩,⟨Z2141,(R Z6830 u68 68),Z2141,Z2141⟩,Z3215⟩,⟨⟨(R u79 Z335 79),(R (R Z4714 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5784 u48 48) u112 112),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u102 Z2382 102),Z7136,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3380⟩,⟨⟨(R u15 Z525 15),(R Z4968 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6132,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),(R (R (R Z7262 u18 18) u82 82) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3620⟩,⟨⟨Z711,(R Z5317 u86 86),Z711,Z711⟩,⟨(R u104 Z1855 104),Z6548,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z3013 u90 90),(R Z7767 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4418 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1141,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1141,Z1141⟩,⟨Z2218,(R (R Z6884 u18 18) u82 82),Z2218,Z2218⟩,(R u63 Z3241 63)⟩,⟨⟨(R u88 Z393 88),(R (R Z4764 u48 48) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1470,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2526 113),(R (R (R Z7177 u18 18) u82 82) u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3439⟩,⟨⟨(R Z587 u44 44),(R (R Z5047 u48 48) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R (R Z6182 u18 18) u82 82),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u127 Z2837 127),(R (R (R Z7288 u18 18) u82 82) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3668⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6611 u44 44),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z3061 127),(R Z7841 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4522,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1235,Z5658,Z1235,Z1235⟩,⟨(R (R Z2289 u106 106) u112 112),Z6960,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4822 u48 48) u90 90) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R Z5959 u68 68),Z1499,Z1499⟩,⟨(R u49 Z2543 49),(R (R Z7198 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3506⟩,⟨⟨(R u15 Z634 15),(R Z5114 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z6214 u18 18) u44 44) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7442 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3735⟩,⟨⟨(R u79 Z750 79),(R (R Z5390 u86 86) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2009 104),(R Z6688 u44 44),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u92 Z3113 92),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4182,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5484 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2105,(R (R (R Z6753 u18 18) u68 68) u82 82),Z2105,Z2105⟩,Z3194⟩,⟨⟨Z284,(R (R (R Z4660 u48 48) u106 106) u112 112),Z284,Z284⟩,⟨(R Z1311 u28 28),(R (R Z5743 u48 48) u112 112),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2343,(R (R (R Z7051 u18 18) u82 82) u118 118),Z2343,Z2343⟩,Z3321⟩,⟨⟨Z496,Z4911,Z496,Z496⟩,⟨Z1519,Z6080,Z1519,Z1519⟩,⟨(R Z2670 u20 20),(R (R (R Z7245 u18 18) u82 82) u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3591⟩,⟨⟨Z695,Z5156,Z695,Z695⟩,⟨Z1813,(R Z6431 u44 44),Z1813,Z1813⟩,⟨Z2975,Z7737,Z2975,Z2975⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4310 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1071 u86 86),(R Z5532 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2145,(R (R Z6843 u44 44) u68 68),Z2145,Z2145⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 Z346 79),Z4722,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5822 u106 106),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R (R Z2397 u106 106) u112 112),Z7159,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3395⟩,⟨⟨(R u79 Z544 79),(R Z4976 u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6148,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2762,(R (R (R Z7269 u18 18) u82 82) u116 116),Z2762,Z2762⟩,Z3637⟩,⟨⟨Z715,(R (R Z5329 u86 86) u90 90),Z715,Z715⟩,⟨Z1886,(R Z6558 u116 116),Z1886,Z1886⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7788 u44 44) u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3864⟩⟩,⟨⟨⟨Z152,(R Z4444 u106 106),Z152,Z152⟩,⟨(R u88 Z1158 88),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2229,(R (R Z6902 u18 18) u82 82),Z2229,Z2229⟩,(R u127 Z3248 127)⟩,⟨⟨Z406,(R Z4788 u86 86),Z406,Z406⟩,⟨Z1480,(R (R Z5859 u48 48) u112 112),Z1480,Z1480⟩,⟨(R u113 Z2530 113),(R (R (R (R Z7183 u18 18) u44 44) u82 82) u83 83),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3455⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z5074 u86 86) u90 90),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6194 u18 18) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2847 127),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3684⟩,⟨⟨(R u15 Z735 15),(R (R Z5366 u86 86) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6623 u118 118),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3071,(R Z7850 u116 116),Z3071,Z3071⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4539 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1241,Z5662,Z1241,Z1241⟩,⟨(R Z2293 u112 112),(R Z6998 u116 116),(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R u63 Z3265 63)⟩,⟨⟨Z455,(R Z4852 u106 106),Z455,Z455⟩,⟨Z1503,(R (R Z5967 u68 68) u83 83),Z1503,Z1503⟩,⟨(R u49 Z2549 49),(R (R Z7216 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3531⟩,⟨⟨(R u79 Z647 79),(R Z5131 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1762 u106 106),(R (R Z6219 u18 18) u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2920 49),(R Z7586 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3746⟩,⟨⟨(R u79 Z757 79),(R (R Z5402 u86 86) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2016,(R (R (R Z6714 u18 18) u68 68) u82 82),Z2016,Z2016⟩,(R u63 Z3127 63),(R Z4066 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4126 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2063 104),(R (R Z6728 u68 68) u116 116),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z239 65),(R (R Z4574 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1280,(R (R Z5702 u48 48) u112 112),Z1280,Z1280⟩,⟨Z2304,(R (R (R Z7037 u18 18) u82 82) u83 83),Z2304,Z2304⟩,(R u63 Z3273 63)⟩,⟨⟨Z469,Z4866,Z469,Z469⟩,⟨Z1508,(R Z5999 u68 68),Z1508,Z1508⟩,⟨(R u49 Z2610 49),(R (R (R Z7222 u18 18) u44 44) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3542⟩,⟨⟨(R u79 Z659 79),Z5138,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1787,(R (R (R Z6226 u18 18) u82 82) u118 118),Z1787,Z1787⟩,⟨(R u113 Z2943 113),(R Z7694 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4266 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),Z5508,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2125,(R (R (R (R Z6761 u18 18) u68 68) u82 82) u116 116),Z2125,Z2125⟩,Z3200⟩,⟨⟨(R u15 Z302 15),(R (R Z4680 u48 48) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1356,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1356,Z1356⟩,⟨Z2354,(R Z7123 u44 44),Z2354,Z2354⟩,Z3328⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4938 u86 86) u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1542,(R (R Z6103 u18 18) u82 82),Z1542,Z1542⟩,⟨(R u49 Z2706 49),(R (R Z7251 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3613⟩,⟨⟨Z704,(R Z5176 u106 106),Z704,Z704⟩,⟨Z1821,Z6504,Z1821,Z1821⟩,⟨Z2985,Z7758,Z2985,Z2985⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4374 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1085,(R (R Z5544 u90 90) u106 106),Z1085,Z1085⟩,⟨Z2156,(R Z6870 u68 68),Z2156,Z2156⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4735 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5834 u48 48) u112 112),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7166 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3418⟩,⟨⟨(R u79 Z556 79),(R Z5014 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z6163 u118 118),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R Z2776 u38 38),(R (R (R Z7281 u18 18) u82 82) u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3645⟩,⟨⟨Z720,(R (R (R (R Z5336 u48 48) u86 86) u90 90) u112 112),Z720,Z720⟩,⟨(R u102 Z1899 102),Z6579,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z3037 63),Z7807,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3875⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4466,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5628 u48 48) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2238,(R (R Z6911 u18 18) u82 82),Z2238,Z2238⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z423 1),(R Z4797 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1491,(R (R Z5870 u48 48) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2535 113),(R (R Z7189 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3463⟩,⟨⟨Z604,Z5092,Z604,Z604⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6202 u18 18) u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2859,(R (R Z7368 u83 83) u118 118),Z2859,Z2859⟩,Z3701⟩,⟨⟨(R u79 Z742 79),(R (R Z5375 u86 86) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1990,(R Z6667 u118 118),Z1990,Z1990⟩,(R (R Z3096 u28 28) u44 44),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4146,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z787 79),(R (R (R Z5427 u48 48) u90 90) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2075 104),(R Z6742 u68 68),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u127 Z3164 127)⟩,⟨⟨Z259,(R (R Z4634 u48 48) u112 112),Z259,Z259⟩,⟨(R Z1286 u90 90),(R (R Z5713 u48 48) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2327,(R (R Z7043 u18 18) u82 82),Z2327,Z2327⟩,(R u127 Z3295 127)⟩,⟨⟨Z475,(R (R Z4890 u48 48) u112 112),Z475,Z475⟩,⟨Z1512,(R Z6015 u68 68),Z1512,Z1512⟩,⟨Z2652,(R (R Z7226 u18 18) u82 82),Z2652,Z2652⟩,Z3566⟩,⟨⟨Z676,Z5146,Z676,Z676⟩,⟨Z1797,(R (R Z6231 u18 18) u82 82),Z1797,Z1797⟩,⟨(R u113 Z2953 113),Z7722,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4290 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,(R (R (R Z5517 u48 48) u90 90) u112 112),Z1025,Z1025⟩,⟨(R Z2133 u106 106),(R Z6784 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3209⟩,⟨⟨(R u15 Z320 15),Z4706,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u92 Z1370 92),(R (R Z5775 u48 48) u112 112),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z7132 u44 44),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3359⟩,⟨⟨(R u15 Z517 15),(R Z4947 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1550 u86 86),Z6119,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2739 113),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3617⟩,⟨⟨Z708,(R (R Z5188 u48 48) u112 112),Z708,Z708⟩,⟨(R u104 Z1845 104),Z6535,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2992,(R Z7763 u116 116),Z2992,Z2992⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4406 u48 48) u90 90) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5563 u90 90),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2212 u44 44),(R (R Z6878 u68 68) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u88 Z382 88),(R Z4754 u90 90),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1464,(R Z5846 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2511 49),(R Z7172 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3434⟩,⟨⟨Z567,(R Z5039 u106 106),Z567,Z567⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R (R Z6172 u18 18) u82 82) u83 83),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u63 Z2815 63),(R (R (R (R Z7285 u18 18) u44 44) u82 82) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3663⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1923,(R Z6591 u116 116),Z1923,Z1923⟩,⟨(R u127 Z3051 127),(R Z7836 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4502,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5648 u48 48) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2277,(R (R (R Z6915 u18 18) u82 82) u118 118),Z2277,Z2277⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z440 65),(R Z4814 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,(R (R Z5887 u18 18) u82 82),Z1495,Z1495⟩,⟨(R u113 Z2540 113),(R (R Z7194 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩,⟨⟨Z618,(R Z5105 u90 90),Z618,Z618⟩,⟨(R Z1734 u38 38),(R (R Z6211 u18 18) u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7434,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3719⟩,⟨⟨(R u79 Z747 79),(R Z5379 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2004 104),(R (R Z6680 u44 44) u116 116),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u92 Z3107 92),(R (R Z4035 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4175 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R (R Z5460 u48 48) u112 112),Z811,Z811⟩,⟨Z2087,(R (R (R (R Z6748 u18 18) u68 68) u82 82) u83 83),Z2087,Z2087⟩,Z3177⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4657 u48 48) u106 106) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1298,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1298,Z1298⟩,⟨Z2340,(R (R (R Z7048 u18 18) u44 44) u82 82),Z2340,Z2340⟩,Z3318⟩,⟨⟨Z483,(R (R Z4900 u48 48) u112 112),Z483,Z483⟩,⟨Z1516,(R (R Z6035 u18 18) u82 82),Z1516,Z1516⟩,⟨Z2661,(R (R Z7242 u18 18) u82 82),Z2661,Z2661⟩,Z3575⟩,⟨⟨Z691,Z5152,Z691,Z691⟩,⟨Z1809,Z6411,Z1809,Z1809⟩,⟨Z2961,(R Z7726 u44 44),Z2961,Z2961⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4302 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1063,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1063,Z1063⟩,⟨Z2142,(R (R Z6834 u44 44) u68 68),Z2142,Z2142⟩,Z3216⟩,⟨⟨(R u79 Z340 79),(R (R Z4716 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1426 92),(R (R Z5785 u48 48) u112 112),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u102 Z2383 102),(R Z7140 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3392⟩,⟨⟨(R u15 Z531 15),(R Z4969 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6135,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2750 u118 118),(R (R (R Z7263 u18 18) u82 82) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3632⟩,⟨⟨Z712,(R Z5319 u86 86),Z712,Z712⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6551 u44 44),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7782 u44 44),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4420 u90 90),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1142,(R Z5574 u90 90),Z1142,Z1142⟩,⟨Z2219,(R Z6885 u83 83),Z2219,Z2219⟩,(R u63 Z3242 63)⟩,⟨⟨(R u104 Z394 104),Z4765,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1471,(R (R Z5853 u48 48) u112 112),Z1471,Z1471⟩,⟨(R u113 Z2527 113),(R (R (R Z7178 u18 18) u82 82) u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3445⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z5051 u48 48) u112 112),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R (R Z6184 u18 18) u82 82),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R u127 Z2840 127),(R (R Z7289 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3670⟩,⟨⟨(R u15 Z731 15),(R Z5361 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1955 102),(R Z6612 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z3062 127),(R (R Z7843 u44 44) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4534,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R (R Z5659 u48 48) u112 112),Z1236,Z1236⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6987 u44 44),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z449 65),Z4832,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,(R (R (R Z5962 u18 18) u68 68) u82 82),Z1500,Z1500⟩,⟨(R u49 Z2544 49),(R (R (R Z7199 u18 18) u82 82) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3517⟩,⟨⟨Z643,(R (R Z5123 u48 48) u112 112),Z643,Z643⟩,⟨(R u102 Z1750 102),(R (R (R Z6215 u18 18) u44 44) u82 82),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7444,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3739⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2010 104),(R Z6691 u116 116),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u92 Z3116 92),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4186,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2107,(R (R (R Z6754 u18 18) u68 68) u82 82),Z2107,Z2107⟩,Z3195⟩,⟨⟨(R u102 Z288 102),(R Z4668 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1312 u18 18) u28 28),(R (R Z5747 u48 48) u112 112),(R (R Z1312 u18 18) u28 28),(R (R Z1312 u18 18) u28 28)⟩,⟨Z2344,(R (R Z7052 u18 18) u82 82),Z2344,Z2344⟩,Z3324⟩,⟨⟨(R Z506 u90 90),Z4913,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1520,(R Z6084 u44 44),Z1520,Z1520⟩,⟨(R Z2671 u20 20),(R (R (R Z7246 u18 18) u82 82) u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3593⟩,⟨⟨Z696,(R (R Z5168 u48 48) u112 112),Z696,Z696⟩,⟨Z1814,(R Z6432 u44 44),Z1814,Z1814⟩,⟨Z2977,(R Z7739 u118 118),Z2977,Z2977⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4312 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),(R (R Z5535 u90 90) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2146,(R Z6844 u68 68),Z2146,Z2146⟩,(R Z3225 u118 118)⟩,⟨⟨Z349,Z4726,Z349,Z349⟩,⟨(R u92 Z1430 92),(R (R Z5824 u48 48) u112 112),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2401,(R Z7160 u116 116),Z2401,Z2401⟩,Z3397⟩,⟨⟨(R u79 Z545 79),(R (R Z4998 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6151 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2766,(R (R Z7271 u18 18) u82 82),Z2766,Z2766⟩,Z3639⟩,⟨⟨Z716,(R (R Z5330 u86 86) u90 90),Z716,Z716⟩,⟨(R Z1892 u38 38),(R Z6559 u116 116),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z3018,(R (R Z7789 u44 44) u118 118),Z3018,Z3018⟩,Z3866⟩⟩,⟨⟨⟨Z154,Z4450,Z154,Z154⟩,⟨(R u88 Z1159 88),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2230,(R (R Z6904 u18 18) u82 82),Z2230,Z2230⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z408 1),(R Z4789 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1481,(R (R Z5863 u48 48) u112 112),Z1481,Z1481⟩,⟨(R u113 Z2531 113),(R (R (R Z7184 u18 18) u82 82) u83 83),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨(R u92 Z594 92),(R Z5078 u86 86),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6195 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2849 127),(R Z7343 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3686⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1968 102),(R Z6655 u44 44),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3092 u44 44),(R (R Z7852 u116 116) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R (R Z3959 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4540 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1259,(R (R Z5668 u48 48) u112 112),Z1259,Z1259⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z7004 u44 44),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,(R u63 Z3266 63)⟩,⟨⟨Z459,(R (R Z4855 u48 48) u112 112),Z459,Z459⟩,⟨Z1504,(R Z5971 u68 68),Z1504,Z1504⟩,⟨(R u113 Z2575 113),(R (R Z7217 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3536⟩,⟨⟨(R u79 Z648 79),(R (R Z5134 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,(R (R Z6220 u18 18) u82 82),Z1765,Z1765⟩,⟨(R u49 Z2921 49),Z7688,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3756⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,(R Z6721 u68 68),Z2029,Z2029⟩,(R u63 Z3128 63),(R (R Z4108 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4128 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),(R (R (R Z5414 u48 48) u86 86) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R (R (R Z6731 u18 18) u68 68) u82 82),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,(R u127 Z3154 127)⟩,⟨⟨Z244,(R (R Z4575 u48 48) u112 112),Z244,Z244⟩,⟨(R Z1282 u90 90),(R (R Z5703 u48 48) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2313,(R (R Z7038 u18 18) u82 82),Z2313,Z2313⟩,(R u127 Z3291 127)⟩,⟨⟨Z471,(R (R Z4879 u48 48) u112 112),Z471,Z471⟩,⟨Z1509,(R Z6007 u68 68),Z1509,Z1509⟩,⟨(R u113 Z2632 113),(R (R Z7223 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3543⟩,⟨⟨(R u79 Z660 79),(R Z5141 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1788,(R (R (R Z6227 u18 18) u82 82) u118 118),Z1788,Z1788⟩,⟨(R u113 Z2946 113),Z7696,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4268 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z5509 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2128,(R (R (R (R Z6762 u18 18) u68 68) u82 82) u118 118),Z2128,Z2128⟩,Z3201⟩,⟨⟨(R u15 Z305 15),(R (R Z4694 u48 48) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1361,(R Z5772 u106 106),Z1361,Z1361⟩,⟨Z2355,Z7127,Z2355,Z2355⟩,Z3351⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4941 u86 86),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z6104 u18 18) u82 82),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2707 49),(R (R (R Z7252 u18 18) u44 44) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3614⟩,⟨⟨Z705,(R (R Z5179 u48 48) u112 112),Z705,Z705⟩,⟨Z1822,Z6519,Z1822,Z1822⟩,⟨Z2986,(R Z7759 u44 44),Z2986,Z2986⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4378 u90 90),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1086,(R (R (R Z5547 u48 48) u90 90) u112 112),Z1086,Z1086⟩,⟨Z2189,(R Z6873 u68 68),Z2189,Z2189⟩,(R u63 Z3233 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4737 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u92 (R Z1443 u90 90) 92),Z5837,(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7167 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3420⟩,⟨⟨(R u79 Z557 79),(R (R Z5017 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R (R Z6169 u18 18) u82 82) u83 83),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R Z2778 u38 38),(R (R Z7282 u18 18) u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3649⟩,⟨⟨Z721,(R (R Z5337 u86 86) u90 90),Z721,Z721⟩,⟨(R u102 Z1905 102),(R Z6583 u44 44),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z3045 127),(R (R Z7810 u44 44) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3876⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4470,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2240,(R (R (R Z6912 u18 18) u44 44) u82 82),Z2240,Z2240⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z426 1),(R Z4798 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1492,(R (R Z5871 u48 48) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2536 113),(R (R Z7191 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3464⟩,⟨⟨(R u92 Z607 92),(R (R Z5098 u48 48) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6203 u18 18) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2860,(R (R (R Z7389 u44 44) u83 83) u116 116),Z2860,Z2860⟩,Z3703⟩,⟨⟨(R u79 Z743 79),(R Z5376 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2001 u40 40),(R Z6675 u44 44),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R (R Z3097 u28 28) u44 44),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4149,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z789 79),(R Z5428 u90 90),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R Z6743 u44 44) u68 68),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,(R u127 Z3165 127)⟩,⟨⟨Z261,(R (R Z4635 u48 48) u112 112),Z261,Z261⟩,⟨Z1287,Z5716,Z1287,Z1287⟩,⟨Z2328,(R (R Z7044 u18 18) u82 82),Z2328,Z2328⟩,(R u127 Z3297 127)⟩,⟨⟨Z478,(R (R Z4894 u48 48) u112 112),Z478,Z478⟩,⟨Z1513,(R (R Z6019 u68 68) u116 116),Z1513,Z1513⟩,⟨Z2653,(R (R Z7238 u18 18) u82 82),Z2653,Z2653⟩,Z3569⟩,⟨⟨Z688,Z5147,Z688,Z688⟩,⟨Z1799,(R (R Z6232 u18 18) u82 82),Z1799,Z1799⟩,⟨(R u113 Z2955 113),(R Z7723 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4294 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R Z5518 u90 90),Z1032,Z1032⟩,⟨(R Z2134 u106 106),(R (R Z6790 u68 68) u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3210⟩,⟨⟨(R u79 Z328 79),(R (R Z4710 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u92 Z1371 92),(R (R Z5779 u48 48) u112 112),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R (R Z2370 u38 38) u48 48),Z7133,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3372⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4948 u48 48) u86 86) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6127,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2743 113),(R (R Z7256 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3618⟩,⟨⟨Z709,(R (R Z5189 u48 48) u112 112),Z709,Z709⟩,⟨Z1846,Z6539,Z1846,Z1846⟩,⟨Z3002,Z7765,Z3002,Z3002⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4408 u48 48) u90 90) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1100 u24 24),(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2214 u44 44),(R Z6880 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u104 Z383 104),Z4757,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1466,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1466,Z1466⟩,⟨(R u49 Z2524 49),(R (R (R Z7173 u18 18) u82 82) u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3436⟩,⟨⟨Z576,(R Z5040 u106 106),Z576,Z576⟩,⟨(R u92 (R u88 Z1643 88) 92),(R (R Z6174 u18 18) u82 82),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u63 Z2826 63),(R (R (R Z7286 u18 18) u44 44) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3665⟩,⟨⟨(R u15 Z727 15),(R Z5352 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6595 u118 118),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z3056 127),(R Z7837 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4506,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5653,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2278,(R (R Z6916 u18 18) u82 82),Z2278,Z2278⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z441 65),(R Z4815 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,(R Z5934 u44 44),Z1496,Z1496⟩,⟨Z2541,(R (R Z7196 u18 18) u82 82),Z2541,Z2541⟩,Z3500⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1735 u38 38),(R (R Z6212 u18 18) u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7435,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3721⟩,⟨⟨(R u79 Z748 79),(R Z5380 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2006 104),(R (R Z6683 u44 44) u118 118),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3109,(R (R Z4036 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4176 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5465,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2099,(R (R (R Z6749 u18 18) u68 68) u82 82),Z2099,Z2099⟩,Z3182⟩,⟨⟨Z275,(R (R (R Z4658 u48 48) u106 106) u112 112),Z275,Z275⟩,⟨Z1307,(R Z5737 u106 106),Z1307,Z1307⟩,⟨Z2341,(R (R Z7049 u18 18) u82 82),Z2341,Z2341⟩,Z3319⟩,⟨⟨Z484,(R Z4905 u86 86),Z484,Z484⟩,⟨Z1517,(R (R Z6036 u18 18) u82 82),Z1517,Z1517⟩,⟨Z2664,(R (R (R Z7243 u18 18) u44 44) u82 82),Z2664,Z2664⟩,Z3579⟩,⟨⟨Z692,(R (R Z5153 u48 48) u112 112),Z692,Z692⟩,⟨Z1811,Z6415,Z1811,Z1811⟩,⟨Z2965,(R Z7732 u118 118),Z2965,Z2965⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4306 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,(R Z5529 u90 90),Z1064,Z1064⟩,⟨Z2143,(R Z6835 u68 68),Z2143,Z2143⟩,Z3219⟩,⟨⟨(R u79 Z341 79),(R (R Z4718 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 Z1427 92),Z5788,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2384,(R Z7142 u116 116),Z2384,Z2384⟩,Z3393⟩,⟨⟨(R u79 Z539 79),(R (R Z4972 u90 90) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6139,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2755,(R (R Z7264 u18 18) u82 82),Z2755,Z2755⟩,Z3633⟩,⟨⟨Z713,(R (R (R Z5323 u48 48) u86 86) u112 112),Z713,Z713⟩,⟨Z1871,(R Z6552 u44 44),Z1871,Z1871⟩,⟨(R (R Z3015 u90 90) u106 106),Z7783,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3861⟩⟩,⟨⟨⟨Z146,Z4422,Z146,Z146⟩,⟨(R Z1153 u24 24),(R (R (R Z5577 u48 48) u90 90) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2223,(R Z6896 u44 44),Z2223,Z2223⟩,(R u63 Z3244 63)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4785 u86 86) u90 90),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1478,(R (R Z5857 u48 48) u112 112),Z1478,Z1478⟩,⟨(R u113 Z2528 113),(R (R (R Z7179 u18 18) u82 82) u83 83),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3452⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z5052 u48 48) u112 112),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u88 Z1652 88),(R (R Z6190 u18 18) u82 82),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u127 Z2841 127),(R (R (R (R Z7290 u18 18) u82 82) u116 116) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3680⟩,⟨⟨(R u15 Z732 15),(R Z5362 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6615,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z3063 127),(R Z7845 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4537 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1238,Z5660,Z1238,Z1238⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6990 u118 118),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z4834 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1501,(R (R (R Z5963 u18 18) u68 68) u82 82),Z1501,Z1501⟩,⟨(R u49 Z2546 49),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3524⟩,⟨⟨(R u79 Z645 79),Z5127,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u102 Z1751 102),(R (R (R Z6216 u18 18) u44 44) u82 82),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7450 u116 116),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3742⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2013 104),(R Z6695 u118 118),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R Z3118 u116 116),(R Z4058 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4258 u86 86) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5503 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2108,(R (R (R Z6755 u18 18) u68 68) u82 82),Z2108,Z2108⟩,Z3196⟩,⟨⟨(R u102 Z291 102),(R Z4672 u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1314 u18 18) u28 28),(R (R Z5748 u48 48) u112 112),(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨Z2345,(R Z7057 u83 83),Z2345,Z2345⟩,Z3325⟩,⟨⟨(R Z507 u106 106),(R (R Z4917 u48 48) u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1529,Z6087,Z1529,Z1529⟩,⟨Z2700,(R (R Z7247 u18 18) u82 82),Z2700,Z2700⟩,Z3594⟩,⟨⟨Z697,(R Z5173 u106 106),Z697,Z697⟩,⟨Z1815,Z6495,Z1815,Z1815⟩,⟨Z2978,(R Z7754 u44 44),Z2978,Z2978⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4354 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z5538 u48 48) u90 90) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2153,(R (R Z6846 u68 68) u118 118),Z2153,Z2153⟩,(R Z3227 u118 118)⟩,⟨⟨Z353,Z4730,Z353,Z353⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5828 u48 48) u112 112),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7162,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3399⟩,⟨⟨(R u79 Z550 79),(R Z5005 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6152 u44 44),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2768,(R (R (R Z7278 u18 18) u44 44) u82 82),Z2768,Z2768⟩,Z3641⟩,⟨⟨Z717,(R (R Z5332 u86 86) u90 90),Z717,Z717⟩,⟨(R Z1893 u38 38),(R Z6563 u118 118),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3019 63),(R Z7791 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3868⟩⟩,⟨⟨⟨Z159,(R (R Z4454 u48 48) u112 112),Z159,Z159⟩,⟨(R u88 Z1165 88),(R (R Z5594 u48 48) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2235,(R (R Z6906 u18 18) u82 82),Z2235,Z2235⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z411 1),(R Z4791 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1482,(R (R Z5864 u48 48) u112 112),Z1482,Z1482⟩,⟨(R u113 Z2532 113),(R (R (R (R Z7185 u18 18) u82 82) u83 83) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3458⟩,⟨⟨Z595,(R (R Z5081 u86 86) u106 106),Z595,Z595⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6196 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2850 127),(R Z7344 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3688⟩,⟨⟨(R u15 Z738 15),(R Z5370 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6656 u44 44),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R Z3093 u28 28),(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4542,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1260,(R (R Z5683 u48 48) u112 112),Z1260,Z1260⟩,⟨Z2295,(R Z7006 u116 116),Z2295,Z2295⟩,(R u63 Z3268 63)⟩,⟨⟨Z462,Z4858,Z462,Z462⟩,⟨Z1505,(R Z5986 u68 68),Z1505,Z1505⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R Z7218 u18 18) u82 82),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3538⟩,⟨⟨(R u79 Z656 79),Z5135,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1770,(R (R (R Z6222 u18 18) u82 82) u116 116),Z1770,Z1770⟩,⟨(R u49 Z2930 49),Z7691,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3763⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6722 u68 68),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,(R u63 Z3140 63),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4134 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z785 79),(R Z5417 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6738 u68 68),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,(R u127 Z3162 127)⟩,⟨⟨Z247,(R (R Z4576 u48 48) u112 112),Z247,Z247⟩,⟨(R Z1283 u90 90),(R (R Z5704 u48 48) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2318,(R (R Z7040 u18 18) u82 82),Z2318,Z2318⟩,(R u127 Z3292 127)⟩,⟨⟨Z472,(R (R (R Z4885 u48 48) u106 106) u112 112),Z472,Z472⟩,⟨Z1510,(R (R Z6011 u44 44) u68 68),Z1510,Z1510⟩,⟨(R u113 Z2634 113),(R (R (R Z7224 u18 18) u82 82) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3553⟩,⟨⟨Z669,(R (R Z5144 u48 48) u112 112),Z669,Z669⟩,⟨Z1789,(R (R (R Z6228 u18 18) u82 82) u118 118),Z1789,Z1789⟩,⟨(R u113 Z2947 113),Z7701,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4270 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R (R Z5514 u90 90) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2130 u106 106),(R (R (R Z6763 u18 18) u68 68) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3202⟩,⟨⟨(R u15 Z308 15),(R (R Z4696 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1364 u28 28),(R Z5773 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2358,Z7128,Z2358,Z2358⟩,Z3352⟩,⟨⟨Z512,(R Z4942 u86 86),Z512,Z512⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6107 u83 83),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2719 49),(R (R Z7253 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3615⟩,⟨⟨Z706,(R (R Z5183 u48 48) u112 112),Z706,Z706⟩,⟨Z1828,(R Z6522 u116 116),Z1828,Z1828⟩,⟨Z2989,(R (R Z7760 u44 44) u116 116),Z2989,Z2989⟩,Z3832⟩⟩,⟨⟨⟨Z88,(R (R Z4396 u90 90) u106 106),Z88,Z88⟩,⟨Z1096,(R Z5550 u90 90),Z1096,Z1096⟩,⟨Z2203,(R (R Z6874 u44 44) u68 68),Z2203,Z2203⟩,(R u63 Z3234 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4744 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1447,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7169,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3432⟩,⟨⟨Z562,(R (R Z5032 u48 48) u112 112),Z562,Z562⟩,⟨(R Z1629 u28 28),(R (R (R Z6170 u18 18) u82 82) u83 83),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u63 Z2808 63),(R (R (R Z7283 u18 18) u44 44) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3651⟩,⟨⟨Z722,(R (R Z5339 u86 86) u90 90),Z722,Z722⟩,⟨(R u102 Z1906 102),(R Z6584 u44 44),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z3049 127),(R Z7833 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4498 u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5639 u48 48) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2241,(R (R Z6913 u18 18) u82 82),Z2241,Z2241⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z434 65),Z4803,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1493,Z5872,Z1493,Z1493⟩,⟨(R u113 Z2537 113),(R (R Z7192 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3465⟩,⟨⟨(R u92 Z610 92),(R Z5103 u90 90),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1712,(R (R Z6204 u18 18) u82 82),Z1712,Z1712⟩,⟨Z2870,(R (R (R Z7390 u44 44) u83 83) u118 118),Z2870,Z2870⟩,Z3704⟩,⟨⟨(R u79 Z744 79),(R Z5377 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2002 u40 40),(R Z6676 u44 44),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3100,(R (R Z4033 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4173 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z790 79),(R (R Z5439 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2083,(R Z6744 u68 68),Z2083,Z2083⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z269 u38 38),(R (R Z4636 u48 48) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1294,(R Z5725 u106 106),Z1294,Z1294⟩,⟨Z2338,(R (R Z7045 u18 18) u82 82),Z2338,Z2338⟩,(R Z3316 u112 112)⟩,⟨⟨Z479,(R (R Z4898 u48 48) u112 112),Z479,Z479⟩,⟨Z1514,(R (R Z6023 u68 68) u118 118),Z1514,Z1514⟩,⟨Z2655,(R (R Z7239 u18 18) u82 82),Z2655,Z2655⟩,Z3572⟩,⟨⟨Z689,Z5149,Z689,Z689⟩,⟨Z1800,(R (R Z6276 u44 44) u83 83),Z1800,Z1800⟩,⟨(R u113 Z2956 113),(R (R Z7724 u44 44) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1048,(R Z5521 u90 90),Z1048,Z1048⟩,⟨Z2135,(R Z6829 u68 68),Z2135,Z2135⟩,Z3213⟩,⟨⟨(R u79 Z331 79),(R (R Z4712 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1393 u83 83),(R (R Z5783 u48 48) u112 112),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z7134 u116 116),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3378⟩,⟨⟨(R u15 Z519 15),(R (R Z4962 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1553,Z6131,Z1553,Z1553⟩,⟨(R u113 Z2744 113),(R (R (R Z7260 u18 18) u44 44) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3619⟩,⟨⟨Z710,(R (R Z5313 u86 86) u90 90),Z710,Z710⟩,⟨(R u104 Z1849 104),Z6547,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z3012 u106 106),(R (R Z7766 u116 116) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4410 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1129,(R (R Z5569 u90 90) u106 106),Z1129,Z1129⟩,⟨Z2217,(R (R (R Z6881 u68 68) u116 116) u118 118),Z2217,Z2217⟩,(R u63 Z3239 63)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4761 u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1469,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1469,Z1469⟩,⟨(R u113 Z2525 113),(R (R (R Z7175 u18 18) u82 82) u83 83),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3437⟩,⟨⟨(R Z586 u28 28),(R Z5041 u106 106),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u92 Z1645 92),(R (R Z6176 u18 18) u82 82),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u127 Z2834 127),(R (R (R Z7287 u18 18) u82 82) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3666⟩,⟨⟨(R u15 Z728 15),(R Z5353 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6607,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z3057 127),Z7839,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4510,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5656 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2288,(R Z6921 u83 83),Z2288,Z2288⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z446 65),(R (R Z4819 u90 90) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,(R Z5955 u68 68),Z1497,Z1497⟩,⟨(R u49 Z2542 49),(R (R (R Z7197 u18 18) u44 44) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3505⟩,⟨⟨(R u15 Z622 15),(R Z5112 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1736,(R (R (R Z6213 u18 18) u44 44) u82 82),Z1736,Z1736⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7441 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3722⟩,⟨⟨(R u79 Z749 79),(R Z5381 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2007 104),(R (R Z6684 u44 44) u118 118),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u92 Z3110 92),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4178,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5469 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2104,(R (R (R Z6751 u18 18) u68 68) u82 82),Z2104,Z2104⟩,Z3188⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1310 u18 18) u28 28),(R (R Z5739 u48 48) u112 112),(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨Z2342,(R (R (R Z7050 u18 18) u82 82) u116 116),Z2342,Z2342⟩,Z3320⟩,⟨⟨Z486,Z4910,Z486,Z486⟩,⟨Z1518,Z6063,Z1518,Z1518⟩,⟨Z2668,(R (R Z7244 u18 18) u82 82),Z2668,Z2668⟩,Z3589⟩,⟨⟨Z694,Z5155,Z694,Z694⟩,⟨Z1812,Z6419,Z1812,Z1812⟩,⟨Z2972,(R Z7736 u44 44),Z2972,Z2972⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4308 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u86 86),(R Z5531 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2144,(R (R Z6836 u68 68) u116 116),Z2144,Z2144⟩,Z3222⟩,⟨⟨(R u79 Z343 79),(R (R Z4720 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u102 Z2394 102),(R Z7158 u44 44),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3394⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4975 u48 48) u90 90) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6140,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2757,(R (R (R Z7267 u18 18) u44 44) u82 82),Z2757,Z2757⟩,Z3635⟩,⟨⟨Z714,(R (R Z5328 u86 86) u90 90),Z714,Z714⟩,⟨Z1885,Z6555,Z1885,Z1885⟩,⟨(R (R Z3016 u90 90) u106 106),Z7786,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3863⟩⟩,⟨⟨⟨Z148,Z4426,Z148,Z148⟩,⟨(R Z1154 u24 24),(R (R (R Z5581 u48 48) u90 90) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2224,(R (R (R Z6901 u18 18) u82 82) u83 83),Z2224,Z2224⟩,(R u63 Z3247 63)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4786 u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1479,(R (R Z5858 u48 48) u112 112),Z1479,Z1479⟩,⟨(R u113 Z2529 113),(R (R (R Z7180 u18 18) u82 82) u83 83),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3454⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5053 u48 48) u112 112),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6192 u18 18) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2846 127),(R (R (R Z7291 u18 18) u82 82) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3683⟩,⟨⟨(R u15 Z734 15),(R Z5363 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6619 u116 116),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3068,(R (R Z7848 u44 44) u118 118),Z3068,Z3068⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4538 u48 48) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1239,Z5661,Z1239,Z1239⟩,⟨(R Z2292 u106 106),Z6992,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3264⟩,⟨⟨(R u65 Z452 65),(R (R Z4845 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1502,(R (R (R Z5964 u18 18) u68 68) u82 82),Z1502,Z1502⟩,⟨(R u49 Z2547 49),(R (R Z7201 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3528⟩,⟨⟨(R u79 Z646 79),Z5128,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u102 Z1757 102),(R (R Z6218 u18 18) u82 82),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2912,(R Z7458 u116 116),Z2912,Z2912⟩,Z3745⟩,⟨⟨(R u79 Z754 79),(R (R Z5401 u86 86) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2015,(R (R Z6703 u116 116) u118 118),Z2015,Z2015⟩,Z3124,(R Z4060 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4260 u86 86) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R (R Z5504 u48 48) u112 112),Z935,Z935⟩,⟨Z2109,(R (R (R (R Z6759 u18 18) u44 44) u68 68) u82 82),Z2109,Z2109⟩,Z3197⟩,⟨⟨(R Z294 u86 86),Z4676,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1341,(R (R Z5749 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2347,(R Z7059 u83 83),Z2347,Z2347⟩,Z3326⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4918,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1530,(R Z6095 u118 118),Z1530,Z1530⟩,⟨(R u49 Z2701 49),(R (R Z7248 u18 18) u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3595⟩,⟨⟨Z702,(R (R (R Z5174 u48 48) u106 106) u112 112),Z702,Z702⟩,⟨Z1817,Z6496,Z1817,Z1817⟩,⟨Z2981,Z7755,Z2981,Z2981⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4356 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,(R Z5539 u90 90),Z1075,Z1075⟩,⟨Z2154,(R (R Z6854 u68 68) u118 118),Z2154,Z2154⟩,(R Z3228 u118 118)⟩,⟨⟨Z354,Z4732,Z354,Z354⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5832 u48 48) u112 112),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7163 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3412⟩,⟨⟨(R u79 Z551 79),(R (R Z5008 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6155,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2771,(R (R Z7279 u18 18) u82 82),Z2771,Z2771⟩,Z3642⟩,⟨⟨Z718,(R (R (R Z5333 u86 86) u90 90) u106 106),Z718,Z718⟩,⟨(R Z1894 u38 38),Z6568,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3024 63),Z7793,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3873⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4456 u48 48) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1171,(R (R Z5604 u48 48) u112 112),Z1171,Z1171⟩,⟨Z2236,(R (R Z6907 u18 18) u82 82),Z2236,Z2236⟩,(R u127 Z3251 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z4792 u86 86) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1483,(R (R Z5865 u48 48) u112 112),Z1483,Z1483⟩,⟨(R u113 Z2533 113),(R (R (R (R Z7186 u18 18) u82 82) u83 83) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460⟩,⟨⟨(R u92 Z601 92),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6199 u18 18) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2852 127),(R (R Z7348 u44 44) u83 83),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3697⟩,⟨⟨(R u15 Z739 15),(R Z5371 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1977,Z6659,Z1977,Z1977⟩,(R (R Z3094 u28 28) u44 44),(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4550,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1273,(R (R (R Z5689 u48 48) u106 106) u112 112),Z1273,Z1273⟩,⟨Z2300,(R Z7027 u44 44),Z2300,Z2300⟩,(R u63 Z3269 63)⟩,⟨⟨Z463,Z4860,Z463,Z463⟩,⟨Z1506,(R Z5991 u68 68),Z1506,Z1506⟩,⟨(R u49 Z2597 49),(R (R Z7219 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3539⟩,⟨⟨(R u79 Z657 79),Z5136,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1782,(R (R (R Z6223 u18 18) u82 82) u116 116),Z1782,Z1782⟩,⟨(R u49 Z2932 49),(R Z7692 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3765⟩,⟨⟨(R u15 Z761 15),(R Z5410 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6723 u68 68),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u127 Z3151 127),Z4114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26512 ok26512)
