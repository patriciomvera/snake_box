import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s39268 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195157) (lf 9002956945263654748180) (lf 90117)) (node (lf 10805813401) (lf 981891933633462330) (lf 10805813401) (lf 10805813401)) (node (lf 131405666967751) (lf 14630518874) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792478797) (lf 114354578513968) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13624500363) (lf 3440961) (lf 8560280133385698639910) (lf 13624500363)) (node (lf 1071961176664260750) (lf 16107044880) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 981890278326222912) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332435) (lf 990900782491205702) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537312403) (lf 3457393) (lf 9002857882564526833714) (lf 10537312403)) (node (lf 1405189058732695576) (lf 8043618169236979400728) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 68725718605909) (lf 765688908842614796) (lf 68725718605909) (lf 68725718605909)) (node (lf 13872528070710259515496) (lf 1099008059235991647) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 51131384569869) (lf 878301993364799516) (lf 9003056051943247773766) (lf 51131384569869)) (node (lf 696397) (lf 981870487116922908) (lf 696397) (lf 696397)) (node (lf 860261) (lf 860285396368900132) (lf 860261) (lf 860261)) (node (lf 9335178535360133824700) (lf 8707908114877520871436) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335435) (lf 3473695) (lf 945846087204601892) (lf 1335435)) (node (lf 1315106069256880132) (lf 131954482479180) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7583965263) (lf 9298023799943902789678) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 909832140035276850) (lf 1957999) (lf 1957999))) (node (node (lf 10470137988) (lf 3162443) (lf 8560280135584721895466) (lf 10470137988)) (node (lf 12282388627) (lf 1116998268757737488) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 981902372551442508) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 1004418179181199434) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838675991) (lf 3539321) (lf 990895278289027128) (lf 5838675991)) (node (lf 102816351084699) (lf 9298113859841822457880) (lf 102816351084699) (lf 102816351084699)) (node (lf 105180088500219139439820828) (lf 945860934504169484) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8389615723) (lf 8560027917512914272268) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506840682637) (lf 12214255651) (lf 8707908152260916215888) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 105565330604086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449944167) (lf 1062954526426628132) (lf 7449944167) (lf 7449944167)) (node (lf 2105535) (lf 6936741465019331723284) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11074117765) (lf 3326251) (lf 8117414159328276348964) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1080983770423492698) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712334) (lf 9150449851752004452406) (lf 1712334) (lf 1712334)) (node (lf 1974385) (lf 122609505796152) (lf 1974385) (lf 1974385))) (node (node (lf 44533509398541) (lf 3424599) (lf 891816085010481200) (lf 44533509398541)) (node (lf 16443220117) (lf 131948912312336) (lf 16443220117) (lf 16443220117)) (node (lf 16711868569) (lf 8043744303011894837332) (lf 16711868569) (lf 16711868569)) (node (lf 16980582645) (lf 1044949469739221055) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428900450345598996) (lf 1335312) (lf 1098992666072973368) (lf 10330428900450345598996)) (node (lf 12685107357) (lf 119857237147676) (lf 12685107357) (lf 12685107357)) (node (lf 1827031) (lf 105013292957716) (lf 1827031) (lf 1827031)) (node (lf 68727732084845) (lf 7674647252368028483596) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221199) (lf 14362632278) (lf 221199) (lf 221199)) (node (lf 1053962173398212802) (lf 136351925076026) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1908841) (lf 990883183862710310) (lf 1908841) (lf 1908841)) (node (lf 8658034801) (lf 9002812830075578630164) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1253509) (lf 3424567) (lf 9002956954059747770404) (lf 1253509)) (node (lf 1053944578863022218) (lf 1116976278524854288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410819158163) (lf 9298023806540972556346) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507192074449) (lf 1004418178241675324) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013756563) (lf 3539297) (lf 1098989367538040880) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 113259898847256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139083) (lf 105014769737770) (lf 138003542139083) (lf 138003542139083)) (node (lf 7986667575) (lf 1098993765584724050) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 10939990040) (lf 8707773033276978577468) (lf 12550643867)) (node (lf 1564847) (lf 9150449837458353291292) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 945837291984273428) (lf 1990885) (lf 1990885)) (node (lf 139105067180221) (lf 9002857861673805905932) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1237135) (lf 107214061273134) (lf 1237135) (lf 1237135)) (node (lf 5436448781) (lf 16107044940) (lf 5436448781) (lf 5436448781)) (node (lf 7315742763) (lf 945860936517435434) (lf 7315742763) (lf 7315742763)) (node (lf 3219847) (lf 8707709960891962720276) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 8707908119275567382548) (lf 155659)) (node (lf 1335331) (lf 1116999922454822970) (lf 1335331) (lf 1335331)) (node (lf 131405532717199) (lf 16643981408) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429734148749317144652) (lf 115455096930352) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 15944059559941) (lf 3178821) (lf 1098971775351783466) (lf 15944059559941)) (node (lf 62126769446959) (lf 954858784151683088) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433429) (lf 9298276011418640646208) (lf 7852433429) (lf 7852433429)) (node (lf 16846332147) (lf 1044943972181205062) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537345173) (lf 3178869) (lf 9002920932959310135346) (lf 10537345173)) (node (lf 67624059232299) (lf 864774697781821464) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718605853) (lf 801717705861644300) (lf 68725718605853) (lf 68725718605853)) (node (lf 13872528070710259417144) (lf 6936642381429482881036) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127663780156267462668) (lf 927848736091652124) (lf 8707800062571324244042) (lf 85837127663780156267462668)) (node (lf 6912860231) (lf 102266258800686) (lf 6912860231) (lf 6912860231)) (node (lf 7315693605) (lf 891802892548751396) (lf 7315693605) (lf 7315693605)) (node (lf 1056863) (lf 6936714443421567451156) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 1098968476816900132) (lf 7158066364012550996100)) (node (lf 1876133) (lf 1080977171206242382) (lf 1876133) (lf 1876133)) (node (lf 62127843434513) (lf 8855392014166615818286) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927727) (lf 1004418177570586674) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301739535) (lf 3359055) (lf 936846584397054000) (lf 5301739535)) (node (lf 16308920467) (lf 117653516156944) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248573974) (lf 1080983764853276748) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724936103172250681428) (lf 1044957722653294666) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10268893331) (lf 3391869) (lf 936857579513495608) (lf 10268893331)) (node (lf 9224227824150620029098) (lf 9298140881439586730008) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053717661) (lf 1044940126306500620) (lf 139103053717661) (lf 139103053717661)) (node (lf 8255135803) (lf 8707610877302113878028) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730837) (lf 13087752250) (lf 9003074072938827055186) (lf 121508719730837)) (node (lf 180326886932550) (lf 117659958689846) (lf 180326886932550) (lf 180326886932550)) (node (lf 7986798663) (lf 860280998456541222) (lf 7986798663) (lf 7986798663)) (node (lf 2056383) (lf 846758097833033748) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617434119) (lf 3506479) (lf 7674737337554715590692) (lf 2617434119)) (node (lf 1908901) (lf 131954482479200) (lf 1908901) (lf 1908901)) (node (lf 1966289) (lf 1116992771199696950) (lf 1966289) (lf 1966289)) (node (lf 62129722695761) (lf 127556167467064) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035389090458612408334) (lf 3359067) (lf 990895278289027120) (lf 10035389090458612408334)) (node (lf 134153036513428) (lf 6715317487938654404632) (lf 134153036513428) (lf 134153036513428)) (node (lf 136353804877976) (lf 1135023662652194900) (lf 136353804877976) (lf 136353804877976)) (node (lf 139104664461525) (lf 1062963868517261392) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268893333) (lf 13086851088) (lf 1098993765584617528) (lf 10268893333)) (node (lf 16980123837) (lf 138548935098396) (lf 16980123837) (lf 16980123837)) (node (lf 12987084341976450695200) (lf 846758098034458644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366077) (lf 909804095509299212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778263) (lf 1335392) (lf 778263) (lf 778263)) (node (lf 8634058124478159274122) (lf 116561118134336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196226605860044900) (lf 1062940778773078054) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 8657969217) (lf 936830091722686484) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2885787659) (lf 3211577) (lf 9003074047650059616292) (lf 2885787659)) (node (lf 61026184060971) (lf 85768349646864) (lf 61026184060971) (lf 61026184060971)) (node (lf 133605361344659) (lf 981886979791339578) (lf 133605361344659) (lf 133605361344659)) (node (lf 141303419314385) (lf 1044957721713770556) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220629) (lf 3260771) (lf 1062963868517138480) (lf 1220629)) (node (lf 855784546461073558) (lf 10201333784) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 138003407790235) (lf 115461539487826) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712130743) (lf 1062970471157170268) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627467) (lf 878301993096364056) (lf 8560235109484052758588) (lf 12550627467)) (node (lf 70922862534705) (lf 981870486714155036) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990887) (lf 1044940126843371540) (lf 1990887) (lf 1990887)) (node (lf 141304224719037) (lf 8117477196528920117260) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140627507527822) (lf 864791194952532022) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315496973) (lf 117661569302606) (lf 7315496973) (lf 7315496973)) (node (lf 16040960235) (lf 1044957720505810986) (lf 16040960235) (lf 16040960235)) (node (lf 3326211) (lf 8560181044298291658772) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3326235) (lf 8707610890496253411364) (lf 1204357)) (node (lf 417827) (lf 105564055797824) (lf 417827) (lf 417827)) (node (lf 8781650092566125297806) (lf 138555109113976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091627) (lf 127550328922160) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9887797112474236461066) (lf 3342661) (lf 8560136020396645777450) (lf 9887797112474236461066)) (node (lf 1369155863667154960) (lf 100062001020944) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 134705007206611) (lf 113256140750924) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880243) (lf 1062972120894373958) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 3309941) (lf 9002956961756329164850) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 83569326784536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057741) (lf 846753702135431180) (lf 68725987057741) (lf 68725987057741)) (node (lf 16712130793) (lf 8707529812508821061644) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506572230805) (lf 89620667432988) (lf 8707854105766852788298) (lf 121506572230805)) (node (lf 12027736550504854511622) (lf 116559910174766) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906709733) (lf 1004417077119418404) (lf 15906709733) (lf 15906709733)) (node (lf 974959) (lf 8560027921910960783380) (lf 974959) (lf 974959)))) (node (node (node (lf 106501) (lf 3326245) (lf 909817289648832548) (lf 106501)) (node (lf 10847144912193109418018) (lf 116559172075604) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 62128917192781) (lf 7822257256844736544822) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194319) (lf 1044957721042681906) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 3162451) (lf 108856349229104) (lf 11745222795)) (node (lf 12685041829) (lf 136347495530512) (lf 12685041829) (lf 12685041829)) (node (lf 16577650887) (lf 136347495694412) (lf 16577650887) (lf 16577650887)) (node (lf 139104933028083) (lf 1098989372571549770) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 3359103) (lf 1098987168514752568) (lf 12282159251)) (node (lf 1548349) (lf 95667980976156) (lf 1548349) (lf 1548349)) (node (lf 138553297944732) (lf 1062926485121916940) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980598971) (lf 846753699786522636) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939732) (lf 622627) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175328519692063703115) (lf 136351656640566) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 15638257863) (lf 860290894061338662) (lf 15638257863) (lf 15638257863)) (node (lf 1958111) (lf 945837291111579668) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1368199) (lf 3326257) (lf 7748542328248197529636) (lf 1368199)) (node (lf 10994520702000933650442) (lf 1117024662070427760) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12470512453668972429395) (lf 9298113876334496874550) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 62129454063665) (lf 129749620613176) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3422724115) (lf 3277149) (lf 936857579513495600) (lf 3422724115)) (node (lf 1499191) (lf 702645111196188696) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1135024762163822678) (lf 1794139) (lf 1794139)) (node (lf 9298276040563618513108) (lf 990907379560972370) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1319065) (lf 10939531280) (lf 1062977062656868408) (lf 1319065)) (node (lf 1564735) (lf 819740899189112860) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 1004411578487455764) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419772) (lf 1044912086343680012) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319063) (lf 16107724912) (lf 1319063) (lf 1319063)) (node (lf 6241755211) (lf 131954281152576) (lf 6241755211) (lf 6241755211)) (node (lf 136905372803301) (lf 860285396771553322) (lf 136905372803301) (lf 136905372803301)) (node (lf 17249050817) (lf 1062930883168108564) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9597722763) (lf 3359035) (lf 9002812839971183280166) (lf 9597722763)) (node (lf 91277957943850287122137102) (lf 12482723856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206032956583854226) (lf 105559559340096) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731837136) (lf 909835982755938374) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182728842672787832836) (lf 3260777) (lf 1098993765584617520) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 6715398552731947221016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 134153237332063) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781943) (lf 1062977068226936936) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 107212584878104) (lf 9003002003250161090620) (lf 1286173)) (node (lf 106115624304800) (lf 1134992876326453276) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925315) (lf 1062930883168428052) (lf 1925315) (lf 1925315)) (node (lf 139104664527069) (lf 7748569336651822268428) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362346525) (lf 963877534855512118) (lf 4362346525) (lf 4362346525)) (node (lf 61028331806791) (lf 138552290541646) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943819) (lf 105015306240048) (lf 16040943819) (lf 16040943819)) (node (lf 3260685) (lf 8560199058696801173524) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 90163711967268) (lf 1204359)) (node (lf 1466531) (lf 119859854393420) (lf 1466531) (lf 1466531)) (node (lf 5436465229) (lf 7084387489496965791790) (lf 5436465229) (lf 5436465229)) (node (lf 131957302051044) (lf 105015306289202) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 85771370446980) (lf 3342663) (lf 8560199070791429079082) (lf 85771370446980)) (node (lf 11289920815357227327522) (lf 102259682131984) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14832803989) (lf 116554675683404) (lf 14832803989) (lf 14832803989)) (node (lf 9224480056519836713138) (lf 936859785985917002) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 3408249) (lf 891816085010481208) (lf 1237015)) (node (lf 103916399648923) (lf 9298086838244058185752) (lf 103916399648923) (lf 103916399648923)) (node (lf 51132995575837) (lf 909804096918732812) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249018089) (lf 6936714439023520940044) (lf 17249018089) (lf 17249018089))) (node (node (lf 88521223348365) (lf 1135014318951071772) (lf 8560235120479169036368) (lf 88521223348365)) (node (lf 1035945575865442498) (lf 131953073193006) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906676901) (lf 990882084351082532) (lf 15906676901) (lf 15906676901)) (node (lf 2105595) (lf 6936723450620822208532) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1155205) (lf 3162411) (lf 1062939679261130788) (lf 1155205)) (node (lf 11745419399) (lf 1117010368419266646) (lf 11745419399) (lf 11745419399)) (node (lf 6510223377) (lf 864791189114060854) (lf 6510223377) (lf 6510223377)) (node (lf 16040911055) (lf 108864469516344) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 3293523) (lf 120952453529648) (lf 13892968591)) (node (lf 16443138213) (lf 116554675683344) (lf 16443138213) (lf 16443138213)) (node (lf 118211661586583) (lf 954876377143345230) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549875) (lf 1004418179583852624) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 1597475) (lf 945870276460675128) (lf 14429905047)) (node (lf 68723839311901) (lf 10469605404) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 860277698713649172) (lf 778331) (lf 778331)) (node (lf 16846250171) (lf 990868890009862156) (lf 16846250171) (lf 16846250171))) (node (node (lf 270363) (lf 13826023502) (lf 270363) (lf 270363)) (node (lf 12175328519692063694858) (lf 113262180548666) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16577781959) (lf 936839988334166054) (lf 16577781959) (lf 16577781959)) (node (lf 8658067577) (lf 1098959680723877908) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 8117504231320823922724) (lf 11208417415)) (node (lf 129205167055019) (lf 10200743952) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512453668972421138) (lf 1135007169977778230) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 111225898279995991730552880) (lf 909830485197799484) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12013707411) (lf 3440993) (lf 936859778536783920) (lf 12013707411)) (node (lf 30239992635415) (lf 100065759117336) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357895706) (lf 1135043453861691488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147479) (lf 1044957723190165586) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 136352529055760) (lf 8117459208518689669180) (lf 6107389979)) (node (lf 516143) (lf 837755299040804892) (lf 516143) (lf 516143)) (node (lf 942187) (lf 936853735786283028) (lf 942187) (lf 942187)) (node (lf 139105067245805) (lf 7674692288364302270476) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269911) (lf 16912769148) (lf 1269911) (lf 1269911)) (node (lf 51132458688525) (lf 14227767372) (lf 51132458688525) (lf 51132458688525)) (node (lf 1117024664621465828) (lf 909832139498405930) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 1157563659344281792) (lf 7674692292762348781588) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 11476787339) (lf 3277117) (lf 8117504232420335550502) (lf 11476787339)) (node (lf 131403384971407) (lf 14227767312) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045651) (lf 8855392024062220468288) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255348851) (lf 1004417079401119814) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182981046450943836164) (lf 3342701) (lf 1062977062656868400) (lf 10182981046450943836164)) (node (lf 66524816023577) (lf 7822239225953552613400) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555817037) (lf 738667311078342668) (lf 53332555817037) (lf 53332555817037)) (node (lf 66528440393785) (lf 1099005860212703327) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 51129505521685) (lf 1135014318682636312) (lf 8117504250012521594950) (lf 51129505521685)) (node (lf 140750441922720) (lf 9150539909450900865052) (lf 140750441922720) (lf 140750441922720)) (node (lf 8929278100447367282850) (lf 860278799299035172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345131228) (lf 9002947933666353479692) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509830169) (lf 1116999922186387510) (lf 6509830169) (lf 6509830169)) (node (lf 100949364644900102929432590) (lf 136353669906516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 108864469516336) (lf 15772246187) (lf 15772246187)) (node (lf 3457297) (lf 8560226080294565445652) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 8560280123490093989908) (lf 155653)) (node (lf 12953329821) (lf 102265520914490) (lf 12953329821) (lf 12953329821)) (node (lf 114912858267791) (lf 131956025983066) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930661) (lf 114362027737136) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7453250302387237781643) (lf 3506497) (lf 9003074048749571244070) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 16643981328) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852499029) (lf 1080969471202164800) (lf 7852499029) (lf 7852499029)) (node (lf 8255332403) (lf 990900776048754758) (lf 8255332403) (lf 8255332403))) (node (node (lf 117108525670547) (lf 3482023) (lf 7674737345251296985138) (lf 117108525670547)) (node (lf 1531963) (lf 864774696439644184) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 105012756086796) (lf 51133398294557) (lf 51133398294557)) (node (lf 113643749955258445950943288) (lf 6051198665889813790732) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127537679366701088780) (lf 878304192388087836) (lf 9003074066341757288518) (lf 85837127537679366701088780)) (node (lf 1459221260487196676) (lf 9298140883638609985564) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 7047258149) (lf 105014366765092) (lf 7047258149) (lf 7047258149)) (node (lf 9445872510601273245884) (lf 9003074034455920082956) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1597579) (lf 3490079) (lf 990882084149395492) (lf 1597579)) (node (lf 1315106069256880132) (lf 136352529055820) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5436465169) (lf 954858784151928878) (lf 5436465169) (lf 5436465169)) (node (lf 7584211047) (lf 936846585403932722) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 3244363) (lf 8707908131370195288106) (lf 1171471)) (node (lf 16308953267) (lf 1135012667535654928) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003847) (lf 117654187327564) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306045013) (lf 990902975072010314) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3691175955) (lf 3187075) (lf 1044938474622779448) (lf 3691175955)) (node (lf 138001260109995) (lf 963853889584152600) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766869) (lf 945832893937762316) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615707) (lf 8707601870102859120652) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719763613) (lf 12215148598) (lf 9003056057440805912656) (lf 121508719763613)) (node (lf 663623) (lf 12214435894) (lf 663623) (lf 663623)) (node (lf 7047274567) (lf 1062939679261450276) (lf 7047274567) (lf 7047274567)) (node (lf 2056439) (lf 8117333085738890510356) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 8560136017098110894116) (lf 11074183301)) (node (lf 1368229) (lf 1117012567442522202) (lf 1368229) (lf 1368229)) (node (lf 16107839694) (lf 9298023804341949300790) (lf 16107839694) (lf 16107839694)) (node (lf 62129856946225) (lf 115461539381304) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10035389081661512728588) (lf 3473751) (lf 909830483788398640) (lf 10035389081661512728588)) (node (lf 16443023509) (lf 136347495694352) (lf 16443023509) (lf 16443023509)) (node (lf 16711852185) (lf 963886874932985940) (lf 16711852185) (lf 16711852185)) (node (lf 136905641205973) (lf 1044949475577888848) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1261038684137005078) (lf 1597456) (lf 990907372917112888) (lf 1261038684137005078)) (node (lf 16980091067) (lf 10469769244) (lf 16980091067) (lf 16980091067)) (node (lf 1827023) (lf 81370236190740) (lf 1827023) (lf 1827023)) (node (lf 68727732019261) (lf 9002812825677532119052) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 778267) (lf 14362894422) (lf 778267) (lf 778267)) (node (lf 981897982089117834) (lf 138550948364346) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121032807) (lf 1044940128051331110) (lf 8121032807) (lf 8121032807)) (node (lf 8658034785) (lf 846758097833099284) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10201645188) (lf 3506487) (lf 8560280132286187012132) (lf 10201645188)) (node (lf 8633913991695749628042) (lf 10469212176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361377491) (lf 102261024456762) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303419347177) (lf 990896933999181884) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161240211) (lf 3162467) (lf 945870276460675120) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 116558433779736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733373595) (lf 105015306608690) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130803) (lf 1044956072647655516) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698127515) (lf 13087473688) (lf 8117504244514963456060) (lf 14698127515)) (node (lf 1581121) (lf 927827290380402716) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 990873288056496148) (lf 1876163) (lf 1876163)) (node (lf 139105067049149) (lf 7674737324360576057356) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564823) (lf 927848737299611694) (lf 1564823) (lf 1564823)) (node (lf 59928820162573) (lf 16643981388) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255266891) (lf 990896932791222314) (lf 8255266891) (lf 8255266891)) (node (lf 3260675) (lf 9002857866071852417044) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 9518673074317735018500) (lf 3375385) (lf 9003056024455457079316) (lf 9518673074317735018500)) (node (lf 303139) (lf 1135014320964337722) (lf 303139) (lf 303139)) (node (lf 131405532684431) (lf 16912449632) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314408012) (lf 120959097602096) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 42333143965709) (lf 3227973) (lf 9002812842170206535722) (lf 42333143965709)) (node (lf 62125695688721) (lf 95663954444304) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832804051) (lf 954876376337989708) (lf 14832804051) (lf 14832804051)) (node (lf 16443662547) (lf 1044957722384859206) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525703317) (lf 3195253) (lf 8117504239017405317170) (lf 117108525703317)) (node (lf 32439015923739) (lf 9298023787849274884120) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555767885) (lf 105012756152332) (lf 53332555767885) (lf 53332555767885)) (node (lf 13872528070710125199416) (lf 7453151215494289850380) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85837127663781805736230924) (lf 963877533110681628) (lf 9002947967751213940810) (lf 85837127663781805736230924)) (node (lf 5302181895) (lf 105564793733166) (lf 5302181895) (lf 5302181895)) (node (lf 958565) (lf 909832139095752740) (lf 958565) (lf 958565)) (node (lf 1007735) (lf 7674584206371291693076) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3227941) (lf 9002812838871671652388) (lf 1089541)) (node (lf 1368103) (lf 1080977173353726030) (lf 1368103) (lf 1368103)) (node (lf 6510223437) (lf 981880382721572910) (lf 6510223437) (lf 6510223437)) (node (lf 7449731119) (lf 990896933328093234) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154239499) (lf 3440975) (lf 945853783786012720) (lf 3154239499)) (node (lf 133603213631667) (lf 119852807847952) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134471) (lf 1117012562409111628) (lf 14430134471) (lf 14430134471)) (node (lf 13724918087124272316500) (lf 1062960575552520266) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268893319) (lf 3416479) (lf 945864778902454328) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 1116976278525444120) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297944788) (lf 1044912086343999500) (lf 138553297944788) (lf 138553297944788)) (node (lf 16980599027) (lf 8560054939110678544396) (lf 16980599027) (lf 16980599027))) (node (node (lf 121508719730829) (lf 12885426211) (lf 9003074078436385194076) (lf 121508719730829)) (node (lf 1663051) (lf 119858981978166) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 105014500917286) (lf 6912794663) (lf 6912794663)) (node (lf 2023663) (lf 891794094777827348) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3211569) (lf 8560181053094384680996) (lf 4765048839)) (node (lf 15570616484) (lf 136350381572192) (lf 15570616484) (lf 15570616484)) (node (lf 1728595) (lf 7896161326730020814902) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 127550328922168) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035389090458612408332) (lf 3391835) (lf 1044938474622779440) (lf 10035389090458612408332)) (node (lf 134152365310100) (lf 7084252369413516525592) (lf 134152365310100) (lf 134152365310100)) (node (lf 136353804877976) (lf 981902372954128470) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980549861) (lf 1098992671106433104) (lf 16980549861) (lf 16980549861))) (node (node (lf 1253527) (lf 113260637044752) (lf 1044956066809086008) (lf 1253527)) (node (lf 139101174472861) (lf 7084333436405832597532) (lf 139101174472861) (lf 139101174472861)) (node (lf 106390194929471084095471648) (lf 860290892853379092) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68727329235005) (lf 936825693676175372) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778255) (lf 1597536) (lf 778255) (lf 778255)) (node (lf 5436448843) (lf 117660629778496) (lf 5436448843) (lf 5436448843)) (node (lf 136905372803303) (lf 1098983323579875366) (lf 136905372803303) (lf 136905372803303)) (node (lf 8657838145) (lf 945837291111645204) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 5033271307) (lf 3277113) (lf 846767993437683750) (lf 5033271307)) (node (lf 61026184060967) (lf 1134992876326060048) (lf 61026184060967) (lf 61026184060967)) (node (lf 8929206034056162730178) (lf 1135009369001033786) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9445818464107210014928) (lf 1062954528037240892) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 15944596496403) (lf 3309923) (lf 1098992666072973360) (lf 15944596496403)) (node (lf 1107989974220161190) (lf 131951596797976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029675210) (lf 120959097626716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577880279) (lf 1062970465587028060) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111115) (lf 878304192119652376) (lf 9002956967253887303740) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 85768350040092) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 1044916484390510612) (lf 1892547) (lf 1892547)) (node (lf 141304224653533) (lf 8560199054298754662412) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1318945) (lf 878307492667850806) (lf 1318945) (lf 1318945)) (node (lf 59929625468941) (lf 13825212494) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846266603) (lf 1062954526829281322) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 9002902902068126203924) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 765702099828031524) (lf 1335429)) (node (lf 1351843) (lf 1116999922857476160) (lf 1351843) (lf 1351843)) (node (lf 8781650092566125265038) (lf 7084369475098456277038) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091621) (lf 129755190755376) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797112474035109892) (lf 3162439) (lf 7674737340853250474026) (lf 9887797112474035109892)) (node (lf 1466419) (lf 1080963973643681808) (lf 1466419) (lf 1466419)) (node (lf 121510330785941) (lf 1135020364117164108) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315731) (lf 1098987173548294214) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670533) (lf 3342709) (lf 9003001997752602951730) (lf 117108525670533)) (node (lf 94905178124558541550600218) (lf 1116976278525280280) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555702301) (lf 891817738975625228) (lf 53332555702301) (lf 53332555702301)) (node (lf 141303956283625) (lf 9002677717688710758412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 103914386186381) (lf 107212853477404) (lf 8707908148962381332554) (lf 103914386186381)) (node (lf 127008023109831) (lf 117659421818926) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443580645) (lf 945860936114782244) (lf 16443580645) (lf 16443580645)) (node (lf 974943) (lf 8707601874500905631764) (lf 974943) (lf 974943)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 936838887815708708) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 116561319559252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 53331750395921) (lf 8043618185729653817398) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194287) (lf 1062954527366152242) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706443) (lf 3195219) (lf 111055640920112) (lf 13892706443)) (node (lf 12685041813) (lf 138546787221520) (lf 12685041813) (lf 12685041813)) (node (lf 14430036119) (lf 138546787385420) (lf 14430036119) (lf 14430036119)) (node (lf 136905641320661) (lf 1098989367538212938) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429642899) (lf 3383707) (lf 936859778536783928) (lf 14429642899)) (node (lf 35738222026781) (lf 100066027552796) (lf 35738222026781) (lf 35738222026781)) (node (lf 138553297895580) (lf 1062972117002059788) (lf 138553297895580) (lf 138553297895580)) (node (lf 16846315739) (lf 891789696731316236) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615939724) (lf 1335372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12175256455500821782538) (lf 138550679928886) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15638257831) (lf 891817740720455718) (lf 15638257831) (lf 15638257831)) (node (lf 1958079) (lf 990873288056373268) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1630343) (lf 3162419) (lf 8560199067492894195748) (lf 1630343)) (node (lf 10994736874783047434250) (lf 1135039060579942512) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470404365078758055954) (lf 963870382258569270) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 111225898279995991999184976) (lf 134153237332024) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5570207763) (lf 3318163) (lf 945864778902454320) (lf 5570207763)) (node (lf 31339772796967) (lf 9150287705672744402968) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 1080983764853325914) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023543) (lf 990907373118521426) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 13087014928) (lf 1099008059235991608) (lf 1269787)) (node (lf 532543) (lf 7822239228152575868956) (lf 532543) (lf 532543)) (node (lf 942181) (lf 909832138022010900) (lf 942181) (lf 942181)) (node (lf 114852675792889672658288700) (lf 1062926485121597452) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319055) (lf 16643981347) (lf 1319055) (lf 1319055)) (node (lf 7315497035) (lf 136352327729216) (lf 7315497035) (lf 7315497035)) (node (lf 16175145189) (lf 105014769418282) (lf 16175145189) (lf 16175145189)) (node (lf 17249018097) (lf 1098959680723943444) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10403029131) (lf 3391803) (lf 891803990382542886) (lf 10403029131)) (node (lf 91277957943849737030778894) (lf 12885426192) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8929206034056095482002) (lf 1116998268757835840) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011731804368) (lf 1004413780866187334) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 1044956066809086000) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 7084333434206809341976) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 860268902083624972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577650871) (lf 1062977062656868447) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 981891931351760920) (lf 8707908141265799938108) (lf 15944730714125)) (node (lf 140750441922748) (lf 8043708243428550230044) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925283) (lf 1062972117538930708) (lf 1925283) (lf 1925283)) (node (lf 139104664527037) (lf 8117504218126684389388) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6509830173) (lf 981891933365026870) (lf 6509830173) (lf 6509830173)) (node (lf 61028197556295) (lf 119860995244116) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 12818251824) (lf 16040943787) (lf 16040943787)) (node (lf 3293453) (lf 8707773011286746021908) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 891802890870849572) (lf 1335431)) (node (lf 1351717) (lf 10939531340) (lf 1351717) (lf 1351717)) (node (lf 53331750412365) (lf 7822284274044454305838) (lf 53331750412365) (lf 53331750412365)) (node (lf 138554573168874) (lf 860290894866645042) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9463480452) (lf 3375433) (lf 8117504234619358806058) (lf 9463480452)) (node (lf 11289920813158002606098) (lf 1135009369000722448) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16443416725) (lf 1080980466318344268) (lf 16443416725) (lf 16443416725)) (node (lf 2007157) (lf 936859779543466058) (lf 2007157) (lf 2007157))) (node (node (lf 1677910035) (lf 3424633) (lf 909830483788398648) (lf 1677910035)) (node (lf 138001394393267) (lf 8043735262827291246616) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718556701) (lf 936853735249412108) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284712) (lf 7453223273088327909388) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914654638229) (lf 11677319203) (lf 8707809073069113884752) (lf 103914654638229)) (node (lf 963883583311200390) (lf 136351119769646) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443547813) (lf 1044940127917113380) (lf 16443547813) (lf 16443547813)) (node (lf 2105591) (lf 7748380189865518874644) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1220741) (lf 3195179) (lf 1098968476816965668) (lf 1220741)) (node (lf 15503581351) (lf 1135024766928781398) (lf 15503581351) (lf 15503581351)) (node (lf 7583965201) (lf 7822284278442500816950) (lf 7583965201) (lf 7583965201)) (node (lf 16040911023) (lf 122608834625592) (lf 16040911023) (lf 16040911023))) (node (node (lf 927837190347636870) (lf 3342675) (lf 127550328602672) (lf 927837190347636870)) (node (lf 16443138197) (lf 1080980466318344208) (lf 16443138197) (lf 16443138197)) (node (lf 9076798001593970114710) (lf 963883576398102606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662549) (lf 990906280049344592) (lf 16443662549) (lf 16443662549))) (node (node (lf 1253401) (lf 107214597963811) (lf 990906273405468728) (lf 1253401)) (node (lf 1423205656265465884) (lf 113260167282716) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 778327) (lf 738671709124853780) (lf 778327) (lf 778327)) (node (lf 16846119099) (lf 1044912086343614476) (lf 16846119099) (lf 16846119099))) (node (node (lf 270351) (lf 14227767331) (lf 270351) (lf 270351)) (node (lf 129207314800843) (lf 116560715481146) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 1004417077253636134) (lf 16577781927) (lf 16577781927)) (node (lf 8658067569) (lf 6936777493816350752788) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355901063) (lf 3309875) (lf 8560226089090658467876) (lf 13355901063)) (node (lf 837765199679471754) (lf 819738698689216528) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410953392339) (lf 7822284280641524072506) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279994892218925104) (lf 1004413780195098684) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14161191059) (lf 3473761) (lf 990902974870536240) (lf 14161191059)) (node (lf 65424633258023) (lf 102264782405656) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 105012756471820) (lf 121510733439179) (lf 121510733439179)) (node (lf 8121147447) (lf 1062964968028889170) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957988797898440714) (lf 138551552344080) (lf 8560181066288524214332) (lf 85232590957988797898440714)) (node (lf 1581247) (lf 864776895462899740) (lf 1581247) (lf 1581247)) (node (lf 13060808272824844976162) (lf 936830092729516052) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 139105067245789) (lf 8117414146134136815628) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269903) (lf 16913031292) (lf 1269903) (lf 1269903)) (node (lf 59928551710733) (lf 14362001484) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 936853737262678058) (lf 1925227) (lf 1925227)) (node (lf 3162371) (lf 7748479269057321205780) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624270987) (lf 3350935) (lf 8560226090190170095654) (lf 13624270987)) (node (lf 131403384938639) (lf 14362001424) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995624981) (lf 9150539929242110165056) (lf 51132995624981) (lf 51132995624981)) (node (lf 7852679251) (lf 945864786217418822) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046451145187332) (lf 3285391) (lf 1099008059235991600) (lf 10182981046451145187332)) (node (lf 1405158271937331224) (lf 8043600154838469885976) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 68725987057755) (lf 860278797688422412) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440295481) (lf 1099005867393450088) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 33537050976269) (lf 10940022812) (lf 8560226107782356140102) (lf 33537050976269)) (node (lf 1630403) (lf 9298113862040845713436) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 860280998322323492) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131196) (lf 9002956940865608237068) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 4362346513) (lf 1135014320695902262) (lf 4362346513) (lf 4362346513)) (node (lf 114912858300615) (lf 138552693194836) (lf 114912858300615) (lf 114912858300615)) (node (lf 9224444023324234301610) (lf 108858027065392) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490065) (lf 8707800032884510294036) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90119) (lf 3277077) (lf 8707854076080038838292) (lf 90119)) (node (lf 12953329817) (lf 1080966176089964602) (lf 12953329817) (lf 12953329817)) (node (lf 131405532717255) (lf 138553095848026) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930637) (lf 114355585286192) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 3522881) (lf 93462246850602) (lf 1155085)) (node (lf 8781505959233624260750) (lf 16912449552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820693) (lf 1116998268757999680) (lf 6241820693) (lf 6241820693)) (node (lf 7718199347) (lf 1004423676470984774) (lf 7718199347) (lf 7718199347))) (node (node (lf 14295408787) (lf 3506545) (lf 9002902918560800620594) (lf 14295408787)) (node (lf 33539064487979) (lf 7822284261949826400280) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605901) (lf 76972189679628) (lf 68725718605901) (lf 68725718605901)) (node (lf 13872528070710259515448) (lf 666609713886167052) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663781805736280084) (lf 89620667269148) (lf 8117504252211544850506) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 1134992876326617116) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 860290893927120932) (lf 7852630117) (lf 7852630117)) (node (lf 1056887) (lf 738671705970737172) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1335443) (lf 3522847) (lf 1044925280483147812) (lf 1335443)) (node (lf 1315106069256880132) (lf 138551552344140) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 62128917192783) (lf 95663954690094) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 1004417078058942514) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973575) (lf 3260747) (lf 9003074050948594499626) (lf 1140973575)) (node (lf 12550824083) (lf 113254932774928) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 1135024762163740748) (lf 47834326425623) (lf 47834326425623)) (node (lf 112434676557187077582389332) (lf 1044946177043005514) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3691175943) (lf 3219847) (lf 1098981670956531768) (lf 3691175943)) (node (lf 138001260109979) (lf 981868288093667352) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733455517) (lf 990896930777956364) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615675) (lf 9002749775282748817420) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386137229) (lf 13087719478) (lf 9003074071839315427408) (lf 103914386137229)) (node (lf 860231) (lf 113261912113206) (lf 860231) (lf 860231)) (node (lf 7047274535) (lf 1098983323445657636) (lf 7047274535) (lf 7047274535)) (node (lf 2056431) (lf 9002776801278559600660) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1105927) (lf 3408175) (lf 8707709969688055742500) (lf 1105927)) (node (lf 15637733541) (lf 1135026965952036954) (lf 15637733541) (lf 15637733541)) (node (lf 16107839694) (lf 954863182198439990) (lf 16107839694) (lf 16107839694)) (node (lf 62129856913457) (lf 120959097602104) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10035389090457605750796) (lf 3490135) (lf 936852081955274800) (lf 10035389090457605750796)) (node (lf 103366039732372) (lf 138546787385360) (lf 103366039732372) (lf 103366039732372)) (node (lf 16644751572) (lf 981901273442500692) (lf 16644751572) (lf 16644751572)) (node (lf 16712114405) (lf 1044949469739343952) (lf 16712114405) (lf 16712114405))) (node (node (lf 1261038684137005076) (lf 107214597963792) (lf 1044950569250865208) (lf 1261038684137005076)) (node (lf 139100906021021) (lf 131951865233436) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450695248) (lf 860285395295158292) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70926889558109) (lf 846753699786588172) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 188431) (lf 14631067738) (lf 188431) (lf 188431)) (node (lf 1053955576127045770) (lf 12885524544) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121032805) (lf 1044926379995160614) (lf 8121032805) (lf 8121032805)) (node (lf 8658034753) (lf 891794094777892884) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1138699) (lf 3522871) (lf 8707854084876131860516) (lf 1138699)) (node (lf 1433647) (lf 837755296490422288) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 954865382027067450) (lf 120410953375891) (lf 120410953375891)) (node (lf 132507057856721) (lf 990895278490615868) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161436819) (lf 3195235) (lf 990906273405468720) (lf 14161436819)) (node (lf 135801968418983) (lf 117657945423896) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 12818571320) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130791) (lf 1044956066809110620) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627475) (lf 878297595049787416) (lf 8560226102284798001212) (lf 12550627475)) (node (lf 35738222010417) (lf 954848888547278876) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876131) (lf 990896931314827284) (lf 1876131) (lf 1876131)) (node (lf 141304224719085) (lf 8707754992490189996044) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826967) (lf 1116999921649516590) (lf 1826967) (lf 1826967)) (node (lf 7315628109) (lf 16912449612) (lf 7315628109) (lf 7315628109)) (node (lf 8255266859) (lf 1044940128319766570) (lf 8255266859) (lf 8255266859)) (node (lf 3285391) (lf 7674737328758622568468) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 9003074038853966594068) (lf 1106053)) (node (lf 319523) (lf 927847087293972544) (lf 319523) (lf 319523)) (node (lf 8781650092566125297862) (lf 136355548954736) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788191944845590604) (lf 120952655151152) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 42333143932933) (lf 3260741) (lf 936842186350592042) (lf 42333143932933)) (node (lf 62126769446929) (lf 864791188308672528) (lf 62126769446929) (lf 62126769446929)) (node (lf 16443416787) (lf 963883575726948428) (lf 16443416787) (lf 16443416787)) (node (lf 16443662515) (lf 1062958376529264710) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876933) (lf 3228021) (lf 8560226096787239862322) (lf 10268876933)) (node (lf 67623924949035) (lf 954846689524023320) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057749) (lf 76972189745164) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554793) (lf 7674512144379207122956) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 86322065875085) (lf 981870486713819164) (lf 8560235117180634153034) (lf 86322065875085)) (node (lf 6912925767) (lf 11677564974) (lf 6912925767) (lf 6912925767)) (node (lf 7852564517) (lf 936853736860024868) (lf 7852564517) (lf 7852564517)) (node (lf 1007727) (lf 7748371182666264117268) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 846766893926121508) (lf 1409392645)) (node (lf 30239724199943) (lf 1117005970372755534) (lf 30239724199943) (lf 30239724199943)) (node (lf 7583965261) (lf 7084387493895012302902) (lf 7583965261) (lf 7583965261)) (node (lf 16175194347) (lf 1044940128856637490) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154239495) (lf 3457359) (lf 1098976173398310960) (lf 3154239495)) (node (lf 133603213598867) (lf 6443073552) (lf 133603213598867) (lf 133603213598867)) (node (lf 16577650899) (lf 1135026961187029068) (lf 16577650899) (lf 16577650899)) (node (lf 13724936101522781798484) (lf 1062960569982378058) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282175639) (lf 3506557) (lf 990900775847247928) (lf 12282175639)) (node (lf 9224227824150619963546) (lf 1134990677303361560) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510666338460) (lf 1044957718492545036) (lf 121510666338460) (lf 121510666338460)) (node (lf 16980599019) (lf 8707628891700623392780) (lf 16980599019) (lf 16980599019))) (node (node (lf 6936696433977169445004) (lf 12886237248) (lf 9003074085033454960744) (lf 6936696433977169445004)) (node (lf 50033081294923) (lf 12214599734) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 860285396503117862) (lf 16040927463) (lf 16040927463)) (node (lf 2023647) (lf 909808493555744788) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1171591) (lf 3244337) (lf 8707755005684329529380) (lf 1171591)) (node (lf 1400875) (lf 138549404860512) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 954863183003811894) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926084186161) (lf 127558314950712) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1204243) (lf 3178845) (lf 1062952873400696880) (lf 1204243)) (node (lf 1098981675118133396) (lf 702645109854011416) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 16644751512) (lf 1080981565830070358) (lf 16644751512) (lf 16644751512)) (node (lf 16980549845) (lf 1098992666073096272) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780629) (lf 113262784528400) (lf 1062970465587003448) (lf 10805780629)) (node (lf 16980091037) (lf 6863008536317934354460) (lf 16980091037) (lf 16980091037)) (node (lf 12987084341976450596896) (lf 891817739512496148) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 68726792364093) (lf 945832893065134092) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86441664369572614215221262) (lf 16107044899) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928820162635) (lf 119859653066816) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175145191) (lf 1098969576328912934) (lf 16175145191) (lf 16175145191)) (node (lf 17249050873) (lf 990873288056438804) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2885804043) (lf 3309881) (lf 936839987327270950) (lf 2885804043)) (node (lf 91276186993368266130636814) (lf 11677319184) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8043744303020015894674) (lf 954868679756578880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837160) (lf 1098983325056270396) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15944596496389) (lf 3342691) (lf 990907372917112880) (lf 15944596496389)) (node (lf 1107989974220161174) (lf 136349643374616) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191345281055680184474) (lf 127556167467103) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577880247) (lf 1098999268176199772) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698373275) (lf 878307490654584856) (lf 8560280145480326545468) (lf 14698373275)) (node (lf 96718788228421268288176160) (lf 1080949679992700956) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892515) (lf 1044957719029415956) (lf 1892515) (lf 1892515)) (node (lf 141304224653501) (lf 8707773006888699510796) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214830105) (lf 107214598144054) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 131955220676686) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 1098983323848310826) (lf 15906726091) (lf 15906726091)) (node (lf 3178765) (lf 7674755343157132083220) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 765702100364902436) (lf 1597573)) (node (lf 1368227) (lf 113260637044812) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 7822239238048180518958) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399416036) (lf 134153237332016) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887797112474236461060) (lf 3211591) (lf 8707755008982864412714) (lf 9887797112474236461060)) (node (lf 63225878470707) (lf 1116992771199516688) (lf 63225878470707) (lf 63225878470707)) (node (lf 134704470319253) (lf 963886874261880908) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315699) (lf 1098987168514957382) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295474325) (lf 3252619) (lf 9003056040948131495986) (lf 14295474325)) (node (lf 94905178124557991190806554) (lf 1134990677303197720) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057693) (lf 891789698409218060) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018101) (lf 738667307924226060) (lf 17249018101) (lf 17249018101))) (node (node (lf 121506572230797) (lf 1080971123422527516) (lf 9003056054142271029322) (lf 121506572230797)) (node (lf 118211393151111) (lf 119858445107246) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241445) (lf 945846088077295652) (lf 15638241445) (lf 15638241445)) (node (lf 909407) (lf 9002749779680795328532) (lf 909407) (lf 909407)))) (node (node (node (lf 172037) (lf 3211559) (lf 990882084149461028) (lf 172037)) (node (lf 10847144912192639614982) (lf 1080980471888609364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62127843418129) (lf 9150422830154240180278) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943823) (lf 1098983324385181746) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 3227987) (lf 114354578456624) (lf 11745222791)) (node (lf 16443220147) (lf 963883575726948368) (lf 16443220147) (lf 16443220147)) (node (lf 16577650839) (lf 1135043453861691468) (lf 16577650839) (lf 16577650839)) (node (lf 16712114419) (lf 945870283775557712) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282159239) (lf 3408255) (lf 990902974870536248) (lf 12282159239)) (node (lf 68723839311931) (lf 102265050841116) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 1098983321835044876) (lf 1826911) (lf 1826911)) (node (lf 16846315707) (lf 909804095509233676) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414155484147122316) (lf 1597516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175328513094859710474) (lf 105565599039546) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16040911047) (lf 909832139229970470) (lf 16040911047) (lf 16040911047)) (node (lf 9445859000902036996286) (lf 1044916484390125588) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208351879) (lf 3195187) (lf 8707773020082839044132) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 1135043458626453624) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512451469814947858) (lf 981884780768084022) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 111225344864161882050265136) (lf 891817742196850748) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5570453523) (lf 3375457) (lf 990900775847247920) (lf 5570453523)) (node (lf 65424767508531) (lf 9297861658262689251352) (lf 65424767508531) (lf 65424767508531)) (node (lf 50033349713947) (lf 1117012562409160794) (lf 50033349713947) (lf 50033349713947)) (node (lf 8121147507) (lf 1044950575089516626) (lf 8121147507) (lf 8121147507))) (node (node (lf 3959660571) (lf 131952334995472) (lf 7453376421863937851452) (lf 3959660571)) (node (lf 516155) (lf 819740900531290140) (lf 516155) (lf 516155)) (node (lf 876647) (lf 909808494965243924) (lf 876647) (lf 876647)) (node (lf 114852675792889672121417788) (lf 1098955282677432332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564833) (lf 16644333688) (lf 1564833) (lf 1564833)) (node (lf 5167996941) (lf 138551351017536) (lf 5167996941) (lf 5167996941)) (node (lf 16712016101) (lf 860290894329774122) (lf 16712016101) (lf 16712016101)) (node (lf 17249018049) (lf 7305757411287486660628) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11476770955) (lf 3506491) (lf 936839987327336486) (lf 11476770955)) (node (lf 96218744414351) (lf 622608) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 1135012667535753280) (lf 1744981) (lf 1744981)) (node (lf 1153054011597586640) (lf 936857586962661446) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10182981046451145187346) (lf 3244397) (lf 1062970465587003440) (lf 10182981046451145187346)) (node (lf 66524816023607) (lf 8855220865286147522584) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 666609717040283660) (lf 1810525) (lf 1810525)) (node (lf 9150697582724241866934) (lf 1062977070374420584) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537051025429) (lf 1080971123154092056) (lf 9003074060844199149628) (lf 33537051025429)) (node (lf 1153027620231151776) (lf 8043735265026314502172) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990851) (lf 1098983322371915796) (lf 1990851) (lf 1990851)) (node (lf 139104664395965) (lf 8560226075896518934540) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2214797329) (lf 100066497658934) (lf 2214797329) (lf 2214797329)) (node (lf 43435743043599) (lf 14227865684) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250187) (lf 105015977410608) (lf 16846250187) (lf 16846250187)) (node (lf 3326221) (lf 9002920916466635718676) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 909817289648767012) (lf 1597575)) (node (lf 160531180961796) (lf 13087014988) (lf 160531180961796) (lf 160531180961796)) (node (lf 44535523155985) (lf 8855301942174068244526) (lf 44535523155985) (lf 44535523155985)) (node (lf 138554371817700) (lf 891817741525762098) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10470137994) (lf 3424585) (lf 8560226092389193351210) (lf 10470137994)) (node (lf 11289920815357025861650) (lf 954868679756480528) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 134705007206549) (lf 1117009263874179148) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867123) (lf 1004417079669555274) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1677910023) (lf 3449251) (lf 936852081955274808) (lf 1677910023)) (node (lf 103916399583387) (lf 954846690329395224) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718491165) (lf 936825694683004940) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056315) (lf 7674584201973245181964) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682645) (lf 11678277678) (lf 8560280156475442823248) (lf 121506840682645)) (node (lf 1035941177349128326) (lf 138550143057966) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1099008067021611172) (lf 1044957720103157796) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 2105583) (lf 9002758786880050085908) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1351813) (lf 3244331) (lf 7305757420083579682852) (lf 1351813)) (node (lf 12282290311) (lf 119857706958938) (lf 12282290311) (lf 12282290311)) (node (lf 62128917192721) (lf 864791190456238134) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 111063492804664) (lf 16040714415) (lf 16040714415))) (node (node (lf 26939175854093) (lf 3359063) (lf 129749620293680) (lf 26939175854093)) (node (lf 12684927125) (lf 117654187327504) (lf 12684927125) (lf 12684927125)) (node (lf 16711868629) (lf 981897974907617358) (lf 16711868629) (lf 16711868629)) (node (lf 139104933028069) (lf 990906273606893648) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759301653) (lf 107212584452112) (lf 1044949469739221048) (lf 31337759301653)) (node (lf 12953559227) (lf 116558702215196) (lf 12953559227) (lf 12953559227)) (node (lf 778319) (lf 860278798225293332) (lf 778319) (lf 778319)) (node (lf 9298289549712696230074) (lf 1062926485121531916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778273) (lf 14228414548) (lf 778273) (lf 778273)) (node (lf 120410416439435) (lf 12483035194) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 945860936248999974) (lf 15503777959) (lf 15503777959)) (node (lf 8658067553) (lf 7748434233061047418900) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13356032135) (lf 3326259) (lf 8707800041680603316260) (lf 13356032135)) (node (lf 1053944579064422562) (lf 864774695634010128) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133605092925651) (lf 8043645209526441345082) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192107241) (lf 936852082962071612) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 3490145) (lf 1044946171204288560) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 105563317338136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139091) (lf 105013293342740) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986896951) (lf 1062972121699680338) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537361555) (lf 878287699444989976) (lf 8117477222917199183932) (lf 10537361555)) (node (lf 1564859) (lf 7822284264148849655836) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 1004417076045676564) (lf 1892581) (lf 1892581)) (node (lf 139105067245757) (lf 8560136003903971360780) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564827) (lf 878301994572759086) (lf 1564827) (lf 1564827)) (node (lf 6241787981) (lf 14630469708) (lf 6241787981) (lf 6241787981)) (node (lf 8255283307) (lf 936842187357421610) (lf 8255283307) (lf 8255283307)) (node (lf 3187075) (lf 8117414150532183326740) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11476885643) (lf 3375425) (lf 8707800042780114944038) (lf 11476885643)) (node (lf 855780147877691534) (lf 14630469648) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433491) (lf 9298113881832055013440) (lf 7852433491) (lf 7852433491)) (node (lf 7852679219) (lf 945864779774967878) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321931657363) (lf 3375473) (lf 1062947375842525234) (lf 86321931657363)) (node (lf 1405189058732695606) (lf 819738701508034584) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 53332555816989) (lf 747674510333100044) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926621122617) (lf 1099008059235991615) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 51129237020685) (lf 13087506460) (lf 8707800060372300988486) (lf 51129237020685)) (node (lf 1663171) (lf 8043744272225569259548) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 105014366699556) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345000124) (lf 8560280119092047478796) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6509830161) (lf 927848738104918074) (lf 6509830161) (lf 6509830161)) (node (lf 131405666967755) (lf 14362083414) (lf 131405666967755) (lf 131405666967755)) (node (lf 1941613) (lf 111063492804656) (lf 1941613) (lf 1941613)) (node (lf 3522833) (lf 9002947938064399990804) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 155655) (lf 3293461) (lf 9003001981259928535060) (lf 155655)) (node (lf 105563922071704) (lf 1080971125435793466) (lf 105563922071704) (lf 105563922071704)) (node (lf 113813078204559) (lf 16107044960) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314408036) (lf 115461539381296) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944059559947) (lf 3547567) (lf 936842186350526506) (lf 15944059559947)) (node (lf 35737416622097) (lf 819750793317302288) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327672045589) (lf 1135012667535917120) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577896691) (lf 1044943978019749958) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 3539313) (lf 8560199075189475590194) (lf 86321931657349)) (node (lf 67624059232307) (lf 8043645190834743672856) (lf 67624059232307) (lf 67624059232307)) (node (lf 51133398229021) (lf 860285394758287372) (lf 51133398229021) (lf 51133398229021)) (node (lf 13872496543863466164280) (lf 666609714423037964) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85837127663781805736280076) (lf 107212853313564) (lf 8560226109981379395658) (lf 85837127663781805736280076)) (node (lf 5839118407) (lf 100067235512366) (lf 5839118407) (lf 5839118407)) (node (lf 893029) (lf 891817740586237988) (lf 893029) (lf 893029)) (node (lf 1056879) (lf 738671706507608084) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597587) (lf 3178789) (lf 1062939679261065252) (lf 1597587)) (node (lf 1351813) (lf 113260637192270) (lf 1351813) (lf 1351813)) (node (lf 53331750412305) (lf 1080959575597350958) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584210991) (lf 945860937054306354) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3342667) (lf 846774590507466800) (lf 3154255887)) (node (lf 16308986035) (lf 116553870311440) (lf 16308986035) (lf 16308986035)) (node (lf 12618104422856248672278) (lf 119853210615884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13724936103172250681444) (lf 1044946171204460618) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838921751) (lf 3375485) (lf 909835981346619448) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 9150566928849641881624) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 990868890211549196) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255332443) (lf 7674593209172499939340) (lf 8255332443) (lf 8255332443))) (node (node (lf 121506572181645) (lf 12483584058) (lf 9003002015344788996178) (lf 121506572181645)) (node (lf 860241) (lf 116560447045686) (lf 860241) (lf 860241)) (node (lf 7449927751) (lf 1098968476817285156) (lf 7449927751) (lf 7449927751)) (node (lf 2056415) (lf 81367618945044) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 9002857874867945439268) (lf 2617368583)) (node (lf 1908903) (lf 131952334995552) (lf 1908903) (lf 1908903)) (node (lf 16107839694) (lf 100062001201206) (lf 16107839694) (lf 16107839694)) (node (lf 70926084186217) (lf 120952655151160) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 82209907429036952849072140) (lf 3539287) (lf 945859281344233520) (lf 82209907429036952849072140)) (node (lf 134153036513444) (lf 85772107743256) (lf 134153036513444) (lf 134153036513444)) (node (lf 14363033752) (lf 1080980466318442580) (lf 14363033752) (lf 14363033752)) (node (lf 16712114389) (lf 1044957723055947856) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893333) (lf 10939367440) (lf 1062964968028782648) (lf 10268893333)) (node (lf 12953559197) (lf 136349911810076) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600452128) (lf 105013293023252) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 68727329366109) (lf 891789696731381772) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 516119) (lf 14631329882) (lf 516119) (lf 516119)) (node (lf 1053962173196812426) (lf 113262583201856) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121098345) (lf 1062954526560845862) (lf 8121098345) (lf 8121098345)) (node (lf 8657969249) (lf 909808493555810324) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1812045835) (lf 3178809) (lf 8707908128071660404772) (lf 1812045835)) (node (lf 26941189349415) (lf 864776894657298448) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605092909203) (lf 963872581281824826) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303419347153) (lf 1044940129527726140) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 1044949469739221040) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 119856968712216) (lf 135801968418967) (lf 135801968418967)) (node (lf 120410684874907) (lf 105015977697340) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712130775) (lf 1044957723861254236) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111123) (lf 819744752580083736) (lf 8117513251714218213436) (lf 14698111123)) (node (lf 35737953509409) (lf 963856087936237596) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925351) (lf 990873288258060308) (lf 1925351) (lf 1925351)) (node (lf 141304224719069) (lf 7674755338759085572108) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564815) (lf 1135014320159031342) (lf 1564815) (lf 1564815)) (node (lf 6241755149) (lf 116562057658446) (lf 6241755149) (lf 6241755149)) (node (lf 7181262891) (lf 1044928579018416170) (lf 7181262891) (lf 7181262891)) (node (lf 3293443) (lf 8117459186528457113620) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 747687701855387684) (lf 1138821)) (node (lf 352291) (lf 963875884313002048) (lf 352291) (lf 352291)) (node (lf 8191291231262545068174) (lf 138554572243056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788193594314358860) (lf 127556167467056) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9887797105876965343236) (lf 3293509) (lf 7305757423382114566186) (lf 9887797105876965343236)) (node (lf 1369155863667154990) (lf 954863182198259728) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14295916693) (lf 981897974504865868) (lf 14295916693) (lf 14295916693)) (node (lf 16577880275) (lf 1062958370959122502) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295441557) (lf 3277173) (lf 9002947954557074407474) (lf 14295441557)) (node (lf 94905178124558541550665770) (lf 981868287690899480) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555767837) (lf 860290892316508172) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712130805) (lf 7748299120674179547148) (lf 16712130805) (lf 16712130805))) (node (node (lf 103914386186389) (lf 981891931620196380) (lf 8560280153176907939914) (lf 103914386186389)) (node (lf 5839052807) (lf 113261375242286) (lf 5839052807) (lf 5839052807)) (node (lf 827429) (lf 936838888822538276) (lf 827429) (lf 827429)) (node (lf 1007711) (lf 8117306064141126238228) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 891802890870915108) (lf 2483134469)) (node (lf 56628540203047) (lf 1135020368882270286) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436448785) (lf 837769591349788726) (lf 5436448785) (lf 5436448785)) (node (lf 16175194343) (lf 1044932977064927282) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301985295) (lf 3490127) (lf 103358120001584) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 131948912148496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430134423) (lf 131948912312396) (lf 14430134423) (lf 14430134423)) (node (lf 13724936103172250566740) (lf 1062972121162809418) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429659287) (lf 3539325) (lf 1044943972181000248) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 9298275989428408090648) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763703452) (lf 1062954524816015372) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599003) (lf 76969572433932) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117288054694580748428) (lf 13087801408) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829979623499) (lf 131953610063926) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577798375) (lf 105014500982822) (lf 16577798375) (lf 16577798375)) (node (lf 2023615) (lf 936830091722620948) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1237127) (lf 3309873) (lf 7674755351953225105444) (lf 1237127)) (node (lf 32438747488267) (lf 138551552344160) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618214931) (lf 9150539923744552026166) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129722499121) (lf 129755190755384) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812111379) (lf 3244381) (lf 1098981670956531760) (lf 1812111379)) (node (lf 134153036398740) (lf 8043483061248158040088) (lf 134153036398740) (lf 134153036398740)) (node (lf 16644735128) (lf 1117010363385905238) (lf 16644735128) (lf 16644735128)) (node (lf 16443547861) (lf 1099000918584492112) (lf 16443547861) (lf 16443547861))) (node (node (lf 1253525) (lf 117660831105040) (lf 1098999263142838328) (lf 1253525)) (node (lf 1135012671898730652) (lf 7084369465202851627036) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 843877) (lf 891794096455729172) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419804) (lf 990868890009927692) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319067) (lf 16107462768) (lf 1319067) (lf 1319067)) (node (lf 44535388921869) (lf 12885688384) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712016103) (lf 105014769352746) (lf 16712016103) (lf 16712016103)) (node (lf 17249050865) (lf 1044916484390191124) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 5033517067) (lf 3326265) (lf 945847186716229670) (lf 5033517067)) (node (lf 91277957943850287122169870) (lf 12214255632) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929188018558074372242) (lf 981890277923455040) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1085498367919587536) (lf 909835989198389318) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46731190542357) (lf 3211625) (lf 1062964968028782640) (lf 46731190542357)) (node (lf 1107989974220062870) (lf 138548666662936) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029675162) (lf 129755190755423) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781975) (lf 1098999263142862940) (lf 16577781975) (lf 16577781975))) (node (node (lf 8043618171440365453450) (lf 89620398833688) (lf 8707854098070271393852) (lf 8043618171440365453450)) (node (lf 96718788228421268019740704) (lf 1116978477548535836) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990891) (lf 1062954525352886292) (lf 1990891) (lf 1990891)) (node (lf 141304224522429) (lf 9002920912068589207564) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2214830097) (lf 927848737836482614) (lf 2214830097) (lf 2214830097)) (node (lf 44535523139655) (lf 136353267253326) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726059) (lf 1098971775352168490) (lf 15906726059) (lf 15906726059)) (node (lf 3244301) (lf 8117477200926966628372) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 8707628904894762926116) (lf 1138823)) (node (lf 1400995) (lf 113262784528460) (lf 1400995) (lf 1400995)) (node (lf 1712209) (lf 8855256906177794457646) (lf 1712209) (lf 1712209)) (node (lf 1135039063399416036) (lf 134148203995184) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771370446980) (lf 3293511) (lf 7674755355251759988778) (lf 85771370446980)) (node (lf 11289668611578869858322) (lf 864793387331960848) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16443482325) (lf 981901273039798348) (lf 16443482325) (lf 16443482325)) (node (lf 16309182643) (lf 1099000917913403462) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822122132367603810436) (lf 3375481) (lf 9003074055346641010738) (lf 7822122132367603810436)) (node (lf 103916399648939) (lf 7822347312344609701912) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718556749) (lf 909832137485139980) (lf 68725718556749) (lf 68725718556749)) (node (lf 16712114409) (lf 738667308461096972) (lf 16712114409) (lf 16712114409))) (node (node (lf 121508719730843) (lf 1116999920441557020) (lf 9003074068540780544074) (lf 121508719730843)) (node (lf 127007486173319) (lf 11677728814) (lf 127007486173319) (lf 127007486173319)) (node (lf 16443613413) (lf 990896932388569124) (lf 16443613413) (lf 16443613413)) (node (lf 115457138689183988937637950) (lf 747678905225494548) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 303109) (lf 3309863) (lf 1044925280483213348) (lf 303109)) (node (lf 12282355879) (lf 1080981571400237142) (lf 12282355879) (lf 12282355879)) (node (lf 7584096337) (lf 9297996782744185028662) (lf 7584096337) (lf 7584096337)) (node (lf 16040943791) (lf 105015977410616) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 3277139) (lf 115454224302128) (lf 13892706439)) (node (lf 12013838485) (lf 113256140750864) (lf 12013838485) (lf 12013838485)) (node (lf 135804116164807) (lf 7896161339924160348238) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576213) (lf 945870277333106768) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642887) (lf 3506559) (lf 1062960569982206008) (lf 14429642887)) (node (lf 68723570860061) (lf 105563585773596) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 1098955282677751820) (lf 794719) (lf 794719)) (node (lf 16846250203) (lf 936825693676109836) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414157133615890572) (lf 13825761358) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175328519691929477130) (lf 12482871354) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16040911015) (lf 936853736994242598) (lf 16040911015) (lf 16040911015)) (node (lf 2105473) (lf 1062930883168043028) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3227955) (lf 9002920925262728740900) (lf 13355835527)) (node (lf 102816082649227) (lf 702645106632753168) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668838203410) (lf 1116992771199860790) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 111225898279995991998988336) (lf 1004411581171810364) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10403094675) (lf 3408225) (lf 1044943972181000240) (lf 10403094675)) (node (lf 31339772698647) (lf 95667712540696) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357961242) (lf 1135026961187078234) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147495) (lf 1044950569250971730) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107144219) (lf 131954482479120) (lf 7674737350748855124028) (lf 6107144219)) (node (lf 516151) (lf 9150404801462079504412) (lf 516151) (lf 516151)) (node (lf 942183) (lf 1004413777510744084) (lf 942183) (lf 942183)) (node (lf 114852675792886373586534460) (lf 7453331359479384997900) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826977) (lf 16644595832) (lf 1826977) (lf 1826977)) (node (lf 59929625469003) (lf 13825065036) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712081641) (lf 891817740988891178) (lf 16712081641) (lf 16712081641)) (node (lf 17248952513) (lf 7453331363877431509012) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13624254603) (lf 3522875) (lf 7674755353052736733222) (lf 13624254603)) (node (lf 131403384971431) (lf 13825064976) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820755) (lf 954868680561950784) (lf 6241820755) (lf 6241820755)) (node (lf 1990771) (lf 936857580520210502) (lf 1990771) (lf 1990771))) (node (node (lf 10182981044251920580612) (lf 3309933) (lf 1098999263142838320) (lf 10182981044251920580612)) (node (lf 66524279136281) (lf 819738700165857304) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555817045) (lf 860277698176778252) (lf 53332555817045) (lf 53332555817045)) (node (lf 2039929) (lf 1099005865245966440) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477269) (lf 1116999920173121560) (lf 7674755370644922777670) (lf 33537319477269)) (node (lf 1153027620231151776) (lf 954848889352650780) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990819) (lf 1098959680724262932) (lf 1990819) (lf 1990819)) (node (lf 139104127525053) (lf 8707800028486463782924) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4362346521) (lf 1080971125167358006) (lf 4362346521) (lf 4362346521)) (node (lf 100949364644900102929465358) (lf 131955623329876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 103360468844592) (lf 16846250155) (lf 16846250155)) (node (lf 3440913) (lf 8117504222524730900500) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 936838887815643172) (lf 1204363)) (node (lf 160535408844834) (lf 131952334995532) (lf 160535408844834) (lf 160535408844834)) (node (lf 6510223439) (lf 9150449847353957941294) (lf 6510223439) (lf 6510223439)) (node (lf 138554573168868) (lf 1004411580500721714) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 85771370446980) (lf 3457353) (lf 8707800044979138199594) (lf 85771370446980)) (node (lf 12550856883) (lf 105559559241744) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653364884) (lf 1135023662652096588) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727597867109) (lf 945866978798223434) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691192343) (lf 3506553) (lf 945859281344233528) (lf 3691192343)) (node (lf 138001394393259) (lf 9150539907251877609496) (lf 138001394393259) (lf 138001394393259)) (node (lf 105181121531399715726983244) (lf 1004417075508805644) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389615731) (lf 7748371178268217606156) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914654638221) (lf 13087653934) (lf 8707854109065387671632) (lf 103914654638221)) (node (lf 1035945575395639430) (lf 102266795671606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1062939679261188132) (lf 1892455) (lf 1892455)) (node (lf 2105567) (lf 765693303735009300) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000375941) (lf 3309867) (lf 7674692301558441803812) (lf 10000375941)) (node (lf 15503646887) (lf 119859854442586) (lf 15503646887) (lf 15503646887)) (node (lf 16107839694) (lf 8855301946572114755638) (lf 16107839694) (lf 16107839694)) (node (lf 8855513644349823500462) (lf 114362027737144) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 26940249612301) (lf 3408215) (lf 134148203675696) (lf 26940249612301)) (node (lf 16443220133) (lf 119853210615824) (lf 16443220133) (lf 16443220133)) (node (lf 14430150809) (lf 1135020364117311566) (lf 14430150809) (lf 14430150809)) (node (lf 139104933028053) (lf 1004423677142073424) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1261025489527685140) (lf 286736) (lf 1062963868517138488) (lf 1261025489527685140)) (node (lf 139101174472891) (lf 117658213859356) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827035) (lf 860280997248581652) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 1098955282677366796) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 14228676692) (lf 221207) (lf 221207)) (node (lf 129206509461643) (lf 131953878499386) (lf 129206509461643) (lf 129206509461643)) (node (lf 9076870068535266164902) (lf 990896932522786854) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658067521) (lf 8117369114535909539860) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1253511) (lf 3359031) (lf 9002947946860493013028) (lf 1253511)) (node (lf 1053937981793255562) (lf 83569326358544) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605361361107) (lf 864793389479493690) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192107217) (lf 945860937725395004) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161207443) (lf 3514795) (lf 1062960569982206000) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 10201169944) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439131) (lf 105014501302310) (lf 121510733439131) (lf 121510733439131)) (node (lf 7986798647) (lf 1098993770618060882) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361547) (lf 10200834072) (lf 8560199080687033729084) (lf 10537361547)) (node (lf 1564855) (lf 864776896805077020) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 945860935041040404) (lf 1925349) (lf 1925349)) (node (lf 139105067180253) (lf 8707709956493916209164) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1826971) (lf 878304193596047406) (lf 1826971) (lf 1826971)) (node (lf 7315529805) (lf 786508) (lf 7315529805) (lf 7315529805)) (node (lf 7315742795) (lf 1004417077522071594) (lf 7315742795) (lf 7315742795)) (node (lf 3195139) (lf 8560136008302017871892) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13624369291) (lf 3408193) (lf 9002956955159259398182) (lf 13624369291)) (node (lf 1071961176664260774) (lf 786448) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933397) (lf 963875879816708160) (lf 5704933397) (lf 5704933397)) (node (lf 7986896979) (lf 1004418178912763974) (lf 7986896979) (lf 7986896979))) (node (node (lf 10268876947) (lf 3441009) (lf 1098976173398360114) (lf 10268876947)) (node (lf 1405189058262908952) (lf 9297978751853001097240) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 51133398294605) (lf 860280996711710732) (lf 51133398294605) (lf 51133398294605)) (node (lf 66528306077753) (lf 1099008064269221996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51131384569877) (lf 878297595318222876) (lf 9002947965552190685254) (lf 51131384569877)) (node (lf 1728707) (lf 963856088607408156) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 90166329212964) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513899808129212) (lf 8707854071681992327180) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6510092321) (lf 963877535123947578) (lf 6510092321) (lf 6510092321)) (node (lf 114912858300559) (lf 131955757547606) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930667) (lf 111057050353712) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178773) (lf 8117513229723985657876) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p39268 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x105212dc21704b5097e10b825e84bb085c12e44eb8a7e13aa1e4c37d07910f0e1be83c287830df41e0440f8a86103a206c5430819104e2a1841285d70d7c17542ef86be0bba178c35f05e111ae1bf846a865f0d74197432986ba0ca2193c35d064d090610a824084c3085c13051c180f24702239c37f08e511b61bf846c873f0dec1cf44bb8a8212ea174c35f05d10bb61af82ec855f08641574263842e098a1cec37b07390e661bd839887370dec1cd43c586fa0f121e3c37d078d11c61bf847086e70d6c1b9437186b60dc2279c53f09e513be29f84ee89db14fc27644f18a7e13c294ac37f25294a0e10b92828697080c1a5520986be482296dc29b24ba03e296cc14125af2364406c91d1019231643188df1189218648e8860a5ab18cc336507f911e24427cdcf9b20fd4b4e1018376a5a308141bb52cf900e2442966c5bb0b661c6a965c6110c2615e2964c16b23c94b1e05a80b100514b161af86e9025a0bb2961c5370f961522960cfb3219205ec79c52bf8f96143c07792a5249a4ae295dc33325754af639785270ef911be1bf846e9f3711f42448f9aa577143c95052b983e20ccc95bc15503094ad60f988e1030a206e443881aa54307fc95052b382b21ca422684d6a5631cc4194454d8a6e1532957c54109894ab6317862d0af14aae1af812d05d14aa638092a791b2246e48e891aa54b14dc0f9850f0a913dbe1e983e91edd469e803847f234d11be34b846ea5474a745a3507f9f3a11fc83f516b9fc611fc8b550f19f7211fc878446f81ca11ba950c5370f96152491a836ca53f0df42fc8578a53b2f4c1998bc086570d7419548418bc201a42ad825311da21ec420529b81b611c294cc54109914a5e157802904ae05a419652958a7e150423552938b7616dc3da429b84220a6a948c37f01b611ba947c47f22cd4a36398832aa45b1f3c916528b86fe11ba944c37b0b620e721bac35b040a0d241ba5287814e09c2196c35d06594a161ae873106594a0e2fc808104c10a0e1b08282a5030d6c101837084a3083c0348250a4ff09fc93ec63b0c6e15e293dc20f00d2095293cd27924f60f4c7bf527b87a249e67b683e51ed149de0189272a4eb083c0378254a4e7161c1c1483987d2161c2f0820f00d200c412a88390705223e469888ea4e3034c019848123f622de40280f6900f234c4034223841622dc47d882d044549be448880990f6202239ec55f0ac21cf2936c43d03fa49ae05387f991b6240c3fc80c8a4d3189c1ac828b014e09ba1a5c34b24cf1f441bb52658f7e0daa931c5370f8e10f42a552618b0a1d24306525f8bc2083c034822504a623bc413525d90a61ffa92dd24b0f9a1ed21d0c37b0a8615041d0525980de094a429c92310a5495e5ef8605181549562c3858b2349494e072847285bf0d5c16f523386a648ca928c0770785493e2a0861f005205740f448439266210a926c8d7102b24ac40a524b8e5a1cac2bc52499672028627e8bdc813b027400780a0a48f01dc1e25245a1d20f4c86c5243a4860f541e98f76a48746241f48f6686f30d6c1bc524182ae1362208c5430172104291fc077078d48f6399845f09dd48ee1f283e71eed467e7b983e9233d48e62c885ed0c3148de29b81ff2466152c91ac88311bb237c46e523383fe0dba918c72902b20c42917c35d0e7248b631687b4836f14fc1ae873b0f6906d60da81cf036d485e2ad92170c1948ae24480d101f148a63198670a44f1cc43da52258356027a911c7cf0ef1488647a882aa43f22f4499880aa43b1ddc30d521b8eee0d3a90cc5630aba0e7290bc8f31246238a90ac747090e1ab2112c20b005e0892909c5df0c1148462f086088333025c0c6819903d1483e306920d911623d648a88f4a417067c04b52078e921ab241cd20710714826379813905d92286450920792462222902c6410885480e4508923104d48062c5803509120e0a8ffc6630cba1ed28fec48101a603e28fdc58d044947e60f981cd0a92207449988d4900b20b4389c8fb10091c3638687130f6947de09086d923eb050c8f9c70923e3203c46f891ea3df18c433851ed83a6074414187ab05dd47ae3198282a3d30d5c08f86db05c21c248f3c85f1266245a8f2c72f09dd478e03a8096a3c3176433ac7110e321ed2307c37d23c1182e30785510c1519be337879d0ce947862fc80810789477e15f82b11f81477639c8328a3b7214c4918908882318f4208428186c20a023c1c5430c7a10523c0c7810f321e0a8ecc5430821225e41b88d3112d224e49188a08fbb1f7444948ef924620e2437c12f03d11fae3f5886e8fcb1f9445b47e18fc223ba42cc7e510b122563f08894906b20d44928854a3af18348eac8a1124623ca8e9c925106909f61b0827ca3a320d4492883a9067248c41951cf90ae20f648a883ca39b236c8e5c9030ff1187e09981370051186e30f855f0c35472609a8131005104ae095812900510dde1ad8376a38f1cbc0b184eea38b029c14380c8a38721c4499892686db0d4c1b651c1842a09d412d51518ca2193c8a8513587ce0f5489a51bf8f3e1e741bd837d082946f61ea83e9226d46ee0e981db036546e62418477229108861058220a36f1e843cc8161065546ce8d991b5885a10dc2108c90a3672adc6578439155d2ade215842f08322ada8d8c05500b207a28d7c1ff06d5) (q (ReplayFast.packedGroup 6 0xb7a9aac41125064bb2455d35511554f1e0b381e8a78b1e643ce84f12787076c8ec53c186f24efe3cd879d27714cbe0aa8725265e061a408c80d10214ef61aa88710fd20c4408c829305d94eee0ed84f0a76f08dc13f827d0f564eda9dcc23705064ede0f082eea5db02e497653b58fea224241fc7e7107d4d0e9a1836ea7170d749c553b3807649c401453b1a5c24b7a9d7c80d11020dba9d6c05b096616e41cf530f83fe4c3a9d5c16d06554ea646088d8a74f232c46b53a586da061c40c8882a483181492053a3a6764e8645e87e391aa1532348c6910de9047608e811b053621643f1539d82aa4e729cfc15d02be00a29cec33726d14e6e24584cea733047c0a1539782c24a120a2c54d25ae05129cac0930c1a23e63fa88f8a7273ce41e88f34a7231bac3da538f875a4e3631583f6a7171cd419593898d221ed29c3c203270b1f5c1bb53838fc220a29c0c79d05054dfe0188092a6fb014c031537b87ce0f5486d53798e720cb2920c0a70c4e49029bbc3390f7e0db29bac1ef26da4dce19b9334a6e3472c46d8546a6df029c14380c6a6db14543de854aa4db0a2c936536b8f4a0cb29b4c72506254d9e2f7825ca6cb07fc3e5854c90df150443753618f7e4d829b1c7d70ce54d861b6935f8eaa4d76476887e913f227c46d535b820e03f40145359846e0bbc0f091eaa6af21ec4745355918212a29a9c1fd26a3153496b8142a69f09f4141863704c11fde40687f6a69b061c9a5c81511ae151a9a4c0cb268f47342a644d98e520eb426c534586d64d0e97c8142a6834724177533f815e0fe299ec73b09e54cee1c393398dc24cde09384a8a66b1c940aa83550a2a1ef40f9853711aa235c438881511da0c4c1888185030e1d543a9920b00d2178433e80d10116182447988ef10a62094129829b0dbe18a44735333825a0bb2985c62526154cc614380a706da4c5406342ad8e6a0594156832ea65f1d5440dc81b125d4cb609682eea6574b8c2a5532982c613c2993c5bd073d4c9639184d8a647162496e9321a442183298fc201021606ba97dd2fb0cad4c760b6873b09e1196e07781848cab196c3c38654a6374c4c98cc88311ba153298bc7c906d94c563fd8882a6271f2c1b65311a49a061a987c7cb06da4c3691a854aa61702a41fb530987c23ce2983c039260b01dc04f5303830e49342a553018e5e13c297fc625070e0fe2483c885120d4bf60e2813ea5f74bcc2a652f9901e220a97bc38707514bd60ab8723089a135a979c8dd12094bc63fe80c8a5df18cc14052ed8c7a0a02138c62b04e14bae30e866ca5d3472c40b52e78fca2232972c72309ad4b8e3aa92e191da235a959c7f924c54a5e44188dd25854a1e05380c8a4ff1fa446a527784060de2938c04d009e07a2932c20506f149660e688e8a483031c32b87fd8ffa241a91dc6310cd548de05480c8a45b1ef4915c51525bd4856319827e90ef21dc470520b8ea616143aa51fb84324a5a0ccc03f033121061078840a3f314dc8fc51ed86c249fa2a4c7c30a9147a62c29214a3bf163490351c586a648da8d7c2f723d1467e91d919e926f14e4959493587d249da499c72d245924c61ac928692570d4c9324929841649c2492c5e724b1248e29c9240923b07548f64915806647ea487c58d0441240e01c920a920300d491548df8b060882469c2bd23bd0a5e1088296843b082c10e436f86a60dba137c35904dd0956107825484a7083c12948af83f647122a5c5370a950b861ab82e0846b083411a4231841a08c2119c20d046509c61ac827084db0d6413642e386ae0b8a16ec35705b90c3e1aa830e84e70d64139421f8416087a14ec21105390a661088298910f0d4c8d7436b86a60daa26cc53909b10fde29e83f6903b221c40e4885910e221243bc88710ed219644388648ffb221c3fe41cd91be073240cc8df103121ee46f88ae8ff7237c3fd480f91be203a0adc87b02b5002e43d800a90a321ec428483190f620c23fac87b0fe9217643d885c8fcf234c3f347f391a61fca45cc8d3117123ee4818900915b240c456489f9206227a423c903108d230648e88c0913b247444e48ed925624a2465c92b119521ce495887291cf24cc47347e992661fa2464c933119122f649988bc915324cc4544871926621c242fc93310bd23ae47d890e91a323ec468487991f621e2435c8fb10d5233e48a88ce91472454451484d922a21323f7c9150fdd21a64928868909724944254825924620923edc9230fb522c649188b08f2f24d43cb48e9926e1e5a473c9310f2d156e474855a91cb239c2ad48e391ca156a412c8e30ab5208e476855a904323ac2ad41cd9046073240fc8210399207641281cc9023207c0e647e9903a07320adc81102b5002e3f4800a8fcf1f9c00547e38fc6002a3efc7df00151f6e3ed800a862b0d5418a431186aa0c42189c3550625135e29c84d6894f14ec25344a98a7612a21fcc53d07f14b7e29b85488a8b14dc2a245478a6e151a964c53f25914b0e0ff92c2a5630d7495851e58a7e479294fc217253d4a361ae928ca5370dfc94d526383fa498a919c7cb246549d62f39274a4a30df492852538d2e494a91fc37d247d4b762c48224a433014c90c523186aa48c2923c37d248d48f629f923ca3d70d848f551dd86ba47728e3c527238d09fe1b0827e850b0d8414244158a86) (ReplayFast.packedGroup 6 0xd7c1ad8b051b5a36fc24386ad28fe2e826d6cb05287635e43148033044220b4475882f100e515c244948d0d592c1633e8b051b595236314948b06be0d6ca3f8c38a917034c0688dbd291236b2a3fd43b1af200cc2e086ab01ee1ee48d754578d3650ec6bc86290066088441688eb01d20b2c58294891b7a1204356873f28fe515c67d548986ba0d7ca42c0e50d2e0abaa3fc3e91b8e16441f083d51b6e36d4332946b8bda1852a2bd43b0d3618a407482cb160a0b3c6bc8033044220b4475835d06b606ac24486ad28431cfc1a74b0586ba0d7c33b867b055e03946de46299a7a2c146e3943b1af2515c1608dcb0b1a5084314946b19f550861608dcb06ba0d6c39f8747069e06a46df46299a7a2c146e3946928ae0acc6d682c11b9619f4a1d8d790b1a36bc1988cdf0f520d743d0835106be0d841ad8085034a520c1a78da90e7e1de427a8b8b176a2e8459b830d06160b540c488130c521a9c37ec9131062087a314c58d04161bf4473821f0c525082582d48928ae0acc6d682c11b9619f4a1d8d790b1a088441688eb160a1aac353873f28ae0b046e5835d06b60d3c0d4947e960b5224a2b82c11b960d6c58286a117aa1ddca3fc4831b7d2c161608dcb1b5e50ec6bc858d044220b447582b31b5a19f41ae835b0d5a1cfc5828115069d2c161af835b18760bdc0a78b04a8af50ec6bc835d06be36c4a2b8dad057603646d78dcb055e163433b94872912088441688eb28fe52143555489a87600dc6bc548786ba0d7c06c82af0d2e36f415d847d1b9552163a58dbf06ba0d7c1ad86a10932316c61d833705ee2d740848b04a8ff0d741af80d9055e1a5c6de8677287635e415d8dcb0b1a11f4356546ba8d250ec6bc92dd07d24c82a34c5e128d636a2a2bd43b1af2515c6e385891b62087c41388ef28fe36aca2b8dc71b6250ec6bc835d06c20d6c67d802f28d22e2c5da8da9290e51ac1459484a8af36c41ae835b176a51eca2b5487a87635e42c492dd28d620bc41587f311ea0fa404a83370c195216a1d8d7925ba20ac47a858907d21822a3fc35d06b62ed4a419456a87709246d7943b28fe0afca40d4811b6151fea1d8dc31b5e1e843d78dcb0e361bfc1b08dab28df2e6c1438a82a87750eca42947f290636a46d7835d0f420d7c3d7835b176a2e8417b8bd30e360ae415f946f1b5950ee6d58dc328fe01043d987a106c20d6c02f8b8b14e60a2c5e8809d01362f1403b83a5070236d46d98bc907a212fc6df839f0a52159ca1d548586b62b72a41c35d06c2519aa3fd47f290a521c67d82bd1a7a00b415f8dcb056236b46d79483091251daa43c2bf1b9636bc1ad8bd30dfe09246e15485a8fe0afc3d087af04921c6aa41c2bf0b16372aa3fccfb1b5e0d740ea81dd06be0d6c6d8947f058634f40d6817b16662cd459b82f5066a4a8c3608b48a8ff33ec6d88daf03aa07741ad947f1a7a06b40bd8b3729030d946d5547f9b9636bc3d087af0492370c38d86ff06ba0d6c951947f02122bb2a3fc35f06b651f65e982f3176151ee1ae836126cd51e63a48c0ea8ef19f406894750536216c4298807121203dc17c86aaa8eb0bd4179947381ee4b3c35554718afa192c304546f860a36c2a36c069012551ae1ae83610bb6177c13180811b6951a6182927b8bc249eaa33c07504b5519601980f728c72014110546189564a42a2fc4ab28bb16c41cf545b8d0a035422a545984421aac475882ca8af0c146d454558cfa1aaaa29c68b25354f8631393e0a8a30d5439288e6a89f085c10a827ea89b119c25d544b8fae4992a24c7d3288f175c33653898d2a4e223aac7250ea90aa615480e70d160b2aa22c0330439510e313843b05161962a20c5ef0c294e36057938ca87f1f942ad53d98f361eac33648c38db2048425448ad83fa02a49ec854c8f0f02a446188bd115a23541fc8787285950f61028370a87715742e692eaa87305b439d84eea7ab1ef49ea543783f210e40a25315a62a0dbaa1ac15528671c9418854318f9650b2a17c1ef11aa236c3f491cb02e6030aa16c1fd08721532a15c6e1024e0b82a14c337177d509e28a8186a84b048436c84a6a65f1474997542382ca0982a10c8311045507e3ea8378a65f0cdc9974cab89f632aaa0ec54d282a219643288e0a837472401482a105d9506619e934e902f23ec40b5257a4ae301aa0bc5090a063322988d31125bd500e17b9402a82b0bdc08f86db05c1504e27d85151681504609c84ba95ab13ec56a540f83f2050aa06c6d90e09502e08f81211751500e08f9402a32349e41ea83e92321037e07180df03d1502622d84cca4934924288851309f22e0aa03c1150359501628885130a162deaa01c7c326a307e49a854018f3a0de29ffc00d27fb005c04f53fb82c20d040d653f986ba05840f453f782c20cb2597cb2f09f62c9a9fac23705094fce31e80b908254f2609393c8a7e301d49f7c5ef04bd4e5e1a29396a62707fc989524183de1eec0459240a7db022c0f7843326da4734063534783fa4d1c06453eb8072025a9f4c537024249fc2a653e788864f3631e93cca7cb09f40f082f0a7c717dc13053e18516195a9efc80f10c54f7601d8062a7b749c403153d987ee4f5e45688daa7ab4b7c9708752a7a711cc24f532b8f7a4caa9e8d2c705054f3e1bf837d09d94f3605c8282a79705840d853c98dc2))) (q (ReplayFast.packedGroup 6 0x11fc24484851b2636946cb868b2707165c3b886d09dab23ac3554e8780a2090473dc5670c39395639f87730ee23954740817f06ca0cea70ec68b01b612549454dd7a7061722300d4871b52180433e8e871c3a361c6d48e8d295652b4a5885e12902375a70ec3a51d0d1806a4386011b363bc4716803729123b5433d847d044220bc416888f11d649cc49a91df07ca0f4c6948e671dc63a9401c8077244918066d483a51b0e3874746820b006e522473d867b08fa0884413882f105a223c47592730d5a48143008824a90f521ca5b8da90f661e841ad83a51c3a3a4c746866d1bf238e415a864b1caa0d945e854b786ba0d7c6cd8ef71de238b401b94890d1a0abc15d8ed50022033400f8d6908fe08844178807111e03e449a8171013234a2a43d4871d0d52d603a82629d87003404d4e878f661e843368da91d0e0e8c76154a980d2023a761c4491d85521ea548da9290e0e9474654879b5252aca589481290e17841d28dd6a90f52b433b8685290d52c66d483a51cdd521e01b92051b520d7c1b0805104821574110882b105223d43f09487296152ce1d28df8a963172430383a50dee1cfc7498e7b091a1b42a56c037240a08449fe8822a40b0d7c1b0859f240952ae2ef83d3006e36a4110882b11ea1824a43c3a5290d52a66d494a7874a361aa43c64b1bf152061ae8361287717e40408262a7fb20c446f520580a209026e5c5e707692c4e5898c7398e631226dfc567078936d62698b6898e70bcc17b8c729b6314f405781cc94b7296c17a8a5c9b5f0fb49024dab8d0a20923f3c7e7105d36a61af83611af316f402e82409a7b159c00b824099f717b491f4b05a7fa018a314cda91b7e2c1469e86291af20f9c1e88cfb1b6a00fc03b8dab013206946d883651b5d35e66d48dbf160a34f43148d79090652026bcd43b1af2370e01b858f1b7b0e0c6dbc8911b6720c41104da9960a34f4314943b1af236a46db858f006e0884417888f290e0e0c1d383a31b8636cc2d88053073e12ac6d58daf1b7a0d9423e8db10582372aa43cda91b6e2c1469e83e1079633ec6da9457807e4c160d393049b5b209c417882b11261fcc47a83b5011e10a43044da9960a34f4a1d8d7903c61ebc6d68dc30b1e00dc110882f111e515c24c94870706053c26384bb291252a46d454879b5a370c5828d3d2876515c24c94872956036ca5694a7007652be0a7811703520b1aa56cb051a7a36b46e19457093252ac3d981e72536136c20a8440a957078c3d78dbd097611f426287171b9536a65828d3d09324a6c6d484db1b6952a65828d3d287635e401b858f0442126441688eb0f521ebc33b94a71b961a646d48db509b614ac296873f02121a9c37b84cea94f078c3d7868b0e2e12ec2625457960a34f4a538493287635e401b858f044220b44759461095619dc34584c5098e372c37b810928ad52066e582c1290236baa53cdad1b861ea40ee805325120fec6da84f3160a34f4a1d8d79093214b40b881a70b1e00dc67d822107aa5296035882f0fe6024aa50c109099d371e1fd860e9b5b50ec2e0824a9b532c1469e943b07a60f546e38cfb034e14cc3bb8771058d2c165828da91b59525626d923e9b532c146d49494a93312aca3fc053073d36a6a4c882711262c1423a80e928760d741b0847f1b7a1a2ca4482c50eea51fc6e183a51b6612ac235928b09a2136c00f80191b6a0e7c2b382631b520e04a4ec06f0bce0edaa45c06b0125316e25584c6960b522ca1d8d790066316c6df9499105e20b440388eb01ee52745828dcb294a36c43ba94a0a94b522ca4c943b1af200cc417880701f218a41998daf2916316c6df9499105a23aca1d8d79006620bc40380f7293a2c146e5862906ba0d7c17984971861528e008801f01312c163148b050d560be46d754a1a91650ec6bc803318b636fca4c882f100e03e40b8949f892e14caa4ed43b0b1e35e2a4dc777292706ac1a74c5ba87635e41058c5b1b96245462d8dcb160a50ec6bc858d291600cc417882d100e23aca495499a87651146bc4c5ba87635e4019858f18b6525e417822098b750ec6bc858f291600cc403888f01f20e0c0bf83e51b62371c3b98c5aa92b12146df549381f21ab439f8c5aa92306ac1ae835b28d31dd41a754578d4e508639f85329b5b12246e54cdf8ee60d3a63ec171284118a6314943b0495318619b8bb495e70d7c1b0835b18260bdc5794629a87635e42c7862898b705c41ae835b02fe0d3c6d84629a87635e4314803306b60884417882d10f236b46e5945718b65244630833b1b620d3459b4c6188ea50ec6bc8033044220ac47a817118c236c40bf8dbf0ee2371ca34860d07a611fc6da8dbd09b614b2630c7730eea371c6df94690a32183262dc807291650ec6bc80330416337c1ae835106be0d841ad80f701f207b46308c7d18b6306c61d86c102aa047c63d949328293186403943b1af200cca4580f901ee07b41058cdf06ba0d441af836106b61b1c3668c8918c2310c610941502aa047ca49c863039a02b405587e6a8af1cfca2b94918c5236b4a3f8dcaa91f1c5ca46c68b0da151fe23a85930e2e1b44345847f1b79515e6d68dcb287635e43148033044220bc4478807291603e4a2b849706b62f22a2bc629287635e40198dbf0a3a0e0a6d6d43b1af218a40198221105a23ac41788072916) (q (ReplayFast.packedGroup 6 0x366a6f0c47f1172223c22b92011bb313441e9923f1b15307e1338d7c9027204c15b833b2912180410682b1183e37646a38e431a1638dc244867b01a6520c7588dd3121224442f088b1104a223c22a859f0b5648042508e3907be0f4c1cc8e3f07f638f26eccc1f0562204c15c82b7067652246ec8cf31a96520c69f8af11a8137663d085fd0f521dec6ec8de101a619ec244803503aa077468781ad1d62242448888b1100e115c8fe84d102fe14c46924de186b6520c6f08dd51b9e1d241b28bd49bc3034c33d8489006a18041b0835b1bc237d41338e6d28ea2e2a736c35f06c22e1a6f0c5e10e923ac45788911121a223c47a92010c0e0f7c32084491c0537666908e5f2906381c5788de0983f0ac415c8d351cda394ca418dd91bd9204e15c80d9183e204a6eccaf11c29307e60f8d2f1c9e0ac473594831bd62bc47094c1f8676307c6ec8d0a9def20cc1194dd98562343ca3d8cff15e2340a60fd47b0d3652241ae87a10f5e0d6c15b82b1183e34fc6f08dd31baa00d46ec91fd04921c6c6f286ff25393766069867b09121ffc389880711622234488845724021aac35684d10dfe1cfc67d8de50c36376433283cb1bb5307e34d860106ba0d841ad8c1f1a8e38dc2448df304ce2e445c58b89093e0cd41998b9d0a522cc260fcef71bea1804133869b0f421ebc1b0835b04921c6c73386ff28de307a77bc69b06ba1e843d7835b15e235047038035091219ec06982490e36383c37f929d0d564b3c07c4af18c020d841ad8af08677162c06c948906ba0d7c2c388130d1a0abc15c82bb019a364c19d8d38902718041b0835b1b4a3bfc158947b1cda394c70a8af11bd90cee23f80350b02161c2bd85530c0208341ae835f0d1a0abc00c82b5057236146cd8cf71b42538c6bd833b0ffe22c422a84570942134467d8d8b00de1f6c025945d1b0d0cee07c817f23be365a06cc58f29120d741af94e701b200dc19d8d2119e6034c23f881329ea34d2409c0d929ce0cec67994891a4211fc069803706ba0d7c1ad867b04423bdc417882d100e23ac07b80f90d561ab40f688128677532c19d54f58d1a0abc0088019044220bc40380f729e304ec0314edf88fe1c5c76f54cba9e211fc24494cb29e7007c008809aa9e300dc110882f100e02740b880fb027600e403194ed802e026aa75c13b02e22c1601c8b0490f30e0c9068608867735a46a3821b29d60b3c01b8221105a21e41ae835f0d1a0abc008801f0e2e352c6a083650b2602640ea81dd02e206c419d84970e7e1b42a75d489056a357c6ba847d1a8218041b09483013a34fc0d58267093e2e42409c2f705f2204c19b8c2ca60b15bc2b087770c39204e34d948905260d741af835b05ee0be46168c3b02aa127c27a8187102621c418894350cf21ab2903c6f70999477e3b88717092e1b42743c5911d0d3bde110867b0902034c413882f105a22c440388eb08aa47f407b86ab0d5a07b43dc91f69d6312046d9c67b240d0366a7380d895e3099c1b28b8a81b300dc06c86299b66244a06cc2b3297a15842b786770576522406c8d211a6a343c23e86ad23be1cfc30e8d2e81b30acca5e85610ade19dc2b480d905765224149803f29d63ac437b94b50c521ab45788dd50e9653b46f14af18dee00dc2b085690c020d7c1b08ef71cce38dc110882b029e21342ec86411bea099ca7782f505f22bc277bc6770d5a00fc01b8601041a243c3a5882711de3bdc1338af3124a39149828e3c95e718041b0835b06ca099c579810f18353bde01f94ed1c1518a601b86011dee18a47368ded044220ac42685d90c8238541b294ef84ce0a3aa5ac35d06c252d2758d48905760364a758037297a15bc33b87a903ba0884417888f07061aaca7784ef1dda48fc1e88eb0a9df00fca76c1a70932053c08b54eb807e11d4a758edf08ee52ac77654eb88ea00fc23e848329563b42a74c6ff0d55539e10d94e58b821804115824aa9c70d741b085ef2969538626983b6a9bf488430454dd99fe520468b54db80a252e2a6cc8930769535e1458608a9ab034c07b54d385e629ba314ce5305763862300c629048e1802a68c56f04c5533e38b85d8a99b125c26754cb86ba0d7ca4482af0d1a3b7aa64c2c50596523e2c98775291d531e06880d31b0252246c954c58dee1aaaa53c5ed240b164433286189d2719942244e878cca1762300c6290486180272ac2f71b530be45d04d3d86ba0d7c1b0825d1a7a096a300c6010b02163c6cd46018c521804a538da9006e0884417835f06c20144120855d0ace15a4707888f1c9200dc1ad861d1caa1b343b98e6706ca2f241c08bc49cab3bdc7498777069a3b8c241838307ce02746944da98c5218043d087af1b521c6c2cb86c11d0d37e62b386149b5318a46fc8601294e00dc11088290fc236a41af8361240a0144120855d0ace39542e486ff074a38e2749c2cf297a0b1a72ac6410c3137e631494a70c0236a41af8361006e0e94749859700a237e41208e39044215a4417882d111e21e4a6286d11caa52e46a654c58f52077423a848d092e0e0c2778e8107ce0f446898cfb1cdd3a1e1af83611d0d530e2cb86d10ade1852a60c55d297f159c30c54bd86ba0d7ca5dc0d9055d52e601d94b7829e018a8f8d1f10281529e6d494a71b3552c6146828b183552b62f69246a957053c0d38116a90f) (ReplayFast.packedGroup 6 0x35143008c3105a6351a42bc58f006e18041ae835b10ae30540688c3105a6393c3b9834f02e206ac07c8e450e260f44446838298630d7c5d34c158b1e00dc1ae835b1c661dcc1a781ab1c560f446de48578b1e00dc42b433b982a163c01b8e211aa60344110833b105d30566188af91c6618041af83611c26099c60a8c4385a6393a620d46301f12be63b98af8985f03546174c378b1e087a618c58f006e0884417888f07060f94618860106be0d847158e4505a6305461ac2671c1530c60d587750a6530be3428456985b36c44744c1f860a537467f80d106be0d841ad817f066e0ccc692822f1a5e1dc46218c21052a08b2117c3d30bbe1832116c601041a0d741b0822f045a208c3ed85db00ca098a60dc0d90589306641f92749697002414e4af98b2e2a3e2f6861c91ef099c6a0485784420f4c417888f070520de442892090430a7442e882290031f141b7455b86722f0a036c0d90ab6360a023c3e524e5002e106806d008e002a2adccf70ab6200442b835d06b620dc69c8485104120de1ae835b034a0d3a400c83708ea360430082d306ba0d7c1ad8d85058a0b1c47b8d9306fe036c3458471151e20046bd4a8f807e1ea40ee8217290201d42788029034e017c08b48f78c020b4c34280d5053621544348d7d06ca0bf242bc8371b021804169835d06be0d6c42b8d85058a0b1c47b86c11b2630d462084770666365c0d38b5691ef36146c0835d06be0b1416386c1186a2a3c18294e31af5215e39f88571b260d3457c82c111ed2be641b84751b0218041698da50596162c33e86a7007e036c48981170fd604ec17f485788fa11dc6d287751b2d20de37b88f7007e20dc23a8d810c020b4c42b8da508fa120c6c98d9701b652aa42bcda108ea2a3c6c9868501aa11dc14d8d9710ae069c47a8af9058236145a583051af652d45a6c55f0ade1b425a5c35d06be0d6c6168c3706722d3257cc5870e7e520c6bd85e107021832547cda108ea1ea43d081dd01b61a2c2388a8f1b2e13c4a408d7b15f20b043bf4af986ba0d7c1608d850e9a0c1461b4a8f8d16036c2388da1034e136c6c582c107a636141ae835f06b62d4461c8333185d23de23a8d3908fe12146c98d970c0208aca64824a906f1bdc23a8837290e34e241bcd8106ba0d6c41b8da50906365c0d3921b058d20dea718d7b0c020b4c1ae835f06b60b046c288019afa0c141b28c2c8ab7360430082d319ee1ea40ee855b0aa6161c2c58da11b4a23dc5478af31a7220dc4008d93093a03546cb84ef053633ec42d8d8b1172134c22b4af381a200d407b925d05352a3e30082d306be0d6c6d448f7a9c635ec1ae835b11ee0c146c28773069e0b040b88d3901a200d496d48f786ba0d7c61a86c71861156e6c0860105a633dc1ae835f06b6156c69c88f702762a3c61d8c3105f2313c57982c10d82361419a8c5095e7360430082d3007e3694163867d0d560694484811710a6033414d4a8f9b02156c69c88f709363694547848f1b252a3e33e860105a60d7c1ad80d50536216c42988b91212115c35686ab05f2045424c8b4f0a12365a47bcd390c020b4c1af814f15b120061ae835f06b6200241bc35d06be0d6c24a880198762be461882c1021236141998b528ab7360467b855b1b2620046c683a70746366c6c388138b625262400ccf70c020b4c01c8d7d0ab6364c01a80d106be105c40994f101ee1ffc400883310a621a414d82ff05f6155c33e87c506ca0d9c1188da52662123454748138072180401a8045002e014c6c385ab046a307c41b46a58d9a0d3a2adc03501a2180416986850536216c19dc80701f253ac07b40d9a91203644098cf71b260cec6d282bb056a34e46c18d8508fe520c6bd855b1afa18041ae836106b6099c1b28c1918362d2c19b86cd1841156e6c294831af607540ee81b11b0618041b0835b1afa099c1b2849718350cee06c881319ee0ceca418d7a86770364a4488131b2619ec19d8cf708fa1a94a5e8d3906ba0d7c1578011019a007c01a80270432156c47b8da119f6134422b88bb10122bca47bc0d92912204c6c9867b067633dc23e86a5297a34e41ae835f055e0044066801f1c721ab439f835b1d6247a447b455b9b2611f433d8e390d561bdc356824d0c0208343d487b303ba362c27985e71cda22342ad8e3d2402167c2d285fb0796366c7438d8c9cdb1cfc01a87130fca03e422b81710a1214c46cb4e3d8c020834446855b2402167c2d283d30af2366c2c88da09c7300d423e8911183f201c579c0f902e2027a352d4891b2611f433d856f296a35ec3528da115e638e435689091162115c268923f1b1601bc2f38c1e9c7315bc2b0873f0c3937863ed87fe95e71a946d094890012531c69c82b31b0636142b794b51af6364c23e867b1bc21aac5798d7c9bc3242401f94b51af61ea40ee8c1f0bce362c03b8cfb09de37660d38098983f23bca5a8d7b183e1802352c56f296a35eca448d9308fa19ec30085e10d4a0024a638d39056636143a486ad121223bc60fcc1f04a51a962b794b51af617842b085692912364c23e867b1bc234e41598d850e921ab4352890d117223d422b8dd924c137862b794891b2611f433d8de112221ab439f8e389bc319ec6f04e3986ba0d6c3a4874711ef3614410d4931b2d1a96300820d11ee244441086070d4a169432086f70bb2)))) (q (q (ReplayFast.packedGroup 6 0x2c942838b10960f0bb417782a3160308fc2bc4aff9dce2bfc5808b2d0a0a2c42580c4fb09f22c5257fcee70a7e2c945948511161d2bee773853f15f62bfc56acad516022c9428a8b28960313f42848b2c95ff15043668b0095f7393477387a703ca1e7c2a081d703be1eb457d8e6906ee06c408a82bb05da0cac57f8b018d82132257fc53f15fe2c1c580833516512bee0f287ad0a7e0d3415a834705da2bfc5928afb160e2ca417a850d164e1b1c58d4aff8a7e2bfc5968b0915fa140417a8b1d0d8e2caa57fc4fb09ee2c2c57f8b2105ea1b1c597520f8a7e150c92883c11dda34b42ed8ef50b0e2ad49078934994b150429f8ca109f63292998d26f01e52aa62a18aa91d8f11047634ab58a7e150c9288eed1a5a0fa477a4aa98a82150c9988abd1552106c55a53318a82150c998842708663232998c5410a8632ec20e8ca2a64f122423f8efb23d23b62990c7c7087a498c96dd2f30cb14a761338232a4bb23ac47852278ee214aa90dc5410a7e475a8f4c68b2529477e0d6852ca3af036c2364eff86fe494a776c53f0a863b7e2f683c09da314fc3bb852a9d0f014c1cd47578f7a1d5a736c1210f8a0be49a14e638e7605b41964e5f8bbe21e62c388789c874dec9c94e3d8d061c9414e4e398a221c1495392de9c4f0854109824a9c4301749934de38a6e14343508549254e1c126d7c34325192b565678ad515a136b63e792269b53012c1194da580d60f64a7045598ab2115a6cdc6810d0a0c4245cc06b0bbe36b242dcc2f1172216a6c3c7771b0d365e39784ea9b17134c64b4d878bde18726c2c5ef0c3135ee37785789adf17b41e24d698bf20f1a6b2c5df07b633cc6d786089abf133c6a287d30f69354e29581630a65353629585331a97058c2794d45899e1b9c2634d3f8f9a133a679c06b0bbe33ca690c20b117620c448a4299853208823efd1d30fbd344e250813b098d33ce1ed83b498a322ec61ac80901ed30c63d1879b18431b2c3bd4c1f8de6504260dc55f0aba0fec1ce8c15802e0f125d5c06b0bbe0f6c8eb83b4849f341c12782c11a1d0a668e98828849f00dc2c78221104e23bc429882f111e093c14c8cff29ba224c41986011a160b4c5d5829b0aae19dc34282351a42012ca308d129757085c3008009000e035411a8d210aaa167c2d2837f0d164a6c69484d10b260edc2bc83d30bde34ba14cc601060a1a9414c485789b64a6a14cc299052e156400482548d4b0b4c685424f88ea125424e83831a42349434280d507a20a7418294dc845b01b406c824f08ea00dc2c786a5059a08b46838cf31a1e03441108827105e20ac4188853100e23d407c817f183e349414e84910d0a3482116cbab0b1e00dc23a822d1a9608840688827105e22c4403888f01f20e0c23a848d092e397c60d8e62845b00dc2c78475044220bc4478383100e209c4778831175608b4a418d3f060a49d46a987a903ba123424b84ef19f6215a116c6cd10a611d41b0835b01a203e40bf8497091a3b44342829d05360c1419b83331bc608b46104bab8b1e00dc6a28e1b044220bc4038c3102fe30d257cc29d12020cdc35646a5849e01b406c82cb0b1e00dc60a858f006e11d461b882f111e0e0c35294911aca215c1e88af91aa51a9601b8c37105e201c1ae835b175630c40b886a4986b125c7154c3188ea03e4069848d1c4d2eae068858f006e11d43008827105e214c4588807111e03e41c18c3105a62eac14d4c3188ea123424b8e431c8a306e2838c2e97571a143d481dd06be123424b84ef1da2141c5d54c158c02341c6798d0b01a20b4c110882710a60a6c342848d1a4123de1ae835b2935215e6b283e51add0cee2c6867d04420a6c4298826849f306c03680d90c0200dc2c7833b1a0e33cc068824f19fe342c1698221104e20cc429829b0aae19dc34282351a4201140258d1306ba0d84255839f2516159c00f82628c8f0f4c697424f849e215c685424f81a2163c01b847f090a12246908d251a6a1a2c685860105a60884413883310a6224c14d82970ab2155c1188235049e01140258d1309560e6c23583ed09a2136c1dc8d1686770d741ad833b0c8e351424284891c56305471a46478676163c01b8c310c8e23dc242848308ee35a46ba8d5f0b261a2c38b86d10e7e1dcc6b785e107ca4c8411048f7867630c432383310c020d741af836106b623dc23f8489186a3bb47718ed10b261a2c38b86d1069a39141698b9f17422ccc5d88b87061607c43e28267274930d62c780370442209c42982cb0c0208ac3ba824b091211fc06886010b26532476f8e430da20b4c33b829a91ef3594a488d7508fa357c2c780370c02088461a88270aaa167c2d588931a9a12ac1cc839f07da006423684d109b6354c03783b88c8f191c47b4c358b1e00dc300820d0cfa11f41108d5f104e20942ed85e7292a354a47bc6010b4a163c01b8d4705a60884413883311ee08c2323c58f006e12142448221104e20cc32381ab0c02169472282d3186a08c2323c6010b1e00dc110882b11ea0cc41ae835f06b60d3c39f8c510eea1dcc7228ee905a617843038b9f17422ccc3258647061607c49d24c5186b60d741a7873f1dda1ddc77f85e10c0e192c70a4c31a9060d741ad8d3f090a12246f18ded182b06aca34433b8676520c6e88dd310af18041af82d3174d0cee165833b10ae) (q (ReplayFast.packedGroup 6 0x18726c5c47707a2362a763c6ab24ba1722754c11501393a2e24691e89cf7035434288209cd319ec3554e4d887e3572617c499185d38c60d4852c9bd317bc1304dbd874a0e9c4888e789b6f07fc3e5929706dd35b66b683a507e936763bb91de9adb24446a84811902204fa696c42701524d1a645c14f09992dee29f850316f531462698bdc985f15040a784c697074bcc32b4b7b8a1e329a57dc58304492aa6a3693b524e50fd65548afb07ea150409d86c709992dce33d8ad123f92c6e2a1844095f70fd409d8541098d2aa61fa813b0f3e15043d6871b099926363e192df0fe34a9c384444f8276150457d43f587ea3aa43f885df07a6113c773898d1db2134c23b8b1915523bec33d84570012000c1db88a124e52aa64c68ed9089e3b9c1fa8ea909a611dc3f88b19185e38c455482bb1ad92c661e985df116a1f94451888d076e00049394aa9889e3b9c4c68ed908ee0fd475487f107a600d40698aa8931b113c77387f107ea3aa41e985410a7e0dfc9298e31131a35b401a848501a22aa62529272931b123c90d444f931a22444048aa91ada00d4227847517052aa624c844e931b113c23a87f107ea3aa41e99273006a12646b6444f8fe20fd475483d30bfa2aa43d3879f0a7e14ac2968171131a34b40d381ab1ada1dec01a932723d249cc64b8ed91122113c40480f2931b14fc296852b0fe2161c1fa8ea90bbe17f40358031163124462a085431d0d1fc648887f108ea0fd4754848d0936125c76c8d6d1dce034c01a83d109a626341c1855318a2115a4c6c7f11222123476c849b1ada00d40698475094924463f889111dce12644888ee70fe2122c6b683f51d52150c76c80d3131a0f2c7634ab58aba39ea4c6c0351df61fc423a84a52401244627a87f107ea3aa448883d1021e3bec23a85410a7e35b424f803524020dfc92988911c62202406880f68fe3150429f87f11db20dfc929921b08da4a548f48e311ada00642b486771df60e84745898d1dce121c1fa8ea91552150c1e883871915263629f84890a5614b439f81710b161ab496789008fe31fc4696853f156a3bec33d898d1dce14ac296873f02e2069c2c5847d1ada00d456880fa931b2ad477d83f51d52134c23c898c956b3bd458d8ab51dcd2c6e29f9226956b0fd475484d308ee26361fa8ea90a7e0f4464b47f19dea0fd4754853f0fe22ad477383d9131a47a476c84d308ee325a4c6c98d091a3b624c6cab509363b9c1fa8ea909a6244404281df263e11d4018806b1552150429f85431ada05f4069898d16e603cc3ff83870fb63a2c022839a956b1dc424b8dbc8fe33bd477d87f11dce2ad458d8b7a986b0f541c14b7ba4363b6433d83f51d52244429f83d50062162c23e8383111a23ac356873f021214ba58dc499156b30d46b68b7b16362ad261ac08503ae077c29f852d1da206b25c1c48b29aa3b625bdc3f507aa3aa258dc53f02e205ec29887771cd11fc677d83f51d5201ac1ec803116f635b40be80930fe21c4c58d4b7b80620fd475483d91df601ac2c5848315fe22443fa88310126060473482bd0442367258dc02d02fa121c07d43f587ea3b642a0853f0a860f0c1e0801f0ade11ca252cc3511210fd629f854307ea494469643f592220fd46b6810912220fd46b68eed1dea129458d8ee71b6e043c554853f16f60af47344b7b8e9a06045bd844d170536de1fa8d6d1dda2c6c25287a70f3e0af43bf4b1b87ea35b477684a50a7e2c6c0d48db70a5a1cfc23a920e9b6f14fc2984b1b9dea2c6c6f485e11cd236dc6de847507d2127477d8935241a49826dbc7a70f3e0b0c3bd44a5963637a4034891107ea35b47768ef50bc214fc6ce8589005e12940878db71c9a14b458cc73f1dea05c458c93949c9b36dc0878dbd8a7e14aa6dbce691dea02143d3879f03ae077c773877f03661d340c08b48894b24441fa8d6d02121292594c7f3292d2c6e29f8543159f02042fc83c8894b3bb477a853f094611d423b847d1dce3bec3ba852e894700bc2c48db712690fd61fa8eed1de90fd61fa802d01a611fc998893487eb14fc0b8817d02f63b9c73483f51df61dd429843f582fa3b9c0b88481241e14fc39f853087e7129425183f507e6496255ac4750932122c24b8d6d1db23bec01a920101a64cc2488c53f159e2ad439f853102e214ac23a85410932122c24b8d6d1db23bec01a858b01a619ec079880712222beea6284cc956b2bec77a8ab516362bec56787a70f3e2c5459484970ef52ca65678b1b162a1dd424c8dbd1ad92c6e57d8acf15521e9c3cf853f0a5a14ac58c8b0f161a113476c92950d160d343bd4b199dea2ad655a83d31d512c5e48d870895f72bec567853f162e2ca43b88efb0932486c58d847d1db12c5e7768ea915f62b3c24c8aa90a86486c58b844d1db12bee29f85431dda3aa457d8b2916320eb458a4afb9ada3bb47548acf0a7e150c3b88efb15f6122458d8b17961a0eb458b4afb9df62b3c23a848b1db200d42c580d30cf62bea6dec4751df6150429f80350b164804448888d101223ac07b86ad019a034c33b84731db12cbe019858d165b518c0784b278a82481a590c5410a7e3bfa58ec4fd161d2c2e01b8dbc95ff0f9c1c14afb81ee2b4696786ac959f3b9c3cf8afb15fe1e9c3be834d15a214fc5858acf0a262c3a585c4fd09f22b32568c53f15a2) (ReplayFast.packedGroup 6 0xbdc80b8267170d19e612586790c9e192c82d80510aba1eac223863d11fb167412082b505d919e6a87859c8bc708a43d595432a46164caa69547048e549481f863d0bc623f456e805f2512111c327905f209219e447ec28d05ea54ec537467995ba2f1c0a783871f162f2c24484bf1791178e3e0859320d2404437c859320d2170431e85e30746549c82645e38c7a09941068da31b3e15ec310905d0ca6486447e904d11ce16ac02586790466474c47185e50bc653ec80b554daa46550caa3824702761eaca9282f905ee2e8497bc2ef0272133244dc38725ee12a445e889aaa8f551c81f554b978a55261448b8caa8f18f481c864f088a40caa91d5432a4a171c833864f2a45545e5fc82f91791543ea879516aa47416ca91903eaa8b0bd456c55438f3a1eac36285d50e35227e44f854ca68b07dc9a255418f861fc2a9fd33524552c5e1b58b17110154f60fb952caa774cb4a9b5539a5b21532a9bcadd051a2962a9ac1430232047c1778bae8e4f07fca9645dd8bba02a406183f707f20f6c03585a30c1223cc44988250e4e0edaa99ca79051a2f22a98c529013954be9619235110d54b63e59319110d54965e99479851a2a0a969ca83208f0a2c5cd5045973a0a2c542503fa07e0a2c1448a72a07f2e2c1468a6ca07706ac04e502d8f3a4b4c82283730f4a08a481f8bd1205a0d9481b85930ef651e481d502d8f3a0dcc5e887a5208640b42c9877b208e303c2ea8c0d05f21a845758bf720cb043c167503f8f3a0dcc2af87a5207e41942c9877b2a4a2f541448365173a18f45f283e907a63c5c92390308fe31fc42a6552b846e0bbaa92c5930c0a1d24a95903aa0cb40fc3ce83730f4a40dc1b2906518422f52832d03706ca1e741b99064a07f1e741b987a50f56410c81685930ef640fc5ea85d5051230445ce82f505f22ecc5779519846e4cb281fc593208e1e741b987472082175481f9519059d40fe302864f2a4a40faa8ccbd30d425462a95c36517895486a908a74aa531b6c3844095851a2a12048c09500020242a93c053251154961448b8d2a4718f421f5521851a2f12a8fc42717d95476953854caa37058419550658c0a2f12822d2d30f4a1e7482295170ef60dcc114906720720d942ea906917aa2f4c3a582cf0d424194a8cc4991791545e2c9859b20cd544e223905caa232a1419a8a70a9d3236c47d8652a08b45cc2ca9044a5a75444325879d06e617045e895130b36545c816824b00a215743d2879d0d9653a460792d304820ce413b93f7168953a62af879d0d964b4c14f94e8aa2f166c2e0824b0d8a303417a8baf046e2a04a8ac2871731544e325879d06e62f442e087a50f561dec38d8c0f181a544c1b28749045240eaa89c229208e1bfc81655118f3a0dcc114904520720d945e8950f8ca2417490c83a52099543613b863eaa170f4c7ab550987d20f4c78d550780ea53e2a82c3d51ebd540e03a809aaa032f945db8335178937866f080f8a9ff005c03154fda32e0f547c154fb8c1e4152a7cc039013553de029839ca433100490c54f581a2489aa75c8e72853245c38252d3981e2efca14833525a62f42a74c7a506520cac13b807d04bd539e5318a71066e2a12a14cb452852303a5b9c48116e522e61e688b8828b07e40a253e983f24fa29a4c1f5269153862bf94e8849f036412745c3806e170a77dc0351df5378e3dc8de29cbf0f4c72f478788461e1a456c4271159509e0f99426a90f07d49cc5241886a49029a9c43926a551862d69486a78f07cc9e3529789fa4a5a61ac031186936b61ae8dac95ff00c457f422f8b0e08ba6d8c3591b61505e27e9416a71f02bc9c744d982b213629b7c1fb26dd4bfe21092fea5eb140c97a45498a6e15228d7c7c3235d468e3eb8378826b04d48d154118de650425bdc51916f55136375944ca86b0cdca1a5453891e51829bbc1f126ed4db60f9936c924b083c492491584162452443c7cb110d125624a945286eb1f441ba51c78a7e471aa6ed09d04ce41ea585c58f090a2c2aa65c0690bc2094aa64c4db078d531e2d685af0f6952f629294bc85bf1b6c16f54c58a964f5c1fc54bd88b652aaa5ac01f0022068404c54ab82c613baa4dc7ab0f4a1a6495654978ad6158c2ec549380b60e6aa48c1d903a206baa43c5e90b2215e2a3ac5b5073951a602b81e8995f2adc560caa5155a108c6484aa58872107c5524aaf958210e421b842b155d2b066578ac1085a2ab2657c43b085e32ba8d1c23d05dd46061d283a7209145fe8bf83a50746468a8bfd181074e45faa31c5a50465231625388c52791517610a837b0b7a492aa08c48d28214f1e27e92dea76b233c45a53a58bf2020429383c6a74318d42bc51c58f9647129cac0a9085218941fc53938d1a1b429bdc07f09c60f1a9a1c79d0f4a1de2998c53f278d4c9e3ea9264a52f055c94b52cf83e6061294bc1f3030d49761468a7e96570bd41798b2aa4a71f0ca0652278cfa0a6a5bfc7c303f24e84a124b7d8a8214fc28984fd19412d9e2a0853f16ce2df427c8b7e962b13ec58a521b866206b2620c0331881483e24b852ca41b22f448b4da5887e3ae22acc4d30ab23692402c8051dcd481e1a6809ca3d300cc11051df8072478a355c4810d553bee23f8c349deb0a0412045c38a9e155c2e194589dcf00cc07b4ed98d8e131a768c56f0ac2))) (q (ReplayFast.packedGroup 6 0x45f601b8382a2f70b2c152834ea1471b6c17b8708a13f1f1ca74854ca12b2fec2888bd8a09310c421290492a9541ee3e59350a0ab301c2158be0a09318f45eb4f658db6047c8fa4f2da37a3d4c1e98f48833315940cc4f2ba812133a47ecb8b05f22b5a3f8c2671b524744492464d8b560e422eec3d324e50a660b6816508e106662ee8199053218f4326879d0f562a045cc828717a249945758379180e074421c87f10baa091c60682ef28062eba3f8c64d0c7a1e745408b99050e2f4410d855d0f56092c1b9837900a2074447e429988860a622d1c13905dd0a662ee81990c9a168c2ea8c0d15022fb4211855f0aba18fc132857b0f56091ca7b8299044a209c4158833109a415414782f905ea2baca8c8bae85333d8c79382991b51168e22185dd03321fc43268a8117da108c10d824b0aba53dc2af863f04ca15ec13b8237175e372c1128827105620a44778833109a1f84a658f65051e42342d190929b973d8c1d28f748fe319345408bed0846110c3f845a385ea168c2e447f18aba4684a7b917c8c9b1e7492f92650f56372c2e085d51e56193c326824706f207441778f2d0c7a4b4c80a86db2ace0a2c52c82f70fe13cb63ce837903a60dcc808907a9e57372c2ea879d24be499412384490f561e741bc81d105de40442af8f2d212a18f4969825f202a3cac89f907d213e0bdc82450958f3a0de40e9837320f7157c2ae94190c7d3cb67948f77236a553431e8f2d04ce10ec5364f2b818210b453a4dcb8f3a497c932857b1b963cac0178225104e20bc47788330fe61124325864f2022157c7b2863d04be427403494cb05160fa40474f658abe157431f94f704ca45eca65909d04ee36a483d4f2b8c96193c3ce92652022157c2bd8f75088e0fb431e83fd04be3dac795806f0bbe087c41383d329b1372e3ce925f24ca40442af857b1eca3e040178221104e20bc44987f32146468490c844707da18f41fe825f232601ac84a83d51b95428e8da80c1085a18f4a54825f21453d9692f8f6515f620bc447879d24ca1124328857b0aba55b4029839f29ee018c25584050076466c8c48efb0bc53d963288f64a4bf40fc31e857b0aba53dcab8925f048e55bc1f49520aadf40fc31e91b52aca0994ab7838b071255d414c8232aaeb110c793556fa07e18f48da84431ec5497eab8864b0aba40fc31e94f7236a5594132857b24be55d411288271066110c83d956f22f555d6325903f0c7a46d4aba525f8c9640fc31e91b504ca09dc92f557588863dd2ab8d03f0c7a46d42bd86212ae217042ea82472a4a1f0432988ff113a0ea414c903f0c7a46d4ab282652ade110c83e4ef79dee209aab9c01900c555c62ae903f0c7a53dc8da84432ad955be1c5838904653d967bb92191ec9425685183a521293d967b28f80aadb46848bec3a522f955ae1468a74a4bf110c7ba925f213955965e3828d14ed55861468bc72aca2f2a0ccd561033155a621c87c322a1559e56b9403172d2ea65d28ba92acb0e1c9ca55618f3a09ee93b809c833302140cc8bd115020a1c0fd8b990c7a2fb405484230186472c46d9431180d06662ee821b0f5640fc31e819900be51d4a8c8443207e18f48da8265010a086c2bd955f04f6092c2ea95250f82558417a9055053300dc14c556194e62f1c0548bcf22a307f42a69075a39a030a82ad075225236a62d58da884f7557c1239151207e09ec13b805f0c7a46d413280390ac615ec3d99543043e549441385c705ea23bc8bd909d178e0e1cab08bcb27d60804927419980721ecc3d8905500c640440268239009e092c0cc95638b260b3aab0c92500ca01dc12985e12311557e5d0828d14dd55768c983d51f01556e4258829044155660f89557867224aa901c8cb10fd2ca60178b29295102460178b290121062e90183b6831306240dc818a98431e943ce8c20aaab4cd49b64f65874a3d92aa9c51526da49340c555518912370aaa7c39d016a09f2aa6d011236618f412f554789421332a9fc4cf099a122c25d553b862e0b2aa9ac7c5268945468a8913f0c9644f282fc07320bd4f6e03b809aa0ab404401c905f20221ecc3d8803912064f6a791cf2307aa4152a91c04f0975544e1ef83e11e4547ce36d91f3290d40b636d8de2a013016c259839e8bc7178c328864f2011178e7fd864b1ff1177681682290bc61772a87c33d06922efca9f8c0e8bbb1e743d585dd17a20de49328c0703a22a0457584392a863034a018baf05de0bb412382b50b39177619887ab2a8630343e285dd0b82091ca878aeb265a2a045d781fb05ea1b6c58b550f8f8a07dc17c836b11022034a9a45dd8662550c60687c506a627342bd862104962a0414381fb173218f411b8bed175e14f421182f50db640e481b836b110621f43fd887b0bba239aa7fc1f7083e54b2a7dc7c3269f07e42a6505f8326025a826c11f26a140ce59c860516911fc652c8a7f03f21fc2807d1d1046519e6807864f0cf1403e833865120b9367e10381e88cf3192c82d45e3845240b42af879d0f56178c19e837903a2074c10295430cf2091c1778d9f0c9e403c808934f25a6405417b901794b20a2c56b5015970e0a2c5375011801e53fa807d033201e111c31e92d304ba40541338ad7172e3e2ea018b869b3f40e48088f8b0c7a09746cf90172093099c56b4f8ba366544a6cfd2d304ba) (q (ReplayFast.packedGroup 6 0x18dc31e87ab24ca0dcc1bc8e2703a2074ca0c84bb06fe133c22e8578a7831b84a28491da78208dc48e5419873a005c11c9418abaf0d241b955d592c2258c2bc55d393aa275c2bc55d1936e26e42bc55cf9392272c2bc49bd937a26fc2bc55cd85460bb2ae5c6b50e351c2e37081270f4a1eac46088610e1557261519332a5b307e407792d9254956f62858be0ab3704845bf940d090254e28a8cc1f06fe117493e470b894e4f2422582930d311c1e38587850e0d2e3e4a189410af1083e3418bfc828b083cade81450c661b0eacd8a7e841f05143188aa52b9207fc3e59151041e051431886330f3a18843d585d3171e0a1c5418a77015e1c6c35e86c309822a1453c95cb14f52e3e3ce86210f562e6c5c78a6d01521c6c35e86c309822e745c88b932b9714341c394c4ab934544ade820f028a18c4319879d0c421eac5c58bc717a617445e295c7267e22a446a95b917aa1af438d55b98f7a56e2ae3c38709822f2a8a8c1450c622a948a855c58a222f12ae1c163035d45463e195bd041e051431886330aca158c2b0855d0f4a18843d585d322a207fcae3828714ee08a4125805f00c253dc120941b025a4ccc00f854d053e235446b8a71115223b49c6933f07560e1c53d84bb097e29e4238816b09e213d4ae295c31509571e2e987c30c6218cc2b285630ac215743d286210f5629b45c782290152092c02f806129ee0904a0d812d2666007c4569431053e0eac46a88d7171222a447683f9070e2e4c25d84bf172211c40b584f109ea5714ae18b9cab8b0cd4392921b8d421d4a8a8c5d30f8618c431985650ac615842ae87a50c421eac5c58bc714e602bc0fe82290496017c03094f70482506c8a8812d2666007c456942d010a0a4c14f83ab11aa2ed443888a9267e0e1c5e584bb097e053c0a88bc908e205ac27884f524362f54ae1c6132b83564c337521b8e4a50d435093d524362cdaadfc0bb03d156f610795bb8f3a4992adcc5110a8956de285850d17c94d2e0aa841f03e6143c9a555b5868a1deaad9c07904bd324e215841f192556c627981d9097556be40a92ce903702bc341c1270d0506163a9881b03094ec69d88754aa7b0be4a9e4683870e1b84341552d891613ca9a8c4cd2a5a133a89ec7bd26a12a962158aa4a25344f41d29128ab57034c62055a986722d0aac6d403174154b622d8c1e87ef0144031420f87ee29fc0a283f714b2083c0fc86310c661e9453b8a6d14ea106caa18a832b220be446a952d11520cc49c6938f075629f4ac68613184156361988a852a220ce40b68a6309e20cac292829f14f240b4537420f87ee083c53943f7841e05142e986310c665674ad495ab028a18ccacd81fd0c625634ac888db2396235445488d910c256943d286212b5a0a1c0538bc707ee0f5406155ad97160be4a9e8331066a0ce45c48b3102c20cac149829f2a422e1aad5c1450c6656ac143954317a556aeaa18b9aab5356843099554ab4f149c99455a5978a0a1c5c655a3978e0a1c5c755a1973a567e1438bd4ab3b2b5c1438adcab372f3cac2c287172d083e0a2820f2b0a18c420dca7714ea106c53f5599a3e21c12acbc31704b956160a295852b2e083c2e986310c6615743ce87ab14b229dc29e80af150608a4ac0824b14c60dcc02881ed06620cf41a48a7f048256445388a8511aa055439293bcab2f083c0a2863314d9564e3188440aaab1104337420f828a174c31886330aba1e743d5955504525604ac2837306f2092c198833d069207ac0e8822b00a2090417682932b1e029cac99595014e18c4320862111aa235c46d884311da472c13980c30882083c33785fd2b2e022c5a48b350a221d543dc8b46ab2f2ce45db933517c95656ac88c1126da2d1aac9cb4317be302c5de808b286a030c3fd8874ab231f0c2a6558f884610bc5eb558d884e10cc5eb5371a6e2030aac5d2d90a8d55560a286310c6619043ce899b171e108cac08b3106e60cc419e8349172e2e24aaa8b9cab130a7c904558782720bc2ac2c5d10d8a55d2ac1c4f3091614ca9a5d34b259d56061a393868eaf07b43dc851527621d5aabfc127094d55f65d7951f28063032abdcc0905ee2eb295ad2b50a95547ea8f8a8083330cf415782ca828b06640a2879d06e60d2430d55799eea1bfc7bc5577867a2efaabac79d0f561c6a8dac4372369545653f828b172d423608f87c12806503c328880f123e54a2455c7bd0a1a4b7a341c8ab07f10c1e8c0905a828b54545e881990b3216442cb857b15020a1c5cc814515d61eaca8c8baf150218f45f68423015214f40fd8353139a18842238c070f9650c446c88d511822184454933b07f22ffc1c4814f0982092c606822b04ee0bd436d82dd211a54b47e488e70d060c1c06885e51041051631e8bed028a2f4290fd21f02850516211879d0f561c6c6038145181955c628a83392a5d051617c87c5028a54f40748331059d55be0fc909eaacf0bd4a94554d846e092a849c3a5212554560cc85910b2e17f481f863d0f3a18843d591b32ace4974a8a954caacf1e7431087ab179e29cc0fe91b52a9b1c6ca925049a0922e5c31e842117d5552e14f8daeaa43047c16f55158b8e07fc84f530d8f964c34443541d8f8607e4a0e54d98f8e1532a04c11f0281497e0e283f8a43340fc8e8ca81237b54545e851b58b8e427a8c4c41f0e4d) (ReplayFast.packedGroup 6 0x18c49d0834915c22b6c5778427266a153249cc79d06e60cc41bc820303d61f0c29b838d041e05143d58939150229b4531863106b24e841a48a7714e22a1405781550e4a145496f91f911aa047c9de8a6e92731e741b9833106f2080c0e881eb0f860e341078145278218c493f82f712722ccc4d08ba527420d242138b9f281a2eca49cc7c3278218bc318862d06621eac80a82ed28320cf415195d1255a109c49c897d1352503699a9590a4ff0e343e1879d06e60de40f58203278218c40e881450f5649fc4be897b16764ab421394032b9a2cca93fc38d0f861e741b9837903d6080c9e0863103a214dc1078145281a506419e834917862e745f88bb306aa05540538427023e49fcac854198f56405417683490546276c956540d871a1f0c3ce837306f207ac10193c10662074410781450a2a4b7c46c88d5101a21c4a0693a12832047ca075419973e268499a540d8f5640541768293286a0cf44d482a325594f0619889cd2a1e2d129d0c79d067a4d2c9cac1cf06ed4d2e31687a506560cb410c82a704be4bde01192ac830b146c0c252d381d2060a92ec11f027d42362e38708a08b17a430b501782c20d0414f832aa02b085410c82ea8d031e943ce8680924f51443928337124e1d4a3cbc8cb0f2d20862d685d88fc70a2459846818ef6194e2f48618871b083c1c692d320290e36107879d207e499480b925d27420484846941f03d654543f187c7086e153446d88fb11aa21c446c88c10a6e080c97b83730c420d5c37088e7094e12a434086c706924d2c06a838d2aea411410885c10e4a1c84329860310414b4e107879d207e4234a0f81eb2a2a1f1c21b854d11aa21c410192f706e607443d5939505d9497684684bd0fc54236107879d207e499480b92d32a2a4234107879d207e49743d5837903a25732846d08d20294e865c9828b14f5497610792d30f821e7481f9265202e05143d5951503f249742a688d510e2423480a837906e6074410182ed25ee4e56149934ba07e0d2419e9045286a4542846c2f721194976212843d24ba29da90bc63927411f8e107879d207e499480b87e3242e507c0f5820306e6545419887c725ee143c07792a511b2235c4068815259e06fc09f52f796620a2c531525d8c7218d45c75217841e1e7481f9265099d45465c48e55851629c23f1cb91051629e23c2c1ff0fc5083e31e8633041e05144e789d124fa1e743d58e550f0a2bac932951917a22ebc25f8bff098630346038a8103f6547c3f1c7cb05ea15341c488d88f0b18cc6038633150207d431e8bed0c42547c8a884bd17fe0fe609080a9070e1e1c1fc84a911521e143f151518c6618f4a8f8a8103ea273c4e8927d0f5630343e1959111b245445ff86a3175e0bdc1c451518c7a18cc5f6951f150202a431081f5181a564446a88a907f20e144e791512af94586153832aa0932d1419c8c0e9d831ee435087049cab083c3198bf707022f82573c50f01de151c96b813e8fb754148b0474185e62eca385c34d0efd0e2648d870b0d365032107c20f071249745e7438b86fe0dec4e18c1f13490e260a2863b0c6e083c573863d04ca41243d58389051a07fca6c88d911820e2c351934b0e821304a9b47418c7a0e241468265041e41240ff94d911b223043d5863b0c66111c0a2863715ce0e2c351934b2abe55943e382f3023e53fca9c833101d21ad41649141102212f489c84812a651a8e11b8e54871709941079049071207fca6c88d912361f1c3d595250b8e559caaf9519046e4bda1c4c1450c7618dc1078ae70c7a55943e3853704ca412431087ab135629cc0fe80a9285a22b446c88d511b6203445491cb2ac24e541c583892b8e54dc061806b0d46557c1ab811f0fd204fc067942f005a2ea43ed85c10fda55bc1f480928d4708dc2d14389841e18f4ab28a730f8e50b446a88a9272a0e241c2956111b2246c31088ad03fa26ac0a2863b0c6e2b9c33b8633088e14dc13290490f561764a9285c7236a3b042ef93c12a6e546409784bf2abe12eca9986db08c6239c3808bcd0e821a8c1d69216a783083ca9281450c7618dc573857704ca412409d84cf28064544aaf50338d361a6241ac8350539395615182ea97d313cc5e64ba98f3a1eacae54ae7971e0a34572c9ad135e15e256cce5528f9204610c837f0d2e15e2107c6370c7618f40a2879d0c421eac932891d15b22ba45f58bad2b9e14f42108357023e2b94a0f8a7f03d607440e9820306e602a4a0c8b43041e12ec22e846317ea3004077815710212b965748bad181255ec2e387c12a52247c407948714fd2b6648e879d24ca18dc31d863d028a188421b95d9283e07440e9837328322ea45708ad92baa29640548ae70d062b92573c7c70c421eac25d846315ce22b41d68ade97531e741b9941f040607ac3e384370a6e18842a688d911aa203446088a92066502c9a58ba9027e0d2419e95db17d22fc49e08bb8abb70d5c46c88c10a6e4cec054942f167d4d2e53b8a6f267629ea819d41f03d61e741b983310406074431087ab09760dfc25e8349067a576c1ab811f2bba17048198a7714c629e49a58a70a06710dcab787c70a9a2364406813f20662cec0778be6a0671f1c2a68537015250bc81955ddaaea389c35a8578abb72e945998ba7173e4d2e077934aabb31e7493284cd0c6618ec0a285d90f3a))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c6d789eb83b20bb24b6c5f1248d257e00f81169273076c19749278f72144496f481185f2144ca97479789fa055c8fc478586fe50e452246b38a264c0a20dd45111a90fe63198652871b47c438442a786820a9ca8d42ab92da0bdc4f5420f842e085410c93e4828b0aac1c685d717520514155932712bd0516155838d0bae18bc3168145041e2ea4ae7420f828a0aac1c683f90bae18bc318862d041e1e7431087ab0e3612f435986bf0f2e5754ae88785083607e43de84d887f30514155838d07f220442eb8ba8902318bc31695ce87f30514155838d0bae18bc31683f9175257521fcc62d0c6218bc2eb87ab0f3a131c408871b1c4e0fe45d486c1124e15e449c841b135e047c179913c90231eac09a9209027251d440884ba937b54e45d0495f871a18bc31681452a1e2b921fcc5d70c5e18c43168621283e55d40f5895f0d6612f4aea8b8f2b9e574449383f90f2d257e3ce83730662389ca0f8203175226f4ae795d5171e15e41c4897c924f107cae84797938627049564785933e2674956438d85560e341078785264e47423c2c38d15d6083c155879d150207d48de941f0406301c1b993c10f7a0d2460744d9883e0e1c3c2854c8713143c07781f50872151c57388d7037e56ba155c20f0556547c93f42ab9d8218c41558389097e547c10786c3154a1e5c26c4785a7ae4cfa26cc20f124e18c431084d92a1e1e14a9c4927979629ec1438b92915b569453a4797828a1eac80a95c92a1e26bc95644d9978e29cc2118b8b178e2f2c40d8ba0894f1dc430e4389aa3e0e24107927e8713547c10786c305563b04a8f9525041e05141c484a705ea083c3d5950f2b9254e2253c145041e0aac760951f2a4a0e240ff862f0c6218b43d2879d094e042426c87972a721b6c6f1947d069a1ae4aaf877b0592197c4088aa51f92120489c4797aa1e3b0226cc7ab2b92543a253c145041e0e240ff87c3094e40cc26c950f0f2e249c143895f115a29c2493cb31171222b628783332a5d1366317862d08362d24287952f06620ccc5f48bc2894f05143d5812d202a5724176940d255a0a7c470897d28de2214199888687131f0c29b862f0c6218b43d286210f562e2c4d689af178e0d642bc95c917421b6c1c484a7166e4d2c5da8a73115a54cc1d588d511ce51443948bd52b4e2f32253c7ab135a18bc31689af0af257245d086db171618c45e380af06b21f0c29b862103e6143c95288d511ce129c5ea8797176a055439491f9179a046409394c51795129e36d87c30c4214dc5c58359254a2354473884311b2230428787a50d42249c3918bb5179a0a9c0b6832f049a097c040827309e60b5c2258463094e2f2a1c4c7ab135a18bc31689af0af257245d086db17160d643188bc70f8614dc3d2879d0c420e249a58bb529d62f541a686b9257a1df45e684f509b22f12a75c6a129d50e263d589ad0c5e18b44d785792b922e8436d8b8b0c622f1c05783590f8614dc3108b3703e6143c952903311b223545ea838911ce1e5c5e58bb5025e1ca45e694c588c612ec1c2841f2989557e0ff87c30c62083ca9c86db0e0a247c46e8aa50a9954e65c3828714dd54ce0fe84270a99549610794feaa3f56ec1554ec185560e34107879d24ca4742495c1f1067224ac41b8ec0aa23099c5c654eb8f722e2c5da8ba106b21c9436d94ea8f2f0d0c5f444d98a7a13643948796aa1f18bc316820f028a2e3ca8782871339257e4af8a62aa1f18bc316820f028a2e3c9569505850e267a5f9cbe717b20eb45f954ff97922e441438a78a8fb56845424be98c5a1e941538be8a8df269c4d492aca833047c36d9598a7570a9c9d5540d8c5e18b44de92ad254a25f29d0c51117c14d2e0b08341269540ce8198de30db62e84ab88b32a66b48242645033979255c459e4be9a6960ca44e5c16904bd26863188cae927326944d192ac89ab144c5f0441b93b2276c2bc42ab871a083c0a289390d8649fc97b84d5150229cc31882ab14de106ca0142ab8c622a94536863114ee02bc17c894112864ab41ac87a50f3a1eac39383311342298c15595112b9a0a8c35c877d257a04e4098949b0a5211b24d0c2f913960464ae644d5841e24e493f92f70d860e348de86312b46109c26a8ad91341135610792f70d8607e41c691bd0c62568c213959111aa1f0c31088ad075602a429b81450f4a1eac80a903305f22e2c4d78359255a573408c81d902721fa45e58b7f089613545f450338f56405410792f70d8607e41c691bd0c62568c213959111b221843e181450f4a40cc1438727133e56b45ce8331255a573415186b902320b240749538a0671eac80a81f92b22236448d87a5135e4ab4ae682a302722f2c5bf9253089640ca97bd59d14b149fea378bd293971f0c0fc85372b221c9ca9c88d502ea1fa24d0c9a1050e56324d0c1f92b2223644069487170d0aae31687a502c24fdc195821704be0aac97b495f966e0a1c5984939871a083c0a2879d127230344e98a83181218c40fe8bef084e0de41b9820306622d1c9d083491782304499a959492730e3410781450f3a18843d58939180e29fc5cb89c913962ba431881f506b24ab45f5853d06f20dcc0e8820316864e841a48bbd181605543dc87252b9a2eb408f86db185924e61c6820f028a1e743e1837906e607ac101833112722bac52c895f158e) (q (ReplayFast.packedGroup 6 0x2a74544524f86f6014c030924eac2f16e43da5615a98e17628f8ce21050618f48f840fd820e03f41b092c703d2057c9ad5613a89e00a4963805105054d5e10a82849ff307ec7364b9383f60db257ec62b070e1c949ab933e91ff1f0457e487b8c4a1f042e3865911fe2414460887a96bf2d7c7fc4b2d80662cb2154c575055121ee43d8b92855315dc1548028ac2343942428faeac1f15a42ec560d8c4e239a87bca7917920a345fb50f38ad22ea27d9d0f321ee12247d94df98aba37e202bc39f00ae4762a59d4b31c1d43b6876847f1f65582e2fa83c0ac131e943cc866cac0f1e943cc96010cd92cae3e0843716552aae55f8431155558163e2931983fe4c62b01c5d10b96492ab00c5cd0ba6492aaffc5d701f71f4c33940f58b1e11fc0699464800703ec00180f48fcf1f9c10e54718bbe51c2a0cc5ad299d3f960be81811f512d7e1d28fe496af2d5c5af50dd9e760f5486e5129a25250641d1912e9d6316147585241851649022dbc5f30b6d419e2c79066abd3069caf44c798f8631e2ad7c7312b5d320e3e08c82a37b19748de55d78fa2575aae6c6ed2b991a8e37686a2aa430bdca9053ab8e764eaa99fc62b267d572637695c8854f1cd415355a78e5e569a2d1c6f30b455136099944c87e714f41f94e398f7238e208ec11f023957f67a883a51e8d548e0299522a17742ec1d290b0ab7756eca6c5591858a1dcc16543e380a6013cac843cd87c60f347a45243a17a0fa47974f6da4860f7c7b655fbabf60f7c1f48f4aabf744fc1f08f52abf30f9c1ee8f4a948328dc520844d146957de2f883c0ab5b2f14ad68b389edb0f841e58f6cabeb01f419080e102dd51d60299474a2b70e8c1d3915aabcf16d420294f6ab170e0cabec51f1117233c4454f6787a23d9aa86c5070a263312830c07f09ce05ba78dcf1d07963c6a7c6cf8d20c23e527c6c47d09123e32878d5e72afa43c2879c48509063ee286ad0f3074a43525c1c7c71705195e32b9594a9d31f1ca74854a8b6f16dca86531783f2562a5accb59179d39b632b93168c7f18fc329490783ee39b232bc9070cad57ce62b8bd0abe32f2459e833317754b269648d6ea0473c547c2817d204557be2418dc29f973f4c23e8fcaa0cf161c2c09066abdb43ec2448fb6abd7123ca375149891211fc8a4506188fe4182af4c03f092651baaf3c48921e1579633d86acabc31b34af0534d83e64d32af1cc1f0999578636084ceabbf133c262812f0975576e36595daabbb1e943ce877b1842576e35c92ac943f57642158437143d576650d842d148d2e3e1998a8c84ef09dc5c74aa18d2e2a82ae8c5890441435e86b95cba1a20e9487355c795b22b72addc7c725b54e369eb938cab6313f464b55458426089c014513795b2551457643cf9ea60f3c89b55af86860cb2a0cc3a722512b4e17b941895932b2456955ad86662eda411c7c510460dba635c0df08d9315e6358b4495930be45644b2ba9b2171c96d4afd8b8e1962509cb2b18ae0be457e42ab8556284aad2c47d1ffd568e0ab84fd259d56861148618ab2b1f241b755918976133257bc2f505f22bdaa8dcf3b0dfe3cfa155d51b05f20aaa16ec6db05b930ce0ab81551865195e3e48656ab1b2034a0750d7874e435aabec47d1f61435e1d190d6aadf164430c52f3a5e6195298cd31924654bee3e392fa97072e0c2a3496785f20bd44b3556583fe4c6e3e5931a96b32d645a155618d821c6a635c333177d2d661998bbc960f40545834b01a02a04e42d195cd1601272e95889cb25192d5e5ab833506722d625abcc6b06662e12569cb5705e62b4a43bd36d10ee4e72443c885110d315e5958c56a783059c9e04a13942625daaafc3d522652a8e5328aa2a963148c3bc46b383fa1aca93cc6a10a1a4f528c8d27907ce4642359c08b0d65208e41b870682b7056c411522b809608d2643c499099d2a5e08a81b48cb7146c32d4a678f7248aa44dc43b0b8e1b64090889a94cb29945338337152d2a56302875494c32a545304c798f8a321a614d09b04ce41e2532c3350672299255dc6510c9e46b254ed4b118f20a1c6144a89953a2aec1448a88a5d307f4ac8507591da1d3a54aca95051a557a61fc24b00be0902609d0750a952c5e97480c2954303942384a95982630fa549cba9097527ae14f89eb06552a3636d82f5162d1936025864c950f00e40314a61951a2a1c5494a5b94c2296c17c82f7151929865508a6105e62a52609c28b1825557e1438c16950f0a2454355538026008404c553986722042a92c2a30d3146be32891aeaa3f1e943d595b084e702bc1394ac995960bd4564551b85560bd44b44c878f72321a509ca1305e627e29d8c5152761543e2cb8614a9d71ae415182c6a98b090c177489f913e0ea262fc7c506d52d7e5af8c5f066e321aa3ec4fd18dd51be06d8116a81b1b343be53c1a78213ca9f2c6052655320e3e187c519052c5e3e28b16a78313c42308532a69707fc0f981f915954c0e09a941aa4bf164c41051f18b6a0e6231fc55d0c7d47460f99552a37b1644410463f8abe18fa66cc7bf19b140ce28e8509194d3b062f883c497d301cc03881e89787003400780ba9753015c1ce4b938db20e1c92f84a8971f17cc12f4ae780fa07a20aec201021206c4030805f02ba057c014821304320b12572c1270f2d06360c6809e954b) (ReplayFast.packedGroup 6 0x35eab12c53b0a6e14f465d438d8f2606f40e487890719554e2418ee4a9c714ec29b8abd957a328aa2bc3a31d110086010853b0a6e328c010853b0a6e2af62178abca3eb10b466640218a7214dc0108e7d994e10bc55f4aab8a7214dc5554d9f80fe0f1a673c793037a07243c491f499b71eac20284ba955718c447bccd3194e10d455548218966101c0f44021804233c4015967109c613841be85350a6e105c47b8475093212fc25e85250a46339c2ca87e5111a20846cf8e7d19ba515c50d967519b5515e66e853507be0f846b88cf523fe554cb3a4e7d9b3e0df4b388cf1004223dc24c84bf097a148c23a8ce70b2a1f9444688210a4a138c270841724020f841d18e7d160a345273ece7d289b09241164e7d896214d466d4d9f99e223dc23a8ce70b2a1f94446852509320e9c6b5920107c24c1c6954821874e00ac67884170c2a287c4108ef31ad60f7c90048218bb22084b3a8e7c99cf23dc29284bd097e008427184e109b60e9c01584171dae339c6cf85d9104239f62d896249b3f339c6748535082e336a673c4b1074639f266dc6312c4a367c3da48f780420ef4678802b074e59c427184e109b623dc244847d1ac23b5c66d8edb0a6e0f7c5ef4cdb99d20df429a853728ae348c1f08a1b2cea47fc30a876b298e1ed42bc8405289a12ec0e893b291ef008401583a72ce20df429a8537193228c41ef83e111ee59bc6bd8ef291ef14dc1ae8cdb19de538c06c8ce119c6319447b830519cd59be015837d2ce214dc5188c9907be008426d85352cde35ec76d566f86fa59c429b8cf119320f841ef84e10b2a22ec404966f1a6259dc2998171034e35c401a91fcacef14dc64c83e107be34c426d91c7260d59be0158537146259d464c853523fe0f162168cc6804333c401583a72ce2138426d837d0a7a14d429b83c5248e59bc01083df07c234c46958cdb1a4659d423e91ff0c2a148c65c495f801e257a6cfc7d70966101c6cf56758b5e1bac2bc5625ac4a54fab39c42f157159c6b3683bb0a7a14dc5f5566f8a7a14dc648566d8a7214dc600566b8956122c26d94c90ade11aab34c4ab1945599e0208096accb234429056638bd617b427556538bda15e2939cd2324e634542b49498877314f429c806f0bce0ee2af4c53b0a6e2ff26bdc6190c3a18c43e7872f0f6a1bac6bd54d58cf61654458890929c152de00c81169753101c5d453b590624b72015c02b19e14cc629e85392ca549ce6918cf528a6345291fc48900053766249929a90af124c42b4d898a7214dca5b45958a7214ec33d8450805715ec2ae85390a7616541d383a31d12014ca3f84ab1dae11f433d84510fca2234015853b0cf614e423e84511176202409d814f1ad600d4a6a402b950e018c695802b07c20e0a6bbc03f1bb111e629c853b0cf611e46bb93b508a135de29c85370e8e11e428f4d3b80ee00a22cac591074635dc2ca9662917314e429d923e8b2b165429c853b1a76362401b88b91cfa48fe23e867b247e49ca45cc0370ac2157c2bd93311a2a30dc6e188b908ea120c2448e711d06215c6a753318a7214dc99892731112223444988d12cbe39c4a4a8e83296f1d1c28f5331890612247418d4f1b2b053caf44d3b8b2a1574a93947f095634ec6ca933108ea12246b0814f0baa133a998c0370aba51fc2558053201249cc4448891112620c4b2f8e9f080e4cc496e8d22a66333a42b285630a7214dc01c80770052018c25f81512662331269dc0530af614e429d847d0cf611443f2888d070648040158037296e34eab31c5950b2215ec2ae85390a763a3c6d1947f006e12ac76d847d0cf60e0c91fd2e708a135de2b285630abe15741f083df079634c46778e8f1d5a491c203803900a6402491f807700524cc40a8806299e335dc67883a707be3be42c88f0099e335dc6788535074e0e8c1f083dd07be0f2c77c8e951a6e3bbc7808eb30b62549c202947f0bda33ec25884e10f6a47fc3b58614acc301c403b91d8acbf14f429c85df0761594e03583b29aef594c6bb8035074e0e8c77c8e950b6251fc2558ee108fe59643f2888d0706163cb2ec2491b4d596e0be8520acb314e429d80d308a5595e06d8028acab045404f565380760e8c74a9651829e4df2b27c685053559363e88372a61b07fc986564b8d621af490b564986be1ba43da56438c6657fa6b4c0811ad1017602e9642ac8f0d343c045d18ba2172c2bc56458dce1c6a8d8d1b10481590e2de839cac8318cc8f5963bac7609faa2cc58d28b158fe349868f0f694f8e37587b50d2612ea18fc31f27c558f60588280ac7702c4130563988fe2a9ab1bd2890b622ea402e91eaaab7556c147427b8fae09ea8e1c7b90e4a4e748e18752ac6b1a2434387b4ac671c8c280874eac63040408892c698cf334419a8c6684e302bc13855a38672568a846c6d9211958be2c885d8ac5b1b9437185788ffb10ec3e488af0ffa510a9d7c1fb05e64ebca43562b8f9a1b0495e56298faa49dab13c7d325961b8c358871aa62b07ec98a562583c2104a98ad3150191588e3749518ab2b0a34aca562183ea050a97cd2f92b2958663e39618ac3f0ef420a561d8f9a1de2b0dc7c1087a586446c88db123623ec38087910cb158660fe843d0a9948ce17c923295a338fc1f08d0a955306bc042822c9203162c480867d15a12a761f48aa89513))) (q (ReplayFast.packedGroup 6 0x19ac8f34cc78a6e10140108409092e105c2cb85932476331a39bc37f06fa0dec39b4ce98812101401085390a6e339e24b8cc499b7491c01044098a6e1024451c5391cf91026af484170812339c2558d7a881357a445181db081219ac3d184ad09dd228e1dd95e9080a008429b841723ce336c3d187a50d121cbc6748565143618744514ce986fa008429b85791d12228c3678c9899b7101429b8cdb19d22aac64c4cdb8a6a0084af48cdb082e479c20285371d1233a45184cdb8d1613bc0ec81dd19b658d2674d5e90a6a105c22d84ef03b2077466d87b50962104a45bd4450066034445b492b85ea24aa670c5970c3933762999438906f05b439d832a880b1014af448238ea6145c65147038b6251fa202c4050a7214dc73e440b86de20dc38144058816105c202866b104610341dd837d0dde079c29a80212c6a008429b966f248e15e2411c7a3096e3332335c1e703c214d420b87b510460dec1c980210a6e105cb3787330b2e164c3358aae904712ec272840c881f23cc908440b880a00842058ce1080a102c01086311c5d10161c08823082e0084202837b095612c41ca8cf123b20ef420787170a6a0e9c76b8ced08ee1ed42708ee4881f14dc0db8c63004211d450d84cf1962103c5c7816304024d6c4378ce919b92e3e29b8cb308ea2dac299851b066e3b4c732847f0582359a207c537036e318c29a81bd0e5e471c3da8b6b06b60d7c6388c47074e2e3a202c021082e103c209840519c31c5c6704aab87ba2aaa451c53507ba228c3da84e115570f7c77548a387be33ba411c41710462aac8ec482386fa228c20b84750042208c23884ab004a104c90b92478b2633828f9c5930da1479e31c8393082510160108631080a38be92f8ce1874e515a51ec191022d208e23a88a31c5e008434d8539037a14dc66a84cf147a0d6c1b0835f0c0252046708c811856315413383a705ea208a51ec021114614dc29c8a3d082e04bc66d841307263a24258837d0a6a1ed42fa85790b26479a717c0210a7214dc20b8717147a38bc20983931d12479e33588f69c5f28f41be86c5242d228e01088a30d6a008423a84cf0d161a3429c85350a6e04bc66d963506be18046718c551bcf0b4c6724ce988fe33a2451c4170822476431880210ac2506429c853719a60084345868d0cee10b41d385390a763a9c7178ed701aa116445a88a32cbe0ee49988ef31bce4fc46954e8986fa165cb294dc58042165c1ef83cb1d59059e0b38028999b076c20384f2957b0bdc8f94a33a6be0daa010c5390a6e008473e4a1f881a103c3d5802b83c212ea010ccbb004228cc55e863106fe00aca718a1f248d2af629d8537082e10342558abc946728cc65d8021005614dc20b8ccd0e6e0dec6e291d919d6076c5268e4b8e5e13ca6e2ccbb19e318c45574ccd882e14ec29b8cd10e5e13cc65181db085a47643188ccc946732ec51984750042105c6e28cf1098a392c3d2863909e6076ca3f840e9c97476420681db016e13cc1cf87a30f3216c438d4cf18042371420b802b197614dc39b837b2ce228cc65d8cf1082e0e9c01091e71b8a1e946a584752841371620b802b074e00845198cbb08ea14dc1bf8dc50956118c20686312bb2485a6e2c53b0a6e105c6e28e890819371629b853b098a131c23792c518a63884a4c85b11c5e392c1698dc4a3cf554c67388131af7103420787a52775339e27584ed0f4a4f0a65fc16d267932ee29e8537156e3242519c0210a7a14ec29b91e719ce28cc65d8cb9197e116c2918d969467538c6738021005614dc51984bf097a35ea519c417146228cc6758631198d35ee20b802b0042339c8f38537099e3cac6bd91d9081a076c1bd84ed19d6148c5264d7b99ce3cac26791e700420e9c01585350a6e1e743d287b30c6213acb0a85231af632ca673c021074e00ac29e85390a6a14ec29b8417199632f466284bf097a2c9466a8ce723b21e743d287b30c620514b0a8e10a3cf00841d3802b0a7a14e429b841729c6595465e8cc5097e12f45928cd519ce103c25591e699cf14dc29c81d3157e10ec6698ce705f2468c64051e78a6e14e451e853d197a28fc3c4840f23b212c43d28635242e2c0434c8c550526428c8f39520acab32bc20b802b0042538c29b9655081a0decb38cceb2cdf25442178a1aacab00ac01094e30e7e0e9c67885390a6a1e743d287b30c62595425e845b2c2a3a9c76b8595208a2c6477956558c6214dc663ccc7085a3262923c463242d3a263188ccd085a328a6bdc3cb1d4d33ae20691d909560e4c0ed873309e51cdea8f840c8e671ccc39b8578871b18c48ec4021a9c600841be83a7005633c429e85390a6e33ac77283dd0906286c6538c9119320eec1de84bf097a116c24f8b11196203a401d838d0746187c17b8e89188e12c45834ceb80560df4a7185371af6286c29e8c910a72329c1dd967500420e9c6788ceb248e326425f84bd093e2c4465880e9071a0bdc5808c4699d714f429b8c910a72329c1de8a1b29c600841be802b19e214d420b84ab08ca139c22d84631932485c24484830826359c67581d32765491e23e84831da535ee1ee802129c60df40158cf107be0f847758d270bda01dc67d92472cde112c6bd849f007e5952b37ccfb0bda008467594e3005614d476984ad09ca47fc30c4d7b99d614d429b847d1462) (q (ReplayFast.packedGroup 6 0x51e65e99479181952a69e6860ea8c71e641964f8184ce1784a31800504a532066408f8119020f7c7ba54818ace0f22a39c7d30815515e9e08530a84f00c4a1353578bde4d5aa13c0c129515086035808ea7af4e4c16253c5868e4a029e1c66f028a18749ddc7cf0ce54e463cd87ab0ce52d2e1828b4b04a94d7e133935d860a2e229abcde904ba01e414143bf877e476299ecf2102fa3e42988c063007a092a97fc0a925fe4f5cb0c52f383e613f42a552db8f9e4b5292fc43527c1491e0a2866ca4771bccac351f589b62a8275fc2b9241131ae06f84db091631ac80784af0ade47d2425c3fb088120ee24b870f098915f632585a50afa3afc133883b23a61f8442582310b920bd4a7751f5a6f607a28f3c5f509c20f1a8e3c3fb00b90f0e6b492ed0785458603d83ff078544de2b485610bb141fe270960aa0bb138c0c8852ca09f0fec1ce500f89b611c27f2c23705053f2e374932c9f7b143c8e2465785e60a2432b4ef782aa0cdc0c34ed78c620e542094ed385e64e6275fc267299522fe00388be9d33164433286149d0b120c57f4e7d89b61252736c541272138be19e83729bcf4e241574dc58ac21852420c28d085239b236fc5970c311b7643885150e4a05549ce833728a21d5490594270dba1b7c4204d3b8cf6034ca394cf786320aba0ddc4770b1e2bfa065c03b2cad031606281bb019533c61ab811f103933be0ec832a95cb1f0c5724ced8fae0dca675c73522c11ace21986b2952b1eec54a4ce98ec2581a671c33d06e1336e21e92f324c52b9e12d807915cd334e3e39619087a4b6a668c4dd08d532ee8a48fca92e332ec7c183df1ef125be4b8896f0051333e06a964e998f0f841ea904e99770f841f491a499030f841f491a098ff17b41e34683884218943414c678b9e17542bc424f849e33da629c3e107aa3a62626c5730aca1872615c7a309752e3e5c78f4b07963d225c7c3e12abd24ae1ef892a925f24bcae34b2387c20fa482e4ac58ae6159430a4ac38ace157c2ec4abf842e4d5a555c6e905d92a4615082e894d34e7c0d647dfa55a19b2119c7df0465297e1fd9526812700b40bd8092949b1624a6f92dc94970d7c1ad899197462f1417a8be292cf0d845c6492f86c644da495d19f07c20f747bf491983ee07ec52f481b8c56206a306c5e10c19245e7f28f0502fe3cc247bcb65193e145464c48cb8cca186a451c5430882228a45fc2670aa1228e2a18ebf1b7a0e8c1fa95271d0921ce23e8c3520fe5792314c58d0c52579242fc0d3090219ec22b482390463f0423e8fbc9047122423f91108aa301a42a7c8230aa2153c422d00f04a5208e1108821104e1554477825290433bdc11047958fae19b23c9c51503e64f52335d619246a5652324c1d106f114d646588be88174ab4339440983e64c42202c2b5241105ae2d8839882cf05ac0b343c5807234ea010c02119750bc6445852085bf0ae419542a78fa61f3c368402180420f1438a82df054e1e743cc879b0a7614dc20b82f11946101420486d10f9e2aba204c53b0a6e0bc465184090956336a204c53705e2105c01083c50f361e643ce82a705be1c5429d8ca3080a32643d08737099e1024203815110de2abc0b1816d0f9e2e3c631440594362874246873708120eec1c986cf0af10bc601083c50e2a0b7c153879d0f321e6c34d878f037a1e2429b8417080a123424b8737287213bca558aab06fa0eec0ec81db0b2e1d94a8787d716ae57a425f91e70af2085410c8a4b142229344c882f112ce1474335440580420f1438a82a7082e10143e786d10b2e164c337440580420f1438a82df054e14d420b840b0ece354c3688dc509b613143ce879b080a1022205c2df078a008420b93c51556165c3b2946a85bf14dc29c83c510420b7c29d8ccb081612fc59282f910463202205c5370a720f14410853b19961bdc3cd87950f1e070c267840b18aa48242d182930456228c64095192b1230ac6348abf08760a1c66989310f9e211466b8873066a0c42205c5370a72208416f82f51146320216fc821078a14e429b864905be335c3e887cf1902102c66942df90421e4c4908885122e217c1e287990a7206f40e485371146320416f8c5e91470f1429c853710471f5c47b464990421e4c1e280210d361e3c29c81c90f1214dc47b87cf0fae335c3248c808f27008434d87930f121c12324c799122e246442f88ed0ea20b7e1988339066a2e0463491b7202e0a4c16f8c548817008434d8793037a1e24324864f081520861e280210a7214dc38a8cd48cd71d4c9ae8c5e854f14dc4518821078a1e64010868b054e52ac335856f0e2a2aac3b2950f0fae133cae4842f0f2614dc55c8ac3158a29a4548892b153d20861e2879900421a2c1539439295619ac29b8c9918c62abc3e78b8e8cd71aec01042a78042125c1e280210ece1e3c0de87890a7614dc3358ca30a6647d46688cc30d361f4c3eb8ccf18fe0a9c6338823125e221462f82f905ea2c8cae48c528e6f103466691d88cd70f14010868b0f3a1e643cd8535082e102466691d909c610163b387a10e2a101429944098056104a202c8210402133a1e2c0210812125c010866b080a14dc64c87370c620f1239bc68d0a6a14dcb1a835f0c02338c6f38c4c8cd71024af48405004214dc20b8ce90e6e125c5188cc7242e33ac1dd85790dde) (ReplayFast.packedGroup 6 0x1c8c275897282eb0df41bf8997067214542d3871d0e4613ac52140af84c60a7424b87bd0d360df41bf845709d6293c05789af26964b0c46c88d711c2246c476888502ea265c52183392d4905d60ba895d0eae0be438241758672555cb5282f912e502be1bf837d09d611d43de869b0a6e0fcc19888390f361f5c057897712e625744b289750e464f1c19b83590c4e235447386d90db6263c4b440af8fae0cc41bf837d09d61ef429b81f925be235446b88ed12fe0cdc0ba80af14862944391874f0c0a288a057c1f925be236448d87d70f3602bc92987070e0a1b6c4c785c713ed263e1bd837f183e27ac4ff40af8f360bdc09e80af13be27ac4ee40af8f360d648fc80a3015e46fc4fe89eb13dd25fe4cb897f131e26543ab83590e46583241cc97d0d360fcc19880230ae20cdc1bb825f1352073c196445788ae4f3c52789630d361c742d383310f321ef429b81f925be236446a88d7123623b43a785fd10720ce41b989ae90b71b6436d838a90731e9438e899712fe0d643ab870511ce1c0417c86270b8226bc3ca89948eaf0dec1bf86d90db65a5a22bc7a50e3a1e8c3de853706f60df41bf815303b2076c25d84150eae14544ae899712fe262c4c481f906b2048436c84568eaf0dec3d1837f03b212ec0e787990e3a1a6c2d38757135e4b0c19c88d912ba265c4c5891b05f2494a3abc33106ed16a61938329039e1e641bb44578c5630b21f9c37d06fe169c38e87250e461c7c2758a011486263c4b9833d0eae03ac8ae91671632115a14ec2630d36125cb3d85a92cf603a42ba8563004615c42b580152baa271c0fc872327aa0cc404d81b484c71a6c23a849704c659ec08a829d10723f7415f83f2907359ec2d44743a0ea235a14ec7432cf615d42b180230ae215ac1be837f2baa275c4e384fb1ffe3fbc7df8fcd0d0a0a7417c8fa32d3a097a3a1d67b0d360ae41f945a989f6144450c43f38f7a15d42b185710ad60df4aea89c703f21c8c27d92df1fde3e3c46b8dc311da0f4c3a742638d3611d41bf849b04c60cc415a83f3149e3ffc7df80d50b4e1c8c42d8e3c8b4f1e4c9ea81f912b90fce3de837b06fa0dfc9e784eb03b21e8c38e84bb05da1e4c4c5898112ba265c09086d905ee07e4acc42638f7a0dec1be837f04c63f5c7ea8d491fb63f7428a899312ba4f3c27581f902a607640ed87a30e3a1e9425d841513160fcc4c442638f7a1a6c29b837b06fa0dfcb568a4f1ffe3fbc7f38263060616a44ae898f03f21c8c96f88d511ae23b42d3874e8b530dec7f3837d1fde0dfc7ff87bd0d3614dc0f992df11aa235c47685a70e9e1c8c4e345a79ac61d0c2ef858707a6370c7c782b91f7e084473d85a70b52239a131ca4f0f7a1a6c01185712d5e25ac4c18a0103f2055c19c93c72d3a235c131881511da3e8c0c188392d555abe1be8a4f1fde1ef434d80230ae20cdc19a895d132e5a740fc854904c6235c7d188ed060a5aac7df83d30572370c7c756ad86fa0dfc65f93cf09d6073c3cc96af066a5ab2b57c98306725ab61bb89ae9083189442053158f7e4c52b55c74f0e4a1c8c50056a98f920a2432c56a7851a0a2cb4e89af12ca4c9c4f249e18152029c4f054e9884a1894a7456a58e461efc3a9527583be1ed28e7c6e905d521561698ccf10aa474c915429d81aa0c1414e91cf24e92c5e0b08326881f1604325892507a623bc2074189831207bc58b56a386ee0aaa9b8c43303fa4dc2b50d327135d5a7e146828b2d3a267a2a8c02f0aa1537e2c494df044133be3ea83728c13177c1e98608942f0a7c17582e90f4633ba4f0c9e12d0e285a915c5ab24554e9e3d1877a93c754140fd89e30192028cb4049e3915e278a91bc9fb183e28ea4f1d505246e278a725c37d06fe392a97ac51503e61ef497a93a725bd293e4c98a4f13315a764d7969d278a25f2b4ec9af2d32250c0f796870aea158c2b8856b06f60dfc4dc89db0a7a02a448e89a506ae573c213936d11aa2384b4d8cf10fd2258c08c812724ca270c3cd84baad370df41bf815702aa271c65f89a8ad33575c4d756958f861512527d695149d5a5e4c08c1f13155a5627e8a44a5f70df41bf8d96947f189497d49939326142428a8a3e9327264c27d898ead27022c77b5691849a21dab47c29f058d5a3619b8754ad1707f40649689a396236cb0c56878c7a5a1a3c3c3870f0e4ceab43c37b06fa02e420a568586fe450c23e914ead0707640e881b0ad030dec1be8631082959fe2ba85630ae215acae7567d8c621032b3dc163279d5416a8289428f0702e43c15679840204240d85677853e2aaa439c58b10e5172e2ae85690b961f7a906c6d905f250949068704ace3080c1a381b0aa7710c43028b8290cb07e453388652a415426a9d82cea7f308049fc4f23aa123c8aae1c2012b8559be3b5875f0f69595eb1f8470acab12fc2995653ac160bbab27c4ab093d582e2dc86f328fd3bc63b08ab49a533bc41f48d2896eb0cd43aa450b89f2144c2858b749d570fa41ea8eaaabd314540f9932aabb316e4373947eab8f1d6430a55bf89ca127aac3c63128e9557e2f485eb0f69503e08f82f7281d554e5f495bea77718cc9dd54efa4fa15e42f78280a9c709d419753378f321a62760d3cd1d82538a90fc6e10242487c99b54e38c1e09faa55c07900f617ea1dfc0b3077d1af635886bd0af1)))) (q (q (ReplayFast.packedGroup 6 0x175c3888717003a0dec1be837f08ea45248dc8785098212ec524897502324c5c20b8a1f075d1e161bf837d0286009c2ba82af197e0a4c4fb801d146e2904370812711890fc600e939886d300741b3c7cb2631050e0a1887306ce02342eb88732c4600741bd950521750d9e1bd837f183e0d9c00e808d06f60dfc261814f146a290465d912b0e2e0e948a24367811a0df41bf8cbf140e29241b38331066a0ccc529962b13290d9e00e837b06fa1c9ca978417075e13d46bd40238dc20fc200ec01d06d20d9c3c285750ac615c42b5837d06fe575448f89bf2b9e276c28692a106620cd419c89a912fa32fc0b0852b2cf100764a18367011a0074011801506f6026c45e806302a2053c3fc84c311c6175c86b84412d0218c40ed94491c963672471c0150046026c2b1857106fa18642248f6c917b0054011809b06ce0df472187f986d207ec1b38a1d13c21c2621c87f928610da604689af264e050a1b3c785011a15d42b185710ad60d9c4d793272ba90d9ea82968706d20d9c3c2808d0dee1c248d988bd2d4e25d451584c12c46238a45ed68723661e14046893d129a254c4ab84c12c4653644a788bd12891c26a8296870e12023248fc08d0986258a471c9f714924e8c51b48bda7524cea439d6a1011921a63e985d70e35216eb2284c690731f34ab048118152109c3fc9532901721a441447978f4a1df23c2c01d002a53c23abd1cd115d1c2631984412bfd1c1676c871a8d3f1ef496f408d811a26d233fc7210e3e238a046c38101190eb652283ad145d169e36d82f50e09168689a8f4e89d711f48b344d98f461df2046c08d137d115e5ba92e1258511367b794fc883f07fc3e182f92b3502be3e080ae87e70be40fb959482eb05d47b843f1889a55fa0bac47d1ef1054e44187fb115d02360ba808d028612fc4e14143803a005403140c786921df2046d67f011a10e42158948811b250c3e1808d2a8e0a7439f8023002a07f4a1688db23960fc429484970132107c3e783f3138e26d44be8143011626e4b439681133e028c9b780c7135e054c92343f38f9e1ddc1f9441f86f60df41bf9497089245fc89495790dfe461c439919887e7271c4da897d0286022c4dc9687133e4dbc96889ae87e30234aa3837f0d9a0fb6087849e875f107c21b8a2a87171f0c9e342aba5ae152214ec52325f50a260fc892682a7158c2b5944b0bb10236046967f13b6054c1449687053a5a1c2ba8563004615c42b595d31372462417a89a5046e4aac14f8261276d0a760ff87bd097e043c1988339066a25f44e189b91352080420f811b0a9a125c46c82c911820a7c99d89a485130aac0ff85750ac615c42b595d313a2267c144829c85571ef44a1942d0872236c8e589e282a7276c046967f135e08141b882ab135e512cb4e833d13a21ef429b85750ac615c42b5843729b22374ae989a90e4a054a155c9af03e650f41a3897c853b189c59541c78c5613620bac5750ac615c42b595d282870dec1be83ed075a0e1c220917682370d049e540af8b8e2af2046d67f06fa0dfc05789db023605c40a189b5011a32fc298849f01d2071c52195392d3a0a744d7408d936a050c4ed811b0a2a1ef40f992df11ae23b440a88d510e205c423a8175135e0ce4ab8881114121c9477b94352572169c905808d28ed05d61b1969d0a2a1ef4b4d8174853b14543de81f325be235c40a826314020cf4011857106e20dcc12f81cf28c5098e19b92b6838f1ef428a815703e64b7c46b88152b465a740bac94303e64b7c4708537133e0d6405391f919e204841c54153933e0d64313885b11d1050e4ed811b015e009c00e8023002a25bc28a87bd03e64b7c46b881502e20df41bf893d2d26022c4b58cbf12e614c40ab92d3093d046e2ba85630ae215acaea89db0f7a02bc29b837b06fa0dfc0fc811b132e045424f84f50a4a4b7c5118a4311b2235440688a92a8e28e460f89f9028628b40a99681082a294431081452a75054e1bd837f183e27e408f83570146074c0f087e9097625640ac879b290e28241a096a2828710ac08f81f9271e2794b4e82f30285046e0fc89db0f7a02bc29b837b06fa0dfc08d880b101a22f446c94fb25be105c27a849f022a1d5c4c98cbf279e13ac6bd898303b21e8c4c4945109760fc4461898a8237276c057837b06fe578c08d82f705564f144c0411b83f21ef429b847506f60dfc0ba849f09ea4b7c46c88d512362324a078143130224ec08c81bf038e048408d852513e227b44f984bb0e464c9497286d311ce0ebc0a987050e12168422a869f287d05d607481150282047c4c041538cfe1a7438240af8d3602bc4bc8a5503f21f0c0a984972cf629140ba92df09f228920bac8d91236098c17c93c5135d054e0578a5512f21a6c4cc84970f8607e429b837b06fe05d4b4e89e706b20a7448f826305ee27ec60f8a3b02420fcc46a81530f2e029c4ad415386b229149e7815312b6029c3f443f38f8607e496f851314490a763e181f906f60df41bf88dd278e53ec5228417279e13ac6bd815303b21e8c5178db10976048451d42638f860dec1bf826282eb1f0c0fc837b06fe0be40ba82638e0a494c36d923682eb247c49088dd110a4f1c1b587850666282a057c69b053a125c057969d03fe05d4131895d0eae0be471c898684c70df41bf83392ae214542d382f90e3a) (q (ReplayFast.packedGroup 6 0x854053828712f626dc4e489ad03de055429e801d289627544b087c329f64fa44624209944e250451489c904124dd44bd4a29939228a44cc87f8944f1fe41a38a27139228a63fc83312aca26b2513c20f1452289c4a04a29868e1fe2513c287135928960ee81d51551016e02d9468944705b439d943908de0caa063c7d10d9a031a510c9f9035d020604085f904bd287e05b8028943b0bd462f4a198eea1a2c14c928c9423055c97292032ab11bf621e81fd256516362c686fd29c1063601f818c941f1cbc3bd42738c5609ca0c6c07303191f9e2bc89330bb1082e10587e6941b1444a9d4a0b83ea4bc447f45b58b6a585a44bc5ab0096099c1c888971b5114d629a8022802b0054a394a09802a53ba35ec0150d79172e00a85ca940f00549e84a05802a33a2065c0150195280e00a8c66878b00541e24733802a1cca500c0152ce91f7e00a87de82cf00540b349ff802a29a2205c015081527f600a961293f70054b0349f9802a4e7a4fbc0152c0127d600a960293e70054b1349f1802a58b24f7c0152c6103f600a80fc93db00549a049e9802a592a2e8c0150ba1279e00a95da93cb0054aee49e3802a2c1a4f0c0151601277e00a954493bb0054981415d802a05724edc015242d275e00a949a93a30054a3049c7802a506a4e1c01526b5270600a927c937f00549d949b9802a4b2a4dac015255926be00a91fa935300548f649a5802a496a4d1c0152495267e00a91c882570054095461f802a187a014c015005115e600a85788787183c1e195f72c792676090907a93330d244ec49978432085495549958f4a19ca4c9c1dd24e9115e3df8456842307cc108436f83f60dba471c7bf11c5263e31396a893170f84a13492b882e24aa3e0c7c12119262639794b08cd707fc33549878b2650624c1c69319a1260605b8ed692ff18cc7f2497d81c233da487c02f121d25e62c58e8492ef1f5c914491983fe2462098c13115210efe31a83be92eb00846ad4973804238124b7c0211d8925ae0108ebc92d300846dc49658042388a4b1c0211bb925760108d8e92b7008468e495980423b224abc0211d3525560108eb692a700847664951804239da4a7c01504ca083c963494d83e64ad2108c7bd27610476108811c92930d8c564465b83da196a4a2c2f92a69250e21c9348927b1464a86493b83da299a493c2f7290d245e3e29566921711dc86348c59382238491d8cf113450dbe143836e8ff31fe41098219029e0b12408c219042a473a3d8c0211cb91e1e018946c86ef07441bb44278f7a1532186c20524cd0b6e3e38810841f083c4ce88c512421112107c99d05b6083c48b890b084e24844aa420f92822674186944f0f56083c3ce878713d249943fc4787933a0b6c18689271276085c10a944f0f4a1ec43ce921506c2159471387f92c2a1e1c2608a0e9277513c10b8215127309f40e99400924f513c10b821504fa074c3ce88c506f22832186c2db03fa2674493828d263626741868927051a086410b90a9060a421a493c921139d0c364ce82db061a086410a8217289e485413e87a512722812485c8c5042a085c90a8a28861b07f4146931b0662242c4d342db933a23145138921148e189429e8219042a085ca27827d12a2245c3d5879d0f4a028c0ed81d3041e0cbc4fa8a0305b60de450842db86ae086410a8217051a1f240fd90a9210e41b4185830d05b20b6c92c4921842a085c90a491f869a59e248bc99d118a247c48b8950923f2674462843d0852289a48bc4251295242e10c8217064e0ca40ed87a5157d21060fd884091c70cd45c948c5817218f455f45358a6a24da45ec5650ae618622a7c04b0a9d21ce21c96048c930bac174879b0c91218e08782ca86d305b41b4481b8432085c1a192b08c6f18dc142480f8f461e6c19e939506551fe6009801b00c51d5e3ab94308f0b1f0ca9446a7895638822bac70f0e2a1ed22b8c65f0cce58d22b5ce210ac7582c99643f18b1e160481243afa1c643ac7d78929203d0eb61d683dd0796436a1d6d0d907a243921bfc91725810df67ac916302fa3f621bdc1f303e207bc54f43698432085c39d832e853b07cc28984330116304a0a1c4f309da1cbc299411982721bcca9f408d9e6a0fa486f40278b22185200ad67f011a00544a180272d3e0da4b4e408d802a10dc21d8952804f00544cf8943014e0a2cb45401d8bae092a00ac9d1011a005400e80270e7e21a43d5808d0fa6158c2b892ea803b0234363801d146a0e04510401d811a1c54013873f002a00742b1857106f6187492390ba804f009c00a808d028600742ba85630ae215ac1bd89d1134a267c4ed87d322521b04b2284171386206c4dc96812b9e074c8d189af2a0a0da2013c015011a5a1c4e889b913b61f4c3609645138626d41c38381004e0a744df4027802a023400e86f706f60dfc897912b0b02009c36091310cf61a9c48587e10b920dec00e837f225611f42d285c320e6090c817402786f600741be91272d0e0eb45124015811a1c5c00e8027002a0dfc08c83af08ea32ec8dc9685049252ba1d7c08d0bae050c4fb801d146a12f42618a37149225d40fc921f028602342eb89f7097a28dc09384c312ea292400e83a3227a41ecb4c8a52823302342eb814313ee00741498119146a12f42618a37149225d49e481f910c6203c1f84119811a) (ReplayFast.packedGroup 6 0x3a1c1fa81df1c763a5c2c5848924020ed4448888d1c3e20244758eff1cfe034c33d844f01ed075e2a185411d0e042c1d1853f07be0f2c7488edf1ce5042e08583f5163636f2085c8350a82042c4518b1b1aba077c01a8ecf0912075c2458eb90cf6266426686f728b226124cccb1b106a357408588a303ae122c75c81df1d9e04ec4948985849236420ebc8351aba077c76784890b1600d47208541098e4abc09d86f71a763ae45908e2503ae2bcc12382d31b752446124866c906b042c61788a28f5b488490947a7912623d46b2479f906230da385c67d05a653d48ed94e08ab333ac2bc44d3803e0982252c4970a55077e08588a3092e077a212c893116215621dad2011112214c068867d29ea162c90081e5111a0bdc76a43878b0200d41c141e5a40200d425241df8e2e4aba0ebc6770cf619f494a8e2882f3143427b8c048217269c5ef81d7106a14fc4d3810b03ca04844d984d302f213d43d3879f018e1b343be8331070e1f2c0ef9344870f51f45ad41e5963a2b320efc9b30f3e1e9c27a84d30d9a1de43098611134e0bcc17c81e50f5a21a44f18c4883af042c0bc89a70f3e1eb429f838703ae28543859277076a0be421286c710d1075e08584f503ae077c4c24387821613d40eb81df12220e1c4c2c9c913890e1e4d384f503ae077c29f8543142a109408a962903620ed419883870e4d247e08a967092232c9c085c10b130910966558cb4876b31bc27d8c74870f324c27d9189191d042e4d384f503be14fc085891f1331042e212813b134e13d40eb81df0a7e150c23a810b263e06c49288b1b0072244404d9503195e01946ae8e9d1bbe39e42f3834d000632943ff8893070e0ed24c2c42502f2269c27a87a703ca1e7c3d684d3136626142618b6f139e27545ad82f516a21b34ae482ef0ef208fc4dc49cf884a269c27a84d313661e9c4e780c716b5273e4d984d309ea1e9c3cf89cf066250324e7d189139d05e64d3817917bd27564d989d509a505e60bc8425934e14fc050417982f210944ec8115142b269c29f8999194e32cc2808c9893b310940bc810902f210944e4c4f50f4e1e7c1a681150efa1b0494c49999332143427b8cac9333327c27d8c968e172c545874425934e2ce20bcc9a709ea075c0ef8179035e2ce427a81df03ae05e40d7870b0a7e269c4e784251332150c0be843f1a3d26ce4d3853f136632cc653850916d526ce5088b7109f62da24ccc4f503be075c0bc81af139e269c29f854313921c2e4d38bde82f3269c5ef817913661c2c4cc89a70a7e150c4e789c9884a3932385c7a70f3e13d438549b382f226644e48d729333269c5ef84f502f226644ec853f134e26ca508c4fd0a2a32b24ecc7a70f3e3a2c3bc499982f214fc2a1925109ea1e9c3cf8999142227647574a1182f2266450889a70a7e3142508c4f50f4e1e7c76e89d993921b343bc49d58f4e13d406349c9934e14fc92b89b397ba13ec5f249999332121429f854317e5266629f854324a2269c750847b17b105e627a87a70f3e186c0bc877d069a134c0bc84f5294614fc2a083a127a510962128b6d09fa32a2269c9a70a7e26641f7c3ef0a1e56c21f7cb6909ee2d921d0c56f0ac218620bcc61b0bfa14fc2a19251134e13d42a081d703be165c3b986190362159c2b794a327fe11cc1d081791ada26cc1f789a709a613f459c43ef934e14fc5ee417989ea075c0ef81b10a7e150c92889a7139205e46a88e571cfe05fc6da417989ea075c0ef81b1139e0fbc0bc49cf934e14fc2a18c8f192213f45b141798a86393427a81d703be06c40bc84d3934e14fc6538b6b09a605fc73041798b82150c6d289a70a7e150c2698ca916d2323c3128179213d27260ef84f503ae06c44d38d571367396c0bf8b38934f269c1e889b2934f3bb44d349c5869a06c24d9cb1b07ba3a724d6c00d29d9269e29f854324a20f941f38d32933314fc4cc8b7716d613fc5c049998a7e2dec49e8c98906b2df45b346e18dc24f242b684a90d0a20d46d449418a22471240dc4e12b7d1ad608f89448d5b1ef49a94577aa9a08dc3518227045204c42b9c9c1140d15b6370957e8acb0cd4a974377901e27ac176879906ed0b7e15f82de88ab1b1435a857886d307dc3e28f6484130d6c3eb963e803b19f42c287490bc21ab448488ef10a62d2a00dc0d308fe1152009c9410ff200741a6897b0026007400d881b134e05543fc83310aee15942b9856d2b9e1f2c35989b2803b004c4ec401b8ff226644d64013841e006c4a0828b050e273c00989ac8037250400d89b306d21cfc626801d04121f5c8f742098ff2083c4e79241068e25ea00dc41712820824009801a86d326b43fc833112c2272200dc7f9066215dc2b285730ada26ccae789611359004e00d80132896018a104c9cf0ff208244bd8347041e189c3fc8331135a0da44d942098412083a4dbc1fb151925862198511261d252e3dd860524bd251e224841288331424508401d803a1064211842f142910664a5801d0832251a16dc60d23aa527200ec941003a0b6c4e446fd814e0a2c37e42db936e083c14581fd05b5231646e961886d318147fc4209a48226ca00ec941003a289c10489c912f60da43fc8331041e13f44d68287261d082600e820886d3269c1b489c484131fe419e89a6803b289c4e782091282083c1ac82190426))) (q (ReplayFast.packedGroup 6 0x412eafc913b07c23d3a81bc119099940be579834e879f17dc12e43cd879a0f3a812c3e92a1540063e985cb27b219b438d862d08a93ffe15882ec9ff316bc37a4ff3847e3ed27f7c7cf0ef53f9e79d83a51e653efe34a82c69f6b184430989a31d153cd63b085eb0c3931ce7da83a51f55102e3e7861308152c4e1f083cb1e692c0e01a8f8495ef32648e28c6c959b2c4c5668af716052b365668c72867f51049b3833f24313e3e2e6865d0cca16440098f8f0af13e8e258840c9f1f17b48ec8cae9ef7388c9994f6f8b22187207bc35b01ee273c24f4f69817247c47b2c44927e5079624481e49ec31f0c954942c9eb30b2c0eb834e9e1f12fc37a8e57939e395a785c01f04b53bfe25b844e9deb17ec2bc4ef180fa0982726c58b0b1e161c8344735865e1cd47264eed80ee1052771c149013d3b762c8962f1bf21db43b08a149db30a7c1a74ed78de6277276ac7350e72280a767c35d089e39762a08e5c9d6f1e8c75b4ecd8f5e0d740f184bb091e521424682ca9b5b36b45164e819dc60f447524e6f9d020f447374e9b8f9e3a6c22744259f9244e47a59133084a44ea764cfc9227245049008ec5a5ce293a75ec3cb1ed105a60b4834e9d734b3438d86e904813ade2fd8e229d5f521424f4307a3020c1c1d1904a9d431f3c336416985620cbc0b4816513bd027e4ec809e9d3b1bfca6e4193832627647618a3a9d3716d41cf86eb13713a5e4ea928a9d233894778839c932b1e644ca4a438faa290a4e4c05b073d1dbe40489c88ec71d8c3b74d3d9a7a074cad9856713913a2e711844e9d0b115438d4c6b802e31aa73fc6e9107139ee3e689be9cf31bcc2664e77a7525092523c485148d39ce5238489234d1196232852a9cc317ac72ec7350af131ae0068c6a9cb739b437785789b23070414e4c8590b6133a61ecc3d1b22321252ec1f914b9395e4ea849e9c9b1ce42bc4e4ba34a1bfc8d04e418082540a71ec47f09123dea71dc0df251530e6789847d1e1d1dbe3b7844e959b2b3461c4e3987aa3fca714cf1107a63c2a61cc2f7187111a6234852e959f4fcc5674e258b6a0e72711c6f10dda15e270fc7331c0b059c2784de784c2377e2b782ae9bbb17d42274dbd888e45fa6ddc4550bd615d26dcd037074a40ba6dad35704fd36c62f78578896b12d4266431d863a01f46f44dad863a07a26d2d1af283936763b0876d089d366e4fb877e9b230bdc5844d8f80f202ea6bdc8390c3535ce10081ac9adb1e843d9866c9acb0684266964f099d358e8ad9165074a455a6afd091074a423a6aed0932139356e30e872b0af1355e3e984551aa327c438d4d49829205340f44d33aaf23d2a68fc37106e6074c9c04d1d8efa1e8c2df89a299ef28e4517861c8c1f183c7b64ce998de1e8c41c4cd1a562477455f4cb5a3c609fa656d575289132ae3fc81db03a627bc0d64ca98f9e491a652c7f90f9e27943364b6996d23d72649c22b0c0226641728a390af1323e29885330e6654b20a1c1430a5931d611489dd0af21e8c3d585fa98df1b043e6877a8ab31fe4114855898d700644fe4c6783b6074c0d84c518f461e6438d4c4d834206540f44c49939e26641664c2f8b2e129a616c59716a21872609c20110dd2d4630987cf0ae21d645a84c058c2e17645f4c9f10f692df63b289ce96f72ad4a7b4b7599da0dcc3ea85d896df40445b6c14b02a207a25b4c6ff1ec12d9e2f5853e96cb1644a5f85d896c71154aba4b5b93b2026a5a8c8090af12cae79086ff1e492c9e4fc81e8900b2014a224b2194e629bc17a8a82963b187c25d4b1b82ce13ba58ac79b0f5619c2094c01901ce04a45434b0f8bbe535a105c04b0415153e133854e960f00bca10418b8bbe062a3ffc10f05911096069817d005a10943ff80f896033c5c81a817d1f0d2bce0b4816500512b9e2c8946a959b0bcc17c8c48959351d486b4abf84521872554d24507be0f2c86f4a91a71a4db2534c627051623fa533c43906cd248e3e985d725a92176a7d923524651ca6059844689af398c5504377853e0cf41bb4313897e0462005c72903e6152446a88c91246055c26b88d7102a21c446c886106aa1f0c94b92cf06260c446cd806b01da03ac08e945b23f222ec005885d282a333a52ac25702d24dac1404a538b1e45f2142c94f0509294624991d6949f19ec00d4a498b4611ba523ca4708ee120c8004a47ab4a401a522c07d03d1290e374871a94831c9419b87928d131b4410f86870d121984334844e843f583c36842098b12087a07bc0f70411016e07b805a8b6b03dc2da47e781ee1f9a2b8c0f70ae115d607b8574947703dcaa94a3981ee557a51bc0f72cad28d607b93f8945f03dcb37467581ee19d2516c0f715cd28ae07b8de6945303dc6354a2781ee4f8a50ac0f72c2903f607b80fc93b303dc5f449d581ee58fa4e7c0f72c69272607b91b0937f03dcb2449b381ee531a4d3c0f71b59269607b8d5e933303dc9c440df81ee037a4c2c0f7137d24ce07b938a914703dc938483581ee24ca404c0f725251ed607b89a48e1b03dc386454381ee47fa2a0c0f7245d14fe07b91e0889f03dc3da41e981ee07a21fac7b92435077e3e785d70d8220e43d186e513e61dea0ebc317053e3bd2085c5ef04ba020498e40f7906a03dc08585431ada549c1d18d5081ef00d408585410a7e150c1d183a703ae) (q (ReplayFast.packedGroup 6 0x182c91082089b5b56cc6d652eb94ea10e45ef519f8962467a60ac3990736159c60a4d9b87be3dc423f8f0c98f7004c6cd4c4f989e0bcc63d4c3b85ee0be461d52e793ee488a972c6cd24454b8e24b9292a5bf1f4c96bd5c10cd94b4e1ff81e8a5a3476488680b7073d1d06577874117a94b3e56382f316654b2e9658a58a59b2f541b38c0a8e871ef43a1869ea597534c5394fbf9f7e49f2963c5e129bd4b0625e8e5727a53bb60388eec96c310ac53a4b4f94b22a0c53f940314dd2b2e33795930f2925264a48b4f15960bdc5b052b98a223af295bca7306ce29fa43cc5e110f14ad603d83c6933f0bac1748e2303c217b44cf52b383c2267a958ca7315060be452c52af80f607a2956cb7d0eb216d48fd52a9aaca4a92953d2a707ce0fa48a652a79ea60f947a752a5966e022c53952998b7e3b3a94bd51715c5295e0fe81f314ad4a5624c8497059d46668cc82ce8d931adc3648578a527273c8f9527d858e52ec167416b8c66248202bc05702d549d63b8861aa2670f6c899480ba53e24cc94143018602202c1105271834e0272927c05d249d499e1029384a4bf10e417a8366a4b74eb420a5259a6e647fa929c9b30af1493e2d18399292616e41774ec3873e005c761839ea4974de42bc5245867a33b28cfc44f0b6a1bd2357ce2305d51aa606e82ae8aa71abc2a986a8947b126451e510d93b61032881d103074a44328c2c7bd1a593d9e495919e9c4f389c7b39184927b24f45bb433997f62f2419c8b3c9647544c5914f6787ce3d9a69ec1d91a79476e0d1819703d144d62f6937a9d6f059c2794e738f563ada06ec0dd23b5291e5238e729e931ebc3d0871a8b4344d42d083d11e9138e60bd95fc9c5338a41f48e38a43f165c51c95c6a10b17c41e04f3d88ee3ec279ccf3907ca0f9c79e4f39a1ea0fa479c4a9d953a4212046d21f01192c8e5918f1ca48311fc6e14ddd8f9a1c6a2f8c5f11bb948ee7d984db21e111b626d846ca317462c1ea8f78a46f1dcca874fe987463fa291ac145145d48be3da8d9d0ff1458e1af86e91471393e68583e91c9d36fe1fd8dbf29ed3a2e1af8e8a9fef458c7b9817b1fed48b69f9860e9e2b3c541ea901ca43f0f4c1ea8f3ca43735046f883b589120ed290bc32129a20aba909d2ed25061e0a906c6e9138d472613280809db30b3c76c82caa0df17dc18f91c904c13c0e0188f029f2f3ebc24390ea921b2f8c56f8bc510ba2f7a3f7d455011e1fbc4864c9b8e1e1c5451c950e98473e5c23f906e961b3264553843d1935195e6118c9b18da311432b8b0ca417575c30d520393820a0a88cd119074a448a818c8090af137162b78dc49e7f43841ea8f3e9e2f40c41ea8f16a16742cc1ea8f2e9a7b07440d64cad8bae32b21b4c2f906d128260098a088caf07dc32b49ff8ff227fa07ec20101f929a613a8d3c943310ec5344a118a262842503c4911431169e3e285a693f71f149064921a89e281a43dc92113f51086210887a920312244804a9d80622a724f0c6f313c126a600989a8a3ff07cc9164a558162295234ac7c3254910a6214930a864b1a5419251fb8c2618440098578901308ac4044d3b8402493a119c20d046512062408d3a8caf189c32b51c3805e556a572c35715c9405619b91c2938f40544e349e58ff227928fcc48d29192c4e58990d907aa3cda77ac0131de91d5e21c8756a3db3f242449140a3c72afc12550b1a1620e8c85a4c8987ca439263ccc790f7a32224e1c7f9138635ca8c2ce27230a0f547b94e2787ba389a66cccd91e7a0f7c79b4cd987c20fa487449eda02a27b261ec48f091a0b3a4a2d345128a3362509ca131879478684381e8a3b703840f44ee99dd20f941f38d2e9dd33ba41f48d24a3af384c1f48d0299931f4c38d4c77854a0c9a519c7bf146531966648c65066a31da8e6c22d1891472619182cca38b15bc2fb8ff9089d3bd64da8ef4a37f14448df48f7a80a23da5b8d5830a6123de47b850d0a1e2dc28dfc7bd25c656e275ec7bd0e86152a713c3e11d7935b695387849373184c3e789b9134639b22e5c5d71c4e27cc71387cf1ada4f642e58cad106a1af28d8cae918120be45e7514b874a452a005c4fd0015437e3e986731c4e437a7f9c7cf0456180410a8ff29cb7396c2275157ab4e3002383c7f90b8219944fb91570e0d3ed61af87cf1f6a19c28d7cc11066a2f0289cd13915b9084619b8210a34f0cd49a251a18a26151a3bfc7cf0efd44c68988bce8f5b0f4c3d6519985960d0c1575189a03e0eb46e15181a12a2fd28bed5c517a9459e26e852aa2bb32bc85a515b86721c9a2adc3330ab5455e34d8feea29327d438b8feea28b168c5e5513d95de144456f513995de0cd456d5131ab52302a897c101022200a2895c10d01fe00a2893cbdf2aca2f12817c9f9205d27ce4f986e51071437e316862f16c5202630088088a83159c2b786f50a81436e2da89c8a13f504c0bc8bfaa12b56dc84a45018a023002849c673212318c4564508f82ce13b24cfc1d90106267a846c5970da10c9619280e1055d33ee40d8cfa849f093c11644f18e7613c2843c1671b3d375e6eb88de802b1f4c9c880150b2e1c6a83dc34f20eb0a7c999450b87de329c64c850316d50fbe28583eea0e7273c3684f1b87ce0f8475d4f03806a3c0a377c6ef0b7d13c627884f309164a2a663ccc71e35) (ReplayFast.packedGroup 6 0x2d0cab28b36a09341245e8544f8a263c3a3f1c7e3166d12be2578e3a98c331845ea5417978a55245f0530d978a4c345ef484584ce012c422423384ce012c119468f8b4a08d22dcc4b70b721a3c37a53ff8f3a1e943bd521b8b6a0e7a8c0cdf324363852274c07f09d2264a3f1c7e3168944961b28534a1872fe49c74c9da18e43246c590c291ef23dc287850d169131b63b3875b132531166228c9d05ea31b20ccc199059d447e88f847d224923de605851b1685145e8c088f70a2e2f7a84fd417213e3002274c4e9078d1cd615a8734a43f0bd45e34de797ea55945e4432180fa03741908de6a04b2d7425d4eaf816a4f3a1ccd4810731377e75782c88fb740943ed4c598f461e6490f4b5598b22d542848c54862f0c5c6ef95969e1f30049ff8bde9613186ca60917088432f6c5f18be108422f5a52ec1e901ba3c3a48cc91914b92a7e48c8b0903ea2a7aa20c1e101ce287a9ebc52503692c2648c8a5d1611106620c8c0094af4f5c531498d94ae26324d8cbe5167229d44d88bb724b22f7aa1fc72722f92e565e682871729509eac28a7ea80b02740d08b5a9fcb05147f29218a27b08dc9e650959e362a0a823c14524320d842274f1ba08e303268dcf1b1a4a0f7468d453597962e845e6853517693a1689e8ae894bb07f452e4097802600a474280968a2f425428b8c0aa46b43c491a8a46a7af29bc53e8a7f14f62b945415395973a2cc45c48211172d4e3e5e4872717e9448e2cb90728a33146420a4f7b9ef64bc26c8cd910d6544762778504970b1ba4a024b818f364e52508d123074e4472282ca1124922dac5c285051701479611586010cce197c8f28a2aa42f113c2df87329ef708647bd5203a1ba1bfc79f51e5847e086213ac2751b1d47164f88cc8a0a34f5c167495f92be51bc8f28c7e9e3f3c7c8284c9b9936530a742c9f901cd2d464088e8494d718445a84a11942229aa51ec0d714793c3e03e92169b63004c90141df8ff2077a2bbc0130aed29a631c938e8be7076c53442798be609e26b2c2171b611b863cd8f0e824f049c37046dd8f7a1b7263ac21318e930b61008d64842b08546164ec78afe3b1a766c5f32389005600a866e81ef1f5c07b4e858dd23a12649c35f1d992d4610a8b508433086464946898b261a22505c43b1415102e205866e93c7388c4f1409597aa02546074e619cc24fdaa10ca570a91507660482111781506e5ce8a850516303aa0cce23280950563cb9044a82744840c0817f1e0d4fd61418db503b64a320d9c9f90365044ea9581e127e9040e0898103005150360bf90c49fef2cc41458b4486fb0df47fb51219f8644840be8f44a80b4acc1765401978a55ac5f0466b966e2d0c5a2866b14c54ffe2838b42a7f3022c53c537595ba0d9c5744841908229e29b5d4f3013a4e5c1574be789a6113a420cbe717922fdcaf88840a55f051413f9218a33f29fc603828d179d40ce3b5875f233e28ba52bc1f914ad3bfea54808084f309e4ad94d9f9b3e4abc63f4cd7846e168a5bcc94f13820a024f1d2b313c52d763cd937496a72d4c5bc82f516b931760968c339c46278a551ca5b0116252254dc4931dfd055e619815702aa0bd462e4a6ba066335a532caa314ca2a6c1998a6a9f2f079c3d991d882bf074c9b5408382be020a5c1cf9721c90df65c1837c8337123caf1418f8336063c4515159a2b20e948b64fe9874e3fa2820c0112ae5132ea9184ca9d03370c8204e6f9d020e9473753e3943e104a9eacdc3203d1a462dc8690a3e316d4a3f50f39af20e6e97690f2816b47c405a80b907350ab64d482ad04f943ce879805d0aba553a9e9c4912919335e659850719ad2e0e0bf81811e1928563ac876514291e363c68b8284fb253c13e53d183e615327f6cf0d07aa3fb277fc9d51dfd4f3e9768d690f054f2e24290ec8a3302dc120450b832200321f7c3ef0a32142a879d2ed00ba26a4879827ca5a70a645235061893e390c83092d2a6134f2c98490e4a7970f9c1ee8f36a78f076c0e981aca767253c14053b180f635ba9d4c35f1471287e0598a1ea7470154209539f882602cc63f47978f3a1e5a9ccc0dd14554e563ce85be89b31e6c26c539182f63e42964d2c91dbd4e3e1c986eea71b4dec969538ba2120f547a14191833a06440f450578b5e28ba77fcdd909ba3bfc49e4f1f87aa3c7a792d0571e4945c64d1877c927b275494844eb89d645c2285c3ef127a142a349c79b27150a667318aa106520c9c34982988a33142c27f8519170113b60b184ec801b0034a5b538b8f461eac72d506181c641829c4c08b01894e1678483d51fad415e1ea9056a70300c478e53758f461eac3d78e5a9b3f17b46cf44d789ae52128f0c5ed07fe478278cd0411f1205f478c519387aa0fa48c94bf1853e41d43d1832897732fc45e3833517714dbe0d081951475134e2fb832309a628aa71ec73309e530e671e8c38a6d7076c0f390daa6b71f3c96b52a9a5524d2a278c16d106e0a94278534b94fe022c5a147018f8654743e18700a69304bc5135345a79a58da9a0d4850e762a8298fcbcf18120bd45d6531b948e2fe298cc9a30ef54c3e06881e4a6171f3c4f2867098f71f3c63d530397164bee17a8b86a5e3388c9964bf9974e2fe417a8bc8a497143c6db4a4580f22912910c9cf2a1124ce215842f14fd182e499924a8413)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b1c374842d264e108e5318b37051a108a216c1b7158e071c73d84c30e621cbc59e8b35168213dc49b94ba88472cdc0db8ac714c62d24471907516690dbe4a58b38861f1ba49dc42d59daa2d420dbcb4303f2298c0db8b45086e0dbc5a487bd269e236c8e586bd11aa21c446c889d0a6e04ec0e3842d051a2cdc310891d28e61f54a0f8b330662074c1ab904d0502093419e8b350e4a0c3c16a88e70c4a191459d83a9070a108a216cb4303f2298c0db8b45086e0dbc5a487bd269e236c8e586bd11aa21c409d841f1a5a032459d81c1227a4bb4a3b92cf049a2cdc3ea8e2f06e62cd41989368883f1ef435681c5268d0fce47b8b3c836f0fcc5a3841f167e1b9c3e9926b16860dbc5a487bd03f2071c9a788d711da21a434d84bd167a23dca2485fd0e8658cc3928b41036e2cd220fcb4306de2d243de926b03f2153446c880d14c618b41f98b470bae12843e9813b083e1b4c382441f82422d0c1b78b490f7a49ac0fc854d11b223042548385083e2ce4288844114c6236c8e588d711da0fcc5a387d324d62d0c1b78b490f7a04ec0e394490bfa108c59888af166e33b471783310eaa2cd2211d13d24264b3c7178b36883f0fcc5a381c72bfd0fce9358a6316860dbc5a483f3167e107c17c854b166d107e3de81f90a9a2364406862c87e70fcc3798b3305ee298c5a1836f1e062d221f9cb430dee298c09d83f3166e428ca3b8757027254ac59843f38a962d0a1b7c36f2bae2cda1b7cb43038e25ec1b183f306de2d1c20f85c124d64d941b3872711b210b4198891b0b9a1c1c3c28fb51665107e935836f168e0fcc5a18367133a2cfc20f94031665107e1b181c70aee168c3f18ff319510dbe1f9836f097a2cfc935899d16850fce09d81c712f60be420f436f968604ec0e3897b14c649acaeb8b3726ca2384442836f168a19ac1f9841fa59e2d1c31a8e7a86df0dbc2e58b4686df49ac5a18b3d2bae2cdc9b288e1110a236448d87cb14c6071c4bd82f9246654f420f836f06622cfc598836111fe184430989b90d2608ec21148ff8f9e491c38392288a97152c59c46bd96623fdc943462182762d1ca3b8621123a2cc231ac72b0e5a280c73f462d82425882310c0a70c4e0a2c505442d968a2cdc1468a628847269cb2041c79686108c5a286311676298c0e38b47028a52ba211c423038e2d1c0a2862111fe241446e8a632c322d0a0e3c1c70847108c59d8631168a10b459c44238846298a0e3cb4312f6461456381c709ea18d45a2862d11ee130c59e462d8c5e18b43d2879d0d7a5874309865d1aa118d68c28ac714c607f40a2879d0c421eac4bd86352b76170438d84c113d22cfc97f8b3a8c6b188453181fd028a28320e3d185158e298c0a2879d0c421eac4bd81c7168a4c842e0871b09822cfc97f8b3b0c7218d422a41c7a30a2b1c0e387cb264e2cda0e3d185158e298c3188b3b0c662cc40fe81c72977130459f51859686051453194bf168a18c4a5d8b3b230a2d22506cb49141a2ce2a5fc7c7028a586446d91cb297e2cc431e8d2d167552fe21e81f9250d52ee5a1814512f618c4316862f167652ec5a386bd0f5621a2a5dca63295f1f0c696526b9686428ea578b388a97575c5a490a3168a152c67650a3abae252c5a44a95897e2cf22a5c7c30a22298c0fe94af0a96235c4768a95297617f43e181fd295e152c46c891b0fae512c563926b16624b542e090a3123a2cca935c1fd295e49ac2a554bb8bfa1f0c53181fd295e152c46c891b0fae491ca2585c1158e428c599837903a625fc59880a707d255a254ac3310eaa52da4a5c5110f7a52bc53181fd0a96235c4768a9514c614443de94af03fa152c46d88fb12962cc4a39c91d287a2ccc56383730faa51ca54ac331152a52de19e8b34a963189c59854af8866298a781c11f0d591b7e3e187bd18210aae2f686de828307e415581409a2f00dc7814b67a08a2d9c01346479d56191c68b4b1d8dce2c72a54d57b15d14ea66e19018a06b370c81a50b9a03242e4af790be9c8b342c1f38e44908b16ac422504f8e2e087e2c9821e9cc3370c8144d9f8b62413a1fbc03b07ed270e206841303c2367a346c9a90d0e1a2c34685d704921aec162803b029e132e26580629353175c2e686630cca1fe42cb857923f61b44744837313520274a5486d314720d841af8f970492093ca7b8c53115a264485849a9849217348fd85d70b2e1b4408a8d650ff2398433286631d1215e432e82c5048e26a44e194af27520abaa57c9c30ff21ebc51585a305ce4b44a578039135a4dbc0ae8062a95f125c54b49c3803e006407094f313864102a54c5d70b82027434d949b092e389aa4dca7517c63d845ef54978bde085c3188e5b29264fbcad980171d361052a49c0b50f054e8e38b86889493292426b4d799af24e8c1205487995e4f524a2cbad179e047c4a250918ce64f0c8485481ab5a37d29efd27f0d86390ca0192f69c872e1c5d0875714dd32767219501193930ae02680ba924f249c9ef95208ddf12ac377476f8f0610540ed81d303c230ac3b746b594e629bc54186b514b151f60ed944094d329a44dc460b94d21cca166c2cd18920abc3059285156951de5638b43166651cea018b46a8d3598c282418383de022c0c153378f364cdaa31c7c30f8e3032a30c3d11b85516e72d84cca8b3007c1528de8a8ab) (q (ReplayFast.packedGroup 6 0x21dc603418d8486063404e83d705920d1c2f38e410b51179e90c90ac8b5342b40a2827e87af02740c6806f222e0af40d3910122261e043a693c5181e2a145ea828d21590c9e124866e831b0634164804100de445c81d809b013a3904889807700e20d1c88483d725de22b4856418d808201bc88b82bd2202026c04e92711c8201dc9c3964722262c5c88483d72a0101be2d48f43008201bc164891719da4f6c88485e7220238d40c694f3013a49c4a818327022a444ca8087cf0f2e4c0451b8d8b2221245e2d48f43215a09b490592188bcf0f44938911280df16a47a18041048642b4136907127e2422c48b93db2212179c037884526fa441248bc5a91e86090c83890ad04da4fc484582672076444c46990ff2556252c13d8937090a130ca7f45a9a15a251c48b908b0bfa25ec1219071055a099c90c85a92bae4f149ca497b928e245c845894b8bfa0924121911520e20ab41339219173229b419e8349068e19447fb8b892836222c5cb4947922e02142cc8213128e00f4121899e928f245c84585990bfa43fc10989470fae560401190ad2bae512c676814511a605f48898249048641c44a58e2f295219cc90a8267082e2e744458b889297575ca0f81cf238a31442f68b70928f251c48b8599042642b44a585d7238a17b488483d51159252e8568145048609fa4a3c917211643fc12190ad20e2099c1568937a60649fa48bc5ef157e24dc48b807d003e089c6d79367048605aa49bc5ef2b41245e9f788ff84860ab247dc4db1ad123e67e0838710460e94a4c910491ef0e9c88748e380fe2dba457ce5b2435222e39283372bd11f8e2c98717092e1c748f947c180d608bc47c937e8f230fa47354785a7fe3a823a7c7f90f9a173c2ea93188e871e6c9d3471d8ece1d6c4e792528e0f2a9c21c8c988e0b2e345f0828b14e91bc625890da8d7b14ec29c8ca0863f1de418f872d0e56280a335c88b0705195685e8a9d1e5d0c7e6288778844b00bca52822484f30c7c13c844e8c8b51b447c860c8c6b1f5c96a462d83c2496a310d3f917b114761bf8022864749f416382a5064626ba27bca1f13da1eacb0584148953507460841478a3a144c60540fd828e03f222bc7cf0b261d64308865d16fa494a20cc593089e27dc83943f9a3de32ba1f9c14528924862156c599055a0fe46da42ad844e166415685ef07e618cc30c43f38b320ab42f7892102ca51646d78abe86df302c5e7931f083109b6020950300821664a7983f92765071e55a87de836f08ac9e64023968649ac0db8ac714c607f41848b4506de2d2421388db2396008c598944b115e2cda011c309168a06dc563802328962cda011c26d14c607f41b78b49084e238444288d711da236448d886111820c245a2836116662d240db8ac714c607f40e38023168e0bd436d85a71bc6317c34d8b3d06620cd43ff9065166a0a4c152822705ba08ac4904023836e2b1c5998b490f7a071ca2485fd07e61b9c59f8b390a22115c59a84c300450fce0db8ac70fa62d240e3844f10d21c7434d84c307e61d3a136c4a9166e06dc5638a6303fa0dbc5a4842711c2221446a884306122d1427b857316620a1c05388e3166a2fc450b824d045609b22b9c23712fe152e0988061129d13de0db8ac7166e04b45318331069e515414f82870a960ba2254c1b7158e0c24a258b44884718443098c3286df06dc5638309168a512c59b84a906ce4d9446d91cb11b2246c531836f115e2cc21b7c5cb168e06dc563944b166e0dbc2e08422895306dc5638309168a512c59b936511c2221446c891b10c21f3c53181fd038e25ec1438b310b962d1c1b785c10cda1844309842318be0cc42168b5d1c462cfc59993c928560a4c11593f4885b0d843e7844f134e268c11d964088470bd42bb8b3286df06dc563944b166e1f3c0e3897b122e2ccc11b95190dda1bc48fd866d0ba604c40308572861306dc5638a6308460c241468375166d0c26211836f168e06dc5638a6303fa536446d88fb11aa19044bd842d166e19ac27b82f506622ccc310812d0612263cb0d865516621a6c2fe952b18621e6c378931886132cd459b82f516660d4c42187c70a6e298c2e086fb0aee2cc431392690612239a216c423036e0dd45634423885a2ccc5a481b7158e298c0fe94d911c2221446a88430f8e190429b862d167e1bcc2d18423045612a4a8c879116623fdc498462d885a2ccc1b78b4714c607f4a6c88db11f6286497f8b31227a2cea310ca6324da285c2a5c237166112a61bb891d0a962cd2216c36f168e298c0fe94d911b623ec46c891b118210b459f9339070a1f0417a84a9166d152ea589450895306dc5638a6314324bfc5988b3b287a0cf4909442d836e2b1c5a4836f168e298c0fe94d911b2246c21684a9152913de5318b37051a5152254c33114c607f435092790b4e1c94a5b8b36885b06dc5638b4911b2246c54a81b7158e1a842d3943d166d0dbe0db8ac714c607f4a6c88e1110a235446488d9118210b4599836f166e0a3426184a91692238c59a94bb00472cf42b68023089633745a044a9836e2b1c53181fd29b2238444287c706de2cdc1468b930662235446488db085a2ccc32084c3167a23ec46c88c1038e1f3436084c1167e4ce401183851682283c2fe93e1147e2cc459d80b9128d0dbe0db8ac706ea0dbc5a4442d836e) (ReplayFast.packedGroup 6 0x346c5ec8caf029e22b4b0844258bae17342c8865d0cc6004c1758249084a133c2628201025e1a3451289b9224639b42a187450de628d435482ca8d1b175ca508425822a173434685910492004c17585d70cca28942a186c9132608042124993802616442e682eb0d1a092451286c90a86175c33284b51326109626686f30849264e009806100be2d6c51044b5829612d23a2c1db29f206ba364c543002617342c885790bda19943318f8f195e076c0e986f12cf91ae60ed81d3035d1a362c885cd0cc615bc76884a9869a0bba233c9a716ba322a231c65d0cca36741e38f9681ef03dc66f849e87df0fbc00985cd0b2215e42eb865d0cc6133c262824924ca2804767834f22561ae46ce9591289a008ca448a470c410fbe00985cd0b2215e42eb865d0cc60fbc3998467098a2804231899309dd119e2c886630b9a119a1f7c5cd0b22198c1f784678c3a0bbe00986c905dd0fbe00985cd0b2215e42eb865d0cc613145008ecf04c2119c4dc83ef0afa382a233c6630bae133c93284c50cca004c011909f00ae32bc9768061029e00a428e868d08ce291ca7f445d9d52395a212c0570492173432e95ff0b22198c2e085fd00262d3c26684cf08ba109424d8115128a1bac76789a70952575c4dc892f1c7d12a601184a924922b545aa94a918162af43a29140934f1ccc4c9923c928b17342c880130af247eca3444258026198c2c885cd04921974aff84cd099e117402b849f084a1a343b9827b066224bc742943f1289117622e84ab095a15e46498a38884b1974aff84cf08ea015c2e68013093e1a343b986bb1d0a3a24713842517460bdc5f14193a41208642d1411b836a008a02bc1930236439475d85910cba198c00995ff0b9a091c83c85a3134e26642bc8d65013a09242f6909b1ee6416402b82670aa2012c8bc49a78b464aac2664193823644ec8728ebb0b22197433185fd2bfe17340c9892f06e60de41a484cd03a2074c92289a726ce091c6149394934f36d49aa8a0900ba289a0c9c5cd0cba57fc89d8ebb0b22198c9328193134e091c156827f029e48846b249a7a1ca2c8475d8591126e0a1c5d0824720f20b4c133910b213626646b24193a1ca1974aff866324ca064c9b389372136099c1239078832719741238db482373aec4d3819322763aec38893c5263e24bc59081fd0a8e080408488d902362274100865d0b82004c123806100be052c1d48db513f228841c293db2cfa28ea0c9cebb0b22197400989af0e2216bc3798e230dda17bc2f684cd25a24edc096820102120574030805f032628824d7cebb134f164400985430b9a0baa4cfc5d70e32173c8b887a6933b1f4c75c498f931e46e48a7498fa37211f48a1497f9e9224ba4bdce1508fa381a4a5c36106b648624a3c499022d14064d694b882f305e42808c0a922f15e447cc23f25e123de24280f9806a03e4937838290472a1c028824a88af165c22b8a149017053c26747a78b2237e45b3427980f209e220ec41d08662faa1abc10902c20d745b6834103c205841ae8201036206b401c940486a70d5c1a98ba0879b0f343d347ad95e64a123d3d13f22663d2a355c67b0d551e063fc91488e9b1d3c67446938ee2125c6178ed1156a17a46dd93828c930d8430886130026197c2168693016a199c97693cd1d5e524c909823b02da0d0c405457d86b60d84a7f83811159155e4d6936f01390f5e9cf8ede85df0bac3be861c85d717ac6ad4253829a3b8a0ddd2b31ce60bba049c365174101be2c994ce805f582c1754009805e00ec004910f07465944882402f80de0b2a004d0ad00de40ac0048827186d00260dd9109012601bc815802f222e16242be907111de20cc4588da9220a371c1fd908b006e1784a6582531e86001400492511042134460a8557094211642559110837700bc88b83d300de40ac61b81bb1e8600bc88b882b11ea51c488a857d20e238d4049820f104e23bc492908b106636a488280750072477c381952700a6100c69d8062837700bc88b806f2056162496e88270f4e20aa049c06f205600bc88b858901263d0c1f492dd105e20ac3f988f5037644245878b06837715f483882672392422a085c5890f5a30da049c57d20e2099ca83908a805f024c037902b0afa41c461b8827106623bc01780392a06422c1338da9124a441452f9108812701bc2be824a805f00bc9c5844108920fec3329105074a4452017c06f20563d0c017857d0126163c61b8b29105e422c3f9808f07ae019476093ee812701bc8158c37105e223c6e184751c6a024c88888230376053ca5c9113009a013c285409380de40ac2be8c37105e1fcc2c780930f0e4dfc112908b00ca44242f78c7f1d825324085409380de40ac61b882f0fe6370c23a8171010e16a47e084850126444c88085e78eee14ca2d4c03b029e57aa2bec247222a23dc123911500de40ac61b83a5220a16f4417888f1c4248248e390f32a0e4e2ca6d88f887af3d0c037902b22124e2c583418d8dd23772037c18d1e860f5c037911707d243fc1248243215a32b49ec814505d61e544c843d7a15a09240c68f4300de445c87f91150c962a04060824307ae44041b28bd119de347c324943d180e3c6c5d7940315d50f5e0c68f4321fe01bc88b91150c962a0412190710afa030488783d727ce179a1ebc347067a0d240118bbf181e))) (q (ReplayFast.packedGroup 6 0xdf693f80131d160df449b892f16420d9405387ff172a2e8406c8ae51cb62f2a1bece8b1a163d4467b8e5b074a12647a3869105910c66952808b066629c2173c0570122055c3bb852903be575c3e786110c264244009875f0cbe1104324841705ce0c641d68b592b5a4a8c1be960525490eb68658df5074a396c8f890c086fb004c3af8e8b2bae14a43bb87712b5a4a8c5519065044e017c0a8814b24060feca5991e086331f3c0098e8b03be0d744e58e5b054a4a54266822700be05440a58a1f14ba1eb2173c75f1d161ddc3b88f2f1e763cc4681951b074a33dc72d92a31e661a444e541b1802629a20d1c9f10999055e02b82e70cbe055c3b087590e62068c1258ff31f7d068e0ab872b0e621d643b086130026268c3d182e70cbe184402b82430b7e014c9888917021e377a0abc6cd06fa184c30887cf00260b9c32f8e8b063202443be82bd03460d3415882ad02ae18040d888ad00461b0c72285131c860b4c71541b19c16340c1f3918082af004c3e786110c260b9c32f81b11cb6133400986110c261f3c1be877d057a0b9c32f849f03623a2c22785b91cb6068c1a182ad069a00f41988319082e02440a5815100be11048f08e05082a028c0ab9061224d055e93f88ad00461b0c0508a570b42055c045934c86fb0b9c32f87cf00ae092c11588090c0247eca6d8e5686330b9c32f86110c2606c43e7801306b649946768a0528b50b9e30886130f9e015c84842cd901235e20d8c01313e21afc43441a3845618043bb87611cae40c20bcd33d20c5057e0da851c81230244280809d0a5207740ea89c48123027429486130c221f3c048862f0951024604e834d012202742948ea9135a004c0d8803913f10246754809d0a5253cc3e7819f01221afc95e92c08123027410081d30026184430987cf0a5211747548057099a396c3ac8cfb185a1054220840a80af015c048815f2a62015c0af8497012202141249271045a40ec2eb85cd0b2219743328663002633dc04e94f305d618740d081950a4a17bc9bc86f1096a270c2ab8db5046e0b320afc1a30122021402b824924e208b42eb85cd0cba05e40af41a38122021402b824924e208b42c8865d0cc633dca7984ad1d2d05e600989b90989057e02b8091049217342c8865d0cc6004c0af857905d617b46a6415f810a49c481d91cc8123015c2eb8091029e321a07bc1a90a650246124865d0cc6024407b8c4901ee09244d482ce81ef198c32e8057049202442eb877725c60b2c33185d700ae09242c887770cba024497181790cca004c2e6857905d617b418c80f7198e33dc1be817103461bc42069277186e2e3c417880705ce2b64590841d02bd0b9e02b80130cc6199432e85910b9a092404880f702f215e42f68cc70eee0df40d185d71b0e4b8c1758cf706321bc42068c37105e201c0b893b705ce07a40268bc300c604ec55b815e86fb015c3bb8663002605e42e685910bae092432e809125c615e42f68c8f0633073c0cb82cb06320de41a74179a60a015a0afd18b247e3fb207bc09100ae092432e866301ee4c1462440f78122015c12485d70b9a164432e86650cc6359407b859102be1ddc971801319ee29d430e8ed117ca17b4165829317c61ee4369817903264edc14f92d117b62e345db8bd70a760d6457e417997c62e8c37a8927094212b456f8ec924ca26420afc0130d260b3a07bc0570b9a164432e86650cc6004c2bc8cf714ea17b4ac792d1096259f2048c2490b9a16443328013045a02442bc85ed1f2e314c560837c8123015c124822d0f5e13d42eb866501ee057c34d868b0ee2125c04883e11ab2363475a84cb027603d2048c35d02f2370c17780911ab211fc75a42ef9a8211fc7034091986e20bc3f9858f0182262c5588ab31532405404841799b1a35f469c8d93018258e20afc5d71a2e08b4300835d06be0d841ad815f125e04ec52583e118a635646c68e031d9650ec2448ddb117e201207bc24906be0d6c2eb866500c203dc497815f9a8e360c56895511ca503de02b856f185d01961d1901a80af03dc00785910492007c00b80650b9a1994331801302be015c17785791aca47ec5bc85ed077e387c94483ad07de05e4a4343ef8a0a49dc45643ad8bda176c1d683d1212e45dc422824720ed0bbe0af80130b22173417580f70492005c03285d70cba19943318ed105de4a241f784250c0251ec6c68e031cea376c01b854e884b3b4400989b913aa1314964845d1c4d0fbe332865d0b22004c2e682eb02be3b44331856f1d16175c1be89b90a861334262810f0dc10df61ad8361115a380a177c01f002e003c009966127c63a6c1ad83611c06346c456415f802616442e682eb01ee003c00f80170cba1994657868d2cc24f8c7688e9b1a364baa07bc5cd0b22197433286630026109417583ef06fa15bc76882ef01ee0f1c2168caf08c64764b3e8b5d02bd10b633280570143008c787944f014103de33185910b9a0df42b783ef1da20bbc21285d70cba004c22f943908ce03da1bec3ef084a027400985910b9a0bac2eb86650cc615e48fd85ed0d1a015c282894500463cac98e848f06fa49941a743ef802616442e682eb084a0fbc8fd842d0d1b3e3c0f386c8885b199428b805687df198c2eb84cf24ca1314212809d002616442e682eb0cba19942b78ed10dd639b41f7842d1302) (q (ReplayFast.packedGroup 6 0x209c69a8d0710660b4c11a460d89121c2a259c601188638ca253d041022d093e127850104590e560f783e92422532c93d87870c1a146c3dd8263102e510a16cc88305b207320a1c497088210040a184c50e2e1c54224947f0aba159c253866c8287110420184011096125c25584b309620e4c48b8143072a533438b891123b615d43fc84490eb614ac71e85972c11244624b87a92bc235321cac497109612ac22084010962245c0a183950806112460987a91a9a1dc43ba87a1297235cc04289110459245e6368d528203125c2628441089218c42ba4025804a00640808a20902320447f08f1103024012469c0d31bc121162558844917f1ec44258e588817122c2054845891611b400f966a906f1284342801a900712244014811902205fc0bd8f7e90233d7c0be916e901312248b548038b16034433e8af88fff0d74a4047ad82f637d234fd283010220dc56745e18e9216142f0860d11e623bc429867d1695181e1d38fd8867718e42e9871d0d3d08d619d8007046912be23e867b0dfe3b1a111c5890445000e1e9800284a7077c0a5940481e714a42938aa08007000c7b585fd2325000e3d6813b07be461c1f2918f04a63fc404e817101e6414c61b882f100e0e0400140f382e2004c09d80411c8242642579195092e390484c85e104a63fc401a85870bfa110422486410c621ffc8c6847f01a603cc40188f50c0e1cfcb048d4c8fff166c24b868b054e19b2257c1ab22be05c41298ff1006a161c75284890e9200745b99107231a110407286970916287c25747ad87ca3a940ef918e84a700fc0d382532946251a129c1a7007e3a9412944af834212bc62646919a42217a13cc8110d21062e2c4818a83cf079c13c46098b0e18223d2c99718b91de6376952489a71e64269463980ae31ea286c50d0c7118b63d5862c8e8b02ccb0f46f182ca31da13ac919153d015602a8274824f049ca1546dd8a6e1b72375c22718e91b864ed92d08d930fa46cd46b78f9e4ab2269c7a509a513c69d584f08d3f1fe498c46918dd22772346c1c10d65193e33980570ce118e60fc869e8c5f291412f41b38ff208040d9460bac12004c3e787790d6e1f7a2edc4b1016916fe9e684408b73504c8908f4f02f63f320d1cb5d0345155e2f7947b1b59153e02b93628a870804510451d874e3f7a28cc58f0b02416a265ca6508722d5a254c639081a16c4238c5bd0495119e5e28b8d0eae2f7a22fc2cf22564f72216c2cb2a125212205d49509b615bc8b08471296a037a02ec42d00ba11221edc9a30a7d0cfe1fd94f683170f6c03592dd0316177c1ed82250a124c8a03cd3fd114d017602e805300f1017602e807988ce3faa02ec40b00f23e5419f900b1aea117c7898039074e2a1c7fe81510296092c02e86a71b86100c2548a4688bf117c216c42d1ff9117eac380791f2a0cfc00986411aea117c80686671b8611d426585bd1c42017435389b92c8a100c52384cf1aa62db2265c33f00f2092a22fc0791f2a29342f085df1f4a371c7fa440b867e402c6ba84671fd6014cac3845f1e2600e4543840b200e0e9c7fe844102a2052c20184a9989a027a22fc01307c20fa48068ffd0cce117a233c33f074a402a231c077002600e498381df0256313222fcd7507ce0f548038ff5183617b41fd907f115d10b61d3833f201501e603c8fb9067e402c1218fd31f3a10b42318467287a49943cd932d09524f3422f84b58b8e4252254ccaf088e3ff2233d4792432171c5e882f50aee2eba231d327098248649e680b51b79117e5d782d311a510b6121833f085a402a22ec053262101e619f900b048601e4216d31100a60e947f540799f72512c02f82431f3a35d4216845d13be117c1338fa500fa01e45b6445f9fa63e745c583651fc6234c15882d325562e1a22ecfb91fa6090c7ce801f026211749f78fa504ce2e2c5c3836505a6234c7f1445d803e3f4c7dc8cad263e24dc1338e431f4a0b4c12d82a5001110b619f842584860ab49e69554867f0cfc1248f94867f10947fe833f2a4e0e8c7f5433f9f72091c7ce8c37104e20cc47780131aea4f3422e900d00ae0cfc78993f11f4a099c6d489251fd63fd4af385b10bda10b219fc45d201a015c2c88247279a3ee461b882f0fe6086c2128ffd13160cfa22ec247279a3ee461b882b11ea163c2128ffd0c9e0f7c08592111fea02047d2442d8b22301219fcfa5067e0b3a212c449048e199480684251fd63ee433086691f3a16ac02586411aea09242e685d31f2a3f4c61b810b104e3fd4419922b253a0b4c7d2800913324a7a212c665201a19041248a5f1f2a042c7fa441d80724f6a205c3e507ba0f448068ffd1fea0fbe1fd94ac877f18c44d2402baa3e352c20a87a300550eb65ea8b9d0eae2a121becab51da218746b285ed21e64bb428c42e78c16396a14ec591237a176482b8df883bf2a1c582804d009e3132048c0910c2618443e780570026055c27a87710eee1d7c29481df2bae424420b865f08823a2c32482e7115a1b0c93f80232d2a1f0c46c886106fa4a5424c822705924f7c02f815102960eb414e8d0f1c6e022c590429d8c2618443e780131d163a6c9cc911901460a7459043ad8c261f3c009835d0f5a4784a4b437d8d8622b4009875f1d16148c29487770ee20df4952808b06320d94537835d1396396c14993c914f5) (ReplayFast.packedGroup 6 0xbbc676853e85df01b41778fe084a73e647d482491f1230dc413883302ae01b47f087030b62168c12982671f42558c5ba82efa07e02040858fd684a7558c2d88fc316ea3ea403683f3126d055e7cc8265279a36a4a938fd480db01b47ec8fa9028a094c53a80c11e1200e4a79809d2a06055c9d993871159055e5f0861b051a0d2c5e2406d82ae094c7d484490cca199c7ef83a51faa050c02e837310961104332841709ea4c3445686ff2926176c5f184bd00d9055e00e82ef1fba094c7d487f9028a0c2c7ec86651fbe2f7c22083a51faa0fec02983191d36055c30986b70f461cac4d1872f17b248d41c9846a86332ad45f2949909f614545ee84ed00450c2e02b851c85df11245578fd884a7094c1778fdd07ba0c2a177c25305de1474185c4491fb10bbe129824924723e24185938484a7015c00e8fa904a6051430887cf0c260bbc7ee8cf70ce60c649c2937b003a1fe422083ff16da068a18cc01d0072501420e862d08810bbe1f383d11e1210747eb425384a63f741f383d107ba3c247eb8fd90bda0fbc74c8fd5074a3f7a129c01d05de3e2401e825305de3e242cc8a8f27090bbe177830b1e124e141f085ed1d323f62185c01d1f5200e412395031f323e8461b8267104e23bc41989251b523f5c7ea94ad080e118a177cfdf074a3f541778f09270a0f844258fd885df0bbc185851d1fb10c2e00e84411aa6100c5b681de85df3f7c23a848b092e3f6c02e867b0b1a3f0a16ccced049e186a157c7f90f9a39fc3a791631405097600e862e849f1ddcb26423583ea4be4b10422d93a255d20f1c621004507767c98f850c963e420eac05f00c22bca07cd0b523da2a2206cc0d918762b8a06ccc4f163d026eac98448812700743b88c9a80db12ac425814318a237746a6401d8c020d741af801d00da37cc04980d91a0608d46f8850129060b4c6a08dcf0c1a385415f8df5060a2e7a049c0f9003a17040368df306be0d6c0498d41029e0b0c4bf409381d203e40368df3003a180404982bf056238543068df08127021403681d503ba0bba036c06d010a1404116804101b2520c00e85c10f521ecc3d087af06c20d6c823866d27b622b404d809303c6093c81d9207156a40442be8e6f097e3b0a0f1c35f06c20d6c4de40938c020d7c1ad81e31ba2374c1698092849f180471b82d31c3501b600e85c106ba1ecc3d0836106b601b4a1d947b0cda191ca0b406d80da03e6a72801c80db00742e0860106c20d6c0368331057e0ac47a4927f01f2099c6e986ff1bd903e61b0835b24fe18041ae835106be2e2c5c48b8714da24dc3e286a5017a02fc6e98ce51c320dac18582d880db00742e0860106be0d841ad806d1baa38dc1338937170e3d2416982b91c3501b61b0835b00da22b41ae81d503ba0d6c2be94070632008a036c0d903c633fa00ec0f900da00746fa8e67049e343c12e8790849f0214199401d81f2007412782af04ba340c199c50128990abe1ea83e104ba37f4a538e0284bb0d841ad80572431093e1ae87b30c0208ac00e93571c1e37945788e48803b18041ae8361003a0214280946701b208b41248e0f1bca4d7c71641e38c020d741b08af104ce4d7470c401d81f20d741b091d71a52191ca1d82490702078c06c8d071a5e33fc127801d1a69078e1b0835d0c8e50ec1f48deb15e2393a07cc91101f201b4300835d06be0d846fa8dcf287637f49b3948304ba096c7098d030ade007c1578df103c60b4c6f942ef835a0bbc01141e386ba0d7c1ad8b9f17420ccc19a87c081f303e40f182491c1d03e607c806d0c0207540ee8361045a02140d680232a220bba07cc06d06b6140407c81e31afa340c61b8069105e1fcc9bf81710ffd03e6300806d01f20adc300835d06be37d46f883051be60b4c5cf42ef8f5a35020f1c60101f3099c4b3406d81f201b4488418b80be0184014406d81f201b440b860106ba1ecc3d0836106b6062c116808507d2486432780570c8e3684a1d8c371bd6209c13388330aa236a40228d9f1d19062e124881681f301b440b80f9289a02141f091d71c0619941db40f980da350440b818b06ba0d6ca4482b51c0e25ec70a80d30b16480444688eb01f231f4af2418b9a82062c6be95511b862c2c70a847505de523c705418b857e4602036c8170a0201b4681818b1c26015c0f183b787ce0f547058dfd0eee2b9a117c0532971078e40b806d06c207540f1818b1c26155c6e785011a060af46be858f0062088441787f30f0e05c46e1888f08ea140468182c11c2a25e42f38e0a8317205c03682bd1afa163c2808d030062088441588f5105e223c413889301d20d741b083e9126a11d41ca8dcf287637f4112818b045e01ac2ef83b702e2382c39f84d10a5d0e562c78031044220bc447893507d220ac47a87f3104e23bc59483950f0d01b615e894b0a0201b427a89111dd2199468d406d8f521e843d7835b208e2444159850100da1a941f4805709651a9630086a51a0d01b630082b30a0224440368c37104e20cc91589191a4a06a448b49198f661e841f480570ce23aac52f8e8c80db18041af836106b601b46c08d8307d20f841698da11b1a19945304917807612640a784a692230d841ad88ac902f1804115824b1c1e18041af836106b6392415886c31c5a0b4c72142358c02169406c824f00da08b401b88df0a02)))) (q (q (ReplayFast.packedGroup 6 0x1a4a3f1c01d0fc520d600e8dba8833007420c4817803a4e8a407c01d24351dbe00e876e8643007419047ff803a50123f9c01d22451f9e00e8c9a8fbf007490b47c5803a40ca3dac01d17cd027e00e809e8f67007449e450b803a142a3d7c01d1535064600e81908f5b00749cc47a9803a4e323d0c01d26911e4600e929281bb007406e4787803a476a3b1c01d18b11d4600e8e3a8be300742f8474f803a48ba39ac01d21091cae00e8ecc8e53007472d470d803a41ca382c01d0ec51bbe00e89c88d6f007474846a5803a3522344c01d16d919d600e8edc8c8f007474d4643803a3892317c01d16f918b600e8a6a8c4300746094215803a0852303c01d17d1180600e868880b7007402d45b5803a16d22f3c01d0fcd15c600e85708aeb00742ba45d1803a28e22bec01d145d156e00e8a2c8aa30074515454b803a28a229fc01d144d147600e89d889a700744ea44cb803a273a259c01d10dd12be00e89b288d700744d2444f803a266206fc01d01bd109600e898488370074451440f803a1ed21f7c01d0e19097e00e844e83d300740f4421f8e2e123410f4217842e097c11d8454876f0a4c34d80e905910ebe28a81f326da493477b430983c22a4a13cc1f501910866b1d8db0838f4c9c37492c504f2071c15c8868838f0c241d782cf0d8a1b0413c87d32b92004c38b81c7075e4b1413c8fcb06120b3c38b87d30026572436289b504321f7a184c01d0dd209e43e98641075e4b1483a95c900260aec084871b0ba2140441a85f114720dac3ed89b084f30edc3748135258a0c241d7806104f204b415d83610d8241d4557844906d643121b0c01d040227641294309a58a1ba409a83b7075e130c83a95c9025a0b4437b82af07de1304237840f06120424a6282ce8613132c89895f306c20c22207c13b215e433c86590c705fe15fc3f589130d5652e403643ef848e3f2a1dbd62324310ebe1d792c5056a0eda1d7d2c505661ba40968fff056a0a8483a8fcb002604ec028824710723324261834f098211bc030835f04f2287c39491b3075d0ede7e586e92a320144123899d24310e3e0fb8ed286d7008c1b0c55b18c10d4686683e91e610cee00e867485c31e8c72e40fd83da5022050c14506760d441878351067603f42eb8923014208ac156824a81430d4419d8013028a03f42eb89230b962ad41ae86d301422b7c53a81f52c86105c5f286411746047c5ef87bd0a9a236443082e105c60bcc1498bc52b02203c4d8435d803a36ec664435181fa2f8c19d835106ba15dc5d1435d97c6028456f835d178a0be43e28a75023e4d4c5ef435d86a2028456f8145067624741ae936286a3028456f8a7503ea0cec2e0805706a22f1448e897706bb2e8c5ef841728050d460508adf06761f1417c836923ee2e8c66b8bda863b54842d382930d360b22154c2932a41096617c8c5e84af1f5c32740fda8020cec48e80a12bae4f140a28adf155e2e8c5ef8be50046500c5f1941f0faa074c71782812d222eda050c3510676095c02b80a12776192422040a194ea0cec02f8013014203f41ae835104ae015caa6806128962f7c21c831d04b20aa218ec35d06760d4412b80572a9a512c976839b0882590c4c8912881430cec1ae835104ae015caa6806128960c7405c894f276211046579643132a4eeca2b93c10142264489d431d803a0cec009835104ae4bbc030835d00be053c5b681672bea0c741624259803a018402f9643088213040a5815123c2524a12bc06100be0d44a25833b0026248c12c8237048e4b5433795550f9e105c976825722560aa21afc01d04022c9a154cbc52a0626445ef8be50e4e456c19882530045095e19d8257178a26445ef95010e4d096619d835d04960d442e985cd0b8247ac05881e103b64854491806100be512c0098a75178a2f8ca8181fb0ae644ac1548ba30af22a3412c8331195656b21aec35106760924212435186a250021adc54b05050d4619d891d24ca4c9ca1e87b70fa24f1419e8be317c22abc5ef8ba317ca2edc01186db0a6e222c9b6864308350cee19d88ad2bae2f9219dc73f115a1c143209581248a26c2199d3c500450c663e1812116fe230c9f4838f027e019c01688d286174b843a842ef803a173402b80130f9e20d419d42a781a223da133c01d16b5094e10089fe82af122c807410b83b60ffc71e40e38e6a0d3a036c10b1fbe181c07182431f123ea40858fdf01c601b47f0864b074a30dc7ea882b0b7a0cfc47a86091fad042e12380e39f3201b47f08fa902ae3f7c32583a51faa038c7c48c370216209c7eb88ef10663e041d38fa11b8e3f62071c06d1fc23e647d480e31f42099c0ab8fdf081e3f5c1d28fd5074e094c1fd8fd881c700747d48f9902ae3f7c1d28fd5007a014c2d2806d1fc2192c10685870ff2094c9e683a700c63f640a5815107f6100cb298a451fae07a452e80290bbe18240718fbb11e636ac7ed42539f523e640ab8fdf074a3f547e1803d00a616940368fe10c960e9ca7b806328ea3a1c7ec855d0ad21bbc25f84471fb619b425782a700b9055e7cc82491f1230dc413883302ae094c7ea82ef2ac60c2a177cfa91f1230dc4138fd5009616ac419929d1f4216bc1778cef06e250f426684cf03a230f425d430b803a3ea47c48c37104e012c2d58fc3106648ac1698fbb253a3e84168814509a6) (q (ReplayFast.packedGroup 6 0x120c002806b81423832002c04b0b1603dc000854f08fa0f541dc853b0a6e00144ba8d611436328c1ed84ab1ad60e946a740058a7a14e407b800107aa01ac1d988a70fea012c2c5854f08fa00c400289550afe522a0cfc0a112e50016025858b01ee00042a7847d07aa14dc1e08a1b01420f6c224865f1c2238243d78926800303dc1dc819f0096256c67a80010906349c4a9819f12b6012c07b83b919ea00042418d27078211d40a78c84800314dc0008d2709322fd2000c53d0a7214ec29b83d10002222444687dd112622c446883b30762165428f80050aaa348c39f8391096e3452000c3d10b1614f429c8a53070633e400082bd07663444452874b11a206921e0c6670ed6186a07bc3b90782355407b822f1ce103de1e089570096067c68c83b91aaa1c4c751849901ee1fe41ed83a51d4d0f6e2c886651196530432983da8e2714e429b897907ce120c444888d116223442ca85211d3e15fe0b885a8896f3b44a2943b98782067c02585390a6e215c44b83b9096e12241d28e710afe3a8c4bc83e710dd15fe074857f117e05ec29c853718022fd49eb80228aff110420185370eee2ad46ff900901421e1c9a544b78096067c1e083b9112e15fc3b743b9912e215c68c84b7105a22941dc8d010bde34143cf89150b3233e225bc3a51a2a14e429d85370fca217c69187130cbe199c68280a12cda0f4469384dd04be12dc5fe47138a721f9442f8d2311a2216438988eb09120e9468a861b07421cfc0d28d27243a34444018d0901ca122c255928a912f215c44b8e931a55225e24488971d263a9a437c86f1119254e2c88665053a1e9c38894c10ca61d3a44bc58b0a9d21be0be966490af256c4ab858b0edf12242a743c1833e012c44b895b0bda254c4b789930e7e26444b5875f0ed61ddc3fc876f08fa215c4aa83a109b6134c31883c08edf17b41d289510ede20b4487895d0b32579c029886e932717b44c9896b0c3a3b442cc895d10ae0e944a8876f105a2bea42bc48908fa25d442b89548edf1f942ca876e932714e429b897907ce120c4c88891111a1d2c41888d10f6214840be8975057a2bec4ae49538bda015cab74897912e254a4c8c5390a6e25e41f384832af9254e2f692051c2201ec6df8927874a37ea44bc5390a6e300422485ed0f3e306c2cc9205009614ec29b86670c2629fc5fe8c0b112e2fd425e84bf18124d445748bad124e0a4c12594db0595225e350964518111e7e0a2853b0a6e186430e8667002659b4397872917f91dbe42289548a9f0f5499888a11869121e2c88777053a185438887190ba1116e1d2884b1d05102e4ad83e712d50b9e39482e709c21ccc26e85bd0edd03de3bb80f71aa9069629c853707a2147a0cfc19f2a0e069430d840b295a4bb404e834b2431102e04e85390a6e455a16cc4830912359a0d2c19f089225ca0cfc40b033e10746ff419f8a7214dc60082d90816541c04e804b033e37dc9c386670a6e4af4731950107a23834292838118c9067e04e853d0a7214dc81d81a51c1a350c243819f295a589465e8cb908b613b20cfc09d034a350c81d8e0d033e53cc4d686670cbe153c6bf859900823cd44ef826704be4eb4776454f890e1074a308dfe88170b64a83853708824bb404e95810d850b664b995070a7a14dc0a28beb25da153c361404b8f3e254c2058f011d263be40258eb305b2369c01b95071bde01e41dc479f9a6e012c75983d51325012e025884b12a50b66025895305b22672025ce950096369c16c8eb30486385c29e853b1b9a225c77f8dee85b3102c7808e17014200f429d853707aa0f4469b8eef2076077c3ff826d05b204bca138bca80973a5429e853b13223be41238dcd009616ac1c8879f113126461d28e948817102c6d382491322102c6d389531df22664020805300c605440a58e170a3a192c4cb8dbf1d65265e1e989972cbd266669b8ef91322254c29e8e170c9626644cec84b1d6526666798997a3aa18224c8ce9513220e9477c499188165972456c3d32cbd102e2058d3707d2264a03dc07b1159102e4a989911d6601dc4c983e51dde35dc205805d1dc230dc23f8827116259624c9c0a11c2d264629e85390bbe0f4c1d8879f114d1dbe60f876e931726443d187590e6219241e788691315264630986110c62004c12f872913e213124c5d3970c2619943af8759131626b4a798501059205748f29310931752840da48398a6e31c23fbc2790fee04fa2fbc5f706751ea626c88388967058c100812f09661ea4201802a930b0e7c20384b29303026c336844892f7052c4bd497f8dfe375a4bdc03904cd25de7148f23165e11324b3c01300c2017c1af494b8026100c029835e928f05143274945a896133a49ec7cf0c9d085e10b85f70ae924668c880a08e6b097c397873492271eec99744578ee61fe422b4911828a0a0490c42198476086231dc63b050102be5e98add17a202bc5d0437b86f6008a47bcc6b00c5238e34491350719234e46983e107d241f2469cf2907be3c9a080cf212722410a00ec01d0201102e00e840a8d53007435442e7803a0b9a1dfc01d077d230e00e8b6e88c7007423147a7803a1e9a1edc01d07b5115e00e8456836300740d841df803a077a457c01d133d0a7600e829c831f00740c748ad803a238a451c01d14891c7600e871c90df00744574693803a) (ReplayFast.packedGroup 6 0x3a242dd8d0919fa0b4c68641a18bda338400040938002165c29e853b0a6e024c3b8865f0cca199c518852b19720b9c661410d8002165c0138cf50936256c29e853b0a6e0eac1e88d2701261dc46a6865f0cca199c518852b1972330c2f582e6804f009c23a8001021a22244589659091a348a086c02708ea00d40d08d27008e34c4000810d1a3217b42cb895b0f3e34120d0c027092e0002086c0270002043424b8d26821b0f44025402792b600040138d27021a34ac40b87170e7e115c69885390a6e121401a858707ca562a086c10d004e349c29d848503420e1c44488b12cb2348c2558c948343256c29e853707a234641fd8cb8804f009c4ad800108fe348c34581a11a56164c40b87170eb61d9c3ba84c5095e1fe425685e68343256c0008143021b0e9468a406b8d161dc43f3938322ce197c2ba402792b6000401a806b1a2a04346988771004e06761d28d2a804f165c3329045004d04360868d1901ef256c00085390a6e110466283ff09c6138434494cd07fa15d2013c6650c02009c03ac5eb07dd01ae4ad81430001012e0508d04807f00fc9ed400181ee012c03580010a020b62000c06b01ee01d400085011acd000600080f71dd600d4086841d1d4501d603581ab0002012c01a81a1034a3bcc1238dc9007203a42c580751d1e067444c883123d20ec203ac075002603dc29c853714be204c029849f211e33120d2c039009600d40d0801300ea00041d28e8f00a6018c09d814b02a21474728802929aa033476d81e5077206920d5c06b000214046b881ab1a8506961e88eac80d7012c07b806b000234c469383e5090611e46c481a5119a00d401b87dd19f2090c67e819d24e506862c581a083570f9405041a58096162c03580011a62349c0d0c3e50cd6362207bc0f70072077c0a587fe832b118c0a6c3ff088103de03580f719ea01ac0008d31006a012c244810d1a3201d429c884b1a2a1004691885f11661a4444a8cf9033a090c67e410d915a22842ee40f780d60004698810d19f20654691814d1a32177c1e988ad112623cc07b414d8926136c718814c832b00dc03580011a62012c23e8222821b01ac0868d2300d6065415e8d10832b012c23e85951162242403580011a6216146d9410d80d6124c15e814d021a34620a6c06b1a22124c29c853709b623ec8fa8d01053234241828c68821b01ac0008d310a6e177c1e988ad112623cc64c806b009611f469180f780d60004698804b24c234440d485a880eb01ac025895b01ee01d423e8955091236544ba407581ee012c00089590b0a01ac4ad853900ea257401b814d12aa04341c18889112622b44ab84db0916325a086c14d12aa04341e98957292a15bca518156829b00dc111410d82e2069c0d589750f621d24480896501e6122c8fa8c9f07a6255a03ac06b12b6010410980f7009600044ac85850a7204344ba814d12aa06940b881a1032a06ac20d87b10e9224044b280e500520f1403a895712c60f4c16d41a5833e0f4c9838956829b010429c859511622c6448489571d6201dc91287b0821b01ac280895a81ef012c000895900d6256c4b583b307ca3624468888d240214044ba406b80d6012c000895901ee25ac3a3899081ef01ac025800112b203dc4aa848b021a25740a6897501b60e444ab846d0956254496e88270fba06740a793dd00a225a2086c06b009600044ac810d029b03dc4aa848b010a14e429b848910ae136c662410d80d6012c000895901ee255424585850a7a25d406d82bd0f621d245d5895723ea11b44b284ab07d2178434f896281ef00c4086406b8096053401883e911720fac035804b029a16141f4854f0a6e0f040d280f71aaa124c64c41a5806216141f48383111a23440d28891106222243ee854f1d464b7425943c18096053403580310b0a0fa41c188911062245444688d1034a22243ee83c109670ee407b8e831b3206741218dc0878300c42c283e90706223446881a50a9e14dc1e08ea2880314e429b84db09163312111c2230b290f062458c98872314f467993b5114d04361f488b880d70f04035804b029a161429e803107d222e4244840101ee04341c8440187d20fae0508e0887b714ec29b8ca2833b14f429d864c821b05341f4806b033a110400980db0a7214dc0868a1f0d4a137c653406b876601ac0a643c1876605341e0806b87d201aa065c0130b52053c808818f01950f060a6873f08ea14ec29b84410a560f0426d83fd09c20eec5fe873f0a6614ac2208537096611ac92b43c188ea1cfc299852b0882012c350814d0a7614dc1e083e9194632c401584c122ce0efc22443c188ea1cfc6a984410002100c2008689098e133c2558d4d08921e64a2343b38906012a1c8cbab1aa90536025858b00020e4474783b31db612ac1dc8ead0a9e1dbc23a84831ae24a447758a510ad2131c26f814d0ddd0ee625583fb2c490ece00083911d1e012c2c5847d0a9e212c7564391809600041d28ef307223b6c23e8595117620c448783b18492368a1c8c0010096162c1c88eeb09160ec42448d71029e06762d494b9007628f40ce841a876314e429b854f198a136c75643918002012c29c853712f20f9c241888d11a214840b8817d0b5235c20d2c3eb1b1103de29c853709b6329a002c49909a61ecc6ec84ad09ba097a000c0f70096162c00083d50a9e))) (q (ReplayFast.packedGroup 6 0x2a0490c91b3036e3692038cf750c963dda023c5d10c3900c62c984cb0af100ae5d98c0b150a304457786df1579009e0028013004e00e409593eb12961102013c053150d00860108773004e1fe44e84021958a37e4010402788ae1d641f7402193a2164cb1780750af10006000801da9f2001603880731185000629c8537000a067429c8537000a331429c8537000a009c65383e7003a00c429c85370a7a001465e83fb0002125c29c85370a76332c000941118aa12f425f8cd5164a0bdc723401d8a7214dc0028ca7003a04ca002c0050a6e2f7a002c021000a009c000853701160e0424b8ab8804314dc0108b6b004214dc00280010702125c5bb4005804200c40138537000a03dc015804716d503de01880270a6e2ab4023c3e70266043422d86651dc900ae013808b014203dc013808b008d00160108023034a0014013802b020e0284706817d1a85041e013800107ce04cc0868e65077648da07bc17d1c19011e05080051a8500ae002802702f606046b34021800a008429c81bd03961e2429b802b036a0cc4023810d194e02840b195c3035e2c44556820310720db4441806b8ff609e2023c005005606d400085390a6e165c3b9861d1e6a17b49948222805700040158771094a00040158597034a00c4292819f24ea199c2b886310356004c07b82e6805706940188001003a1494293802b0142011c0a18dfa808f069400e85250a4e00ac05083a50062000440b8e10805700c4013800107aa0fa475683fb1d1e0e9440b8ef2803b000429c8537194e0e04673400580621104023801d000a04cc000802707aa0fa475687711aa614cc0d08031033e06a43fc859700d638f41c9802a800b000414c81a1003a14f429b8c9114360014083930102721a2c36589da8273076c29e85371922000434594530829041e29b81a1003a001498e8c63008e326407480010d361e3c0e181bd0f1232cc0c2800105321a2c02380a10a6e286c29e8c9101b64a440d080e9004206f40e481cb02c6041c58887f71559001629b8a1b0a7a324402380050a6604e405b80b3225d04e600082990d16011c94880db0a7a14dc6488a1b0342137c0028533020e00740748191097204e420a8c4713b61b140f241078c42041c50f4005853214dc50d853d1922000434587710ece1dd40028c2113b50a6602381a1003a03a401880010a7a14dc1ed8c9119320a6416c875b09e6076c0a1951f08290b66074801d034214dc0238c99053214f464883db00620004299814300550a6665f853718c6000434d878f038606f43c48d9709da32cc0c2c18516d5068600e80010a7214dc0d0849d044704cc65341a18a7214dc662819d8702329a099c02707aa0f9c751401d803a0684086853d0a6e324400e81a1021a067409983db0a6e4824623413380620ffc1fe801d034204340008133092a1394273822283cb14dc65880010d3606f43c481e4844703a4000869b037a1e2429b85750d4a32c40f2cad3162104ce01883fb07fa00740d0810d07b6000429b81e50e8a0eec50d8133204a12ec2c9879b130104ce00e81a1021a14dc50d83db03b20744099842483cb00740d0810d0a7214dc65341a18002126c00080310bda07942cb81a10d164a4424a82c109ca1fe439489b50ca5068600080310bda06840f2c5970eca199c30a41a18062000400e81e507fa067c2f6859703421dcc3ac87f90e5107962f685972592187200ec0310002127482e81a507fe0ff400e80e90d4a0794000869b0a7206f43c48537194e2c4462384e115a615d465841e58002127429b838117e906962208030830b0cdc0c2401d800239f424e8031003a06944258c1e834b14f429d8cb70702323200ec0011cfa127401885390a760fec60f801d0d7a0e04660419f8a7614dc65183811985007673e83fb183e138400e419d85760002086c02707d20f9c775404789360002018c027006225641f4819e806300c40d28954806300c4023819d0ff200043b8859712ea1274345849503ca523426e810d12dd0696018800112ea0aec4b285390a7603543428459117620c41618c3712b9067600082c112e9011e205819e8063009c01885390a6e06744ac83e9034a25ac242886f008d06960ce8959044625bc1d28951034a255401383e90a7614dcb344223800206944aa8491004e06744ac83e90b0e1a2c01885930e2e523439f875b0ece1dd425787f90f6215e40bd86450f82258c2fc8956833b088c4b780010b2e06944aa819d08ae47e2111c1a512aa009c29c85370b020794205896b090a05f41788afe83cb00042cb8771092252341d289510e2a014c2558983101d0696013800108fe59643f2888d126a25642cb81a50ee2067c1ea895728d606ac4b783a512a201ecaf38d6f23ce101c2ba88e3299906ae3b884970cc6197438b87f2834b11fcb2c88b5119e009c29c85370816596c4b5419d8e2e0002086c9d107dd03de2f5804a812719948f1404b8ee2125c2ba908c804f000402580931a620f9469383d31a32009c67a849b070203da049c04b070200042cb802719ea126c29e85370126387434584ad021a1d643b9876504be1fe44ed8cb8821b009c67a80011c3a12ac68a849b12b6205c0ce4093809600042cb802719ea126c4ad853b021a34642f6809303421d643b9876525921fe41fe8e8b0e5218bc12f8c4b0576) (q (ReplayFast.packedGroup 6 0x17c03084c5025e17342c9939323f22d3411195df20a24d140a88013012e40bc12e854301c509e62e680130e2e164c3e785e708321a2cac395de844709241238717099e053ca2584c50b46015c369879b0f561e44162829904f2088a14cc69b0b822fe41c0949a8037175c3008593291a47cc33b801b2726015c87790ab1f62162406880330442209c429829b21de0f7c6e190b7048e0b4c611401b80ae438c7d790e90066574441388b101ea344c00d40658c621c5c0a28593291a4e4c40b805704920a6416082472b0e42c40328aa912da3362032c2a900ca407a154cdc3186e308c413883305520e8c91582d321510aa6869847f1f55025e002809685331c5c2c982491016414213cc01313ce1f3c02b814d04f218e20a6c0570eea053213cc7170b261c34160834d013a4a9c39f82490c8209b41048b008447092481c822305823f42111d14d0e2e164c111826d2726523487e914708f6133c09d88b684db003c0114223a29a05c40be809d1ea5053624b82490ece1d6c3278441029a0efa107c717130e2b0c89b87e2829b27943fc82231fde1dfc2c9871d029a053c162805f00c20754152802929561a220a6c9e50f9e088c12f930b0efe3fbc41d86f3029e0b140a8855101ba053410742238ff227da107c7cf13ca003c3c08fef0efe097c36684c5095a1fe402f80611d6e14b2062d68901890736132820f13810726b418c6712cd00060008cf083870004a1741bd800251420dbc001277906ce000881e835300040e641a780021fa20d2c0011039068600088e88303000447340f38ed21d7412f400f801e1b3400786c101e6133a095c037160503ce1a6815d02120074007877501b334f402cd3c712cd005e00b90e907ba43d200bc3df1911003e06c800f0a52005c0d4810900b21dac42d800f0a52528400b40d9801e14a400b81a9021201643af859100ae194c19d829c80b31d34267403fa2c2152a00bc017069a00fc114868100b20d2c00b9219001e14a401f834d059203cc878822709ea03643e6876b0256003c3e6879b007e089c294834d002604d44ee84cf025a0d82095c12b08922aa49ed8cd882572c346228af681b30d3406c874d001e005c06c834d0592113c157844900b20d2c90c8529007e03cc8788229044e17f4ad08d85030217b49cb93c716261eb458682010cad036606c803f04520d3400b800f0a5204ac3bd872d033f27843d284c8825753040c984c481b301641a580172432003c294803f069a0b2407990f1044e0364ad081810bda11245578b13188a03e206cc0590696005c90c800f0a520d3416480f321e205c40cf877b0aa20f3c19294f31ae6036432a4017801e14a43e7834d002e04ac0db864e825700fc124834d002e1f3c0d04017a7fe1d0c0d2400f801e005c01fc34d059d005eb23834d001e005c02c803f0f2e06d402082c903021f3ca798550807f4e5c1a293f10369005e007834d09b25a0ca62400fac8e0d343cb81a7025600fc0de800f002e59840d993dc807f104c206803f237506f60098053225d04ae0958448834f045409580590696486422291b30c7e004c1a6815d1a7e136487590e509062c2439a8599231104ae00987cf034e04ac327866d012206bc15e81b7931611020d7d4db049504ae0959342834f015c9734191840206bca4881db12cd04463e6831e80b30164009834d2c8e1e5c088822904da0ab48dd823b0502268c3be87cf1b09044602c834d0f2e057400982cf13de0a0c11c9011225d016602c834d036d01661a681bd0822079402c93ff0bd20514ab78ac880b306f420881e523660d34009834b03860b3c02c81a702121f343b593bf027224bc1e64059859e0b1c4f781110322113c141828100b208dc19141c3837a10440f291b3069a1cfc0b881c3045207246558d85050107963e781cb8c66193a0e4cf6d0142436487487c11e6d070e02094f304da39044a793ff050106f629393a525da0f0a0dbc4490882192443d8fee83571c149738ea0834b0bbc3c241a1828a197c849419f8e6256d20cec05716c9061609680390ffd0606a8183a126d5058e9e58f3d21d9050ea6085912c5e0bac19d412b8cbe04aa0a0c707085659ca09cc0a1121904ce327812b828a18c432e8ac8821b090c80f40738f8629640fc811f05ee01cc08388d90a9213d40868a850696008c96c84fd14f229f439780c6821b152427a86db1bc647fc27d8a79004629f40b1891e820f0bdc08f958c80e729cc03980f7901a0e3a039ca7301ee2a140868a7d0e5e041c27a82d10dee07e4009888111b248cc12c9365028a0cc420b80730efe1f3c308861304be1df433987290d0e3fe2086ca73020e13e453a410785ee047ca9792c302820cc446c80e9020d03de36d82f703f2378cab88a790046045407b8a7d09f654bc961833111b2041e430891b063903de17b9571004607e436d8de314f2058c292810709de52f407b844b14f639dc961410785ee047c3e1873b234e29c207bd571004614940b184ef297a112c53d89fb284a1d2c44388c680eb29bc52c86f7028a2d3c20b80f714e601cc03a864f00461f3c54281070a220282083c2f72a5e4b0c2b2833111b229c48db8861055103de36d8a5905ee575c54280f70fae2aba07bc41706f2251c1018a810046194428a898c80eb105c17b814514e655c4542893d00e7) (ReplayFast.packedGroup 6 0x5499a412b8256101400a84cc8257006c0958823036a0054a66412b802a3afc2664015802a004c00d85610ade15a46ab4015802a088c0078ab48057109c3de830a802b006c1118013002a197c1ae870f0dd2099c3e9800f0056166455f85ed02561102015c2cf208200aa133c115001e006c111801d0fa6560400982671992591462895750dca1ba437187b3035e166415e8d511aca09e49fb85ed1a96353464e94ff01424b2c5ca84ff224a13aa13cc9ef1411099e00d82c307ee092a111c01b25bd082e3e58c788413006c33741bd93ea0cea0d5c14f009a013c28541a38bee280a0cdc79d0f561744ab74197980e55945e8407980f252720afc59900362afc55a85ed032604ae1be80cb2622013420a40cb80361172039ca8314de01cc53f40bb801e027204bcdc3204101962928737199a081c27181e880570b2c1a08550803f00cc48a882f100e209c458862910be14248fe401b80ae007c58a82470bae006c2d1932d0999006e00e802b00620924167801b0bae00ac6768057125e007cafd80648057006c02b801f162a175c01594b901960f8a015c01b0662007c01882470492175c02b85cd0b82025c05d815f00561ad2085d01100722a1c82f8903083502ee00f90b5003609242eb892f2b0209ec4a28b4f00463cdc23a808b27a9025e58a8145128e1f5c35a84cd00564f7c13f93cd23d610b41844081a03242fcaa88fa6805700ac04089b708722f3a040c439181100ae21c8bac8037053c0188249059e053c00f82490062052c0a8944b00be018402b8b15048e175c0098267003625c466c8f6d2bf6234c1658145128e01ec7608b21263e06ac3db8029126e49fca1683ad054a1d5c13586f911aa06f45da401f803a00ac0a5814f00be018402b80310492198433482470ba6173400982cb059e113c05d897d0d12025c0728081097e007c007854301c61e8c22083ff1a99038e25d8403061102062e680570ba619a4330802b00c2017c0188249029e0b2c123844f01760b3c4be8689012e033409d80130af2512c2eb80811ff205c42f88977003502ee0a5815100be0184009932d0ae604c414f87a30ab600a403d8ef48103004c2e685d30af2175c2a08ff90bce0d3a00fc6610cd200ac0188249029e0b2c22782cf2896017c03082470ba6015c2e68013097e168c4be868906f6008c04b80e522f64b9c27a801f021614b200fc02b006209240a782cb0b9a015c2e986690cc2018402f82470b460b3c227897d0d12025c072801f097e512c20b85d70b8202ec13f820916424c7c5fc8547187223640448087113a02041d440978026113c2bc80290aa20b84a554081819a03947c6820b1f3500ae12380970b4641043308669082e00c412485d700ae19042e0801d01025604676924506920cc42a882cb169e00ac4d8802301d2321c04580e323a252a2040c01d048e025c2d184170bae015c4978081248604e204bc5d70999020602b86690062091c12485d7028a174c2e680812896410426685a3248a154416594b9190e014c0cb89188103015c20b82470bae05142e985c10336068c030822324fe1b0c0408097025602820ddc3ff1855025e0098919037613d47218d6d2d29020604080968447091c2df4209806209242eb950905960b3c2b9826101ca0cc43958cbb097e4e3a0d1c417099a168c2df93de833752e40a7805318d6133c0cd93de832f0514009944b2b0233b48d189450692410426681cf03a211d42d1853f0af206642fa8c870b524a9c88e90348257015c1248247242a01ec01885d7028a174c00985c1254e57ec8f384411096105c334825f07fe1b4c0959041034640dc2b7819927bd04ae009806100be512c0a5835f24fe1b0c1bd95408037065c11180a10492122400d80312051006e02b80a1041211fc2448249025619042c791e9105623d4963801b00624222104c0312bd9006e23a80a10c820824304873f0036438491d8d688447065c050824900ae19042e08fb71f0a3c145268031072a177c7d990f11f3e23ec7d641978492028409580a1048e092402b86411b86409c72f8879203a3bfc8094065814200ec032814f00c6014c858406580ae01940af8b150bae065a0afc7d707f10196050824927aa092405090b500ca015c58a85d708ea52e40a7800d02be063c9404065a03e3ebc6e18475091201948754197829e057e9ee81351599053680f92411f5d04a6a7f823717f1038e95380a12171025e79680a08063025c67680570b9a019424d8497048e004c38b869b0b8200740da815f06f6051448c80a100f63b044958f6724fe19a401885f10da61c0436140978e2e091c04b85a3099a0ad4955409780ca1b342c9871700ca123424d8129012e1734071814d2b0224ba0a6c59300ca173438b848d0936015c09480e3012e0cc42e080130d361aec4da892f0fae49143388417169e008ca54802b0f2629043c58f611781038e24d848d092e004c030805f02a2052ca258191205e07a435d82b501c626d40739441114627f46c74129802600e4002905f1206106c01482b50251025e02b824900ca125c23a92a701424ea2032c5cd0492004c38b8593098a133c04b812f00c2053c0a6939300ca1e448fc879b2bbe4144a7b949f032e51043c3414d812e05343d58278812f025c31c8279056a088a04bc249048e1c5c267814f2896))))) (q (q (q (ReplayFast.packedGroup 6 0x43ac61b882711620574868817721c620bc4479201106603a4123904120da02b400d922b0d2e0b448cc82cf0c36042c66c4177986e20bc4479201091220b447588271066163cad586ab01ea05c437b813b05ee2c1413482472456234a0aec7031026128452790e281a7057480f8c37105a23ac0bb90eb104e22c42c780e92b965264a3f90e30942034c23f814d08a6310426881710a0e483c8724177a1ce42d480f858f0dfe1aacae5949921c5057623895ca815b42a4017906d048e02b42de95ca815b407c61b88271162572ca4c8e21106e438a017d0a9045600bc125901f00930b4c61b88271066214c9158ccf21a2204c871402f8492439c854802f0c1a43aa017c5c10456092c024815d21520b4c24b83a521a200bc5d340498b360574121906d216a092423a847f21c61a2c15f80490dee4f4c9c1800f2bae281c15782668093431401a90e70b0242a470080490276316c86b404985a603442d282ff10ce21b4435883310a6201c478868f04620a5c07885c9009202b43138155060a05dc0d9884704dd05760749611216a0924873824320da42a411390e501d20afc862817f04da0afc862824320da42d485482d3047a057450b82e903a25a0c1b5415da16a008c15f815d278a24ba11ed1cf0d8e2e9a113c0e921d62e0c38541d186e60dc43cd81d105d9066e7ba83a52bb23d8a0c6c08b004501ae3bb8771031a01ac2c88599047901ae0cd824f031a1ddc3b58771053217a42f785ed22c601ac14e93b72432159c3fc9011208251fc11e8227048613dc22190d6847b40443fc824b047a117a14cc19b031a1ddc3fc876b0ebe3a2c14c95a129d50a66711813513a215e411f931084cf0284ad690c48337063400787770ff21dac3af87710c2618440488e8b136a2784a758779044e099a0c6c1fb0eee1dc40cd818d04d2092c11e94b9059d09a62c88268831b1dac3b8818d22c616443d2419b8ee2066c0c682451f95066e2cc829903361dac3bb84490b32003c0fd830d0ff215f47bd806b0dda17bc2f686e1013a4edc90c8b1308410a662f487a4833704b43bb87f9084503e63b5875f033603e42c8829881f30aec3b5875f225216d4a7b82d929820aec0cd87770ee20b6c2cc912928fe12c42be863d252a133c186814f155e03e216dc3a129821ddc3fc86530c3215f42f68fa30dc10b6615d87770ff21dac3af86130c224f0c8ae86310e5244a4323839728fd0aee224865f0c261ddc3fc86110afa2d740cd81bd812213120cdc19b0eee1fe43b88ddd13e61124aec912883371ddc3fc875f033619740de419b83360cea157ccd9260e2aa2154c4991a990a8e35f87a88043008489b86b11b89010602093da83831b5438f869d0f720604a1441b9828a0cea0b9c5670abe09a2061c1b9037e07040618173027d0a6e23785a329090a66257826884f71f344c442798036112200fd0e321d6407c00f8fae8133001404c4271955e11248cd426980361762133d46f08de0b2212dced50675093626184c12515088e78683e91ff502ee05d861a834306847e78223074e3f22111cfcf1f4e028400e8f0707aa3f1c42583a51f89068600d81a108923f220d0c1a107460f2c1ee83e11f8a3f1c7e68f070b622ea423141fb802615742b388f883430e9c1d18fcf1f8a16c4124881300de3e1c65d8dc280df006c03741938c0a02820b0c43729b1057e7b680a082a7183c050412b8b72008a041cbef15c20be45e3406b8b4608fc0c94015802a560400d800f044605842bb92b103ea01ac93f959d11fa0be41ac8bd5176a1ee439280830cde17f49b391b1178a10cc95c82890dfe1be446a909d04d20602041c015099a088c00a801b2b0204ac0b0857700d649fc20b92b12b3a054c8d894fb11aa2324438960905f22ed447e80a7099e482415182930b4608fc00782f917aa1c9408a94bd179a55a40ac923109f64c94042831506620eac12682cf278e020c3754153882e003cac080150036088c0b0857700d649fc958959d05f22f545da87250f7226ac47e80a706b207d40b885fd23622f142a691bf257255a446c83310dfe1a84042880d1182227c94b8a9706320e1408c8bca80d7560400a92b103ea006c111800f02c215dc0a985fd04ce23f41ac80a704f2105c0fd8add17aa2ed403587b90e4a212412d815f177218ac13881a104561b648a2415f801e006cac0801502a617f41338223025605842bb88fd256207d40538279082e07ec5da8add00d6096c19886670cbe3214266811502be0b3a12dc92d17aa1ee43aa917d236107ee17c825a83eb07ec0fa8adc84f3006c13381530bfa560400a92b1001e058413c8bd5176a1c948d88bc508664ae437f90e684f3003cac0816102a6099c2fe82f915b62bbc89c87251d0a4d82133d581002a4ac4007816118222f4c8d791b112c22f8a0a9c01b0446054c9ec8135150d096e89c8add2aca46c20a9c00f2b0200540b0801b044604ac0a9406b882e01ac95841538cde105c958857704b62bb46088bd3173646bc0fa87bf02a60db212dd3d9026a5824337857704ce52e49889011047e090c12d82cb0b3a0a8c77a833f2362133c81b83ad08ea3ce486a87471cc1099e87d86ff21f10586111801b02c2582480b416182c2088c0958341202e285cb4785eb047e1562111d581002a24ba095c0152b0224bc09581150576) (q (ReplayFast.packedGroup 6 0x4b0c46c891b03b20c0c43088c1066207fc1b180f715d62a04143816d181a169c34d80d517fe03a425f8bf7205a303c39880f881ab4f242b680d5024d05b6198835720921cc40b640f7a58603dc46c41d986c657cc5df800f066a303a0cdc00f181d03a61b187d9181a066c57592c32a5e2364198800f101a218448d802318ae56245d780fd01d20c720cdc79d06c62abc3938331001e315c0ec928d02ca066a0ecc2a50337301c5408bd1002621cc90c8a5500c2021207cc0f90ef505b663787cd0d8203e607c877c815b2f44af9904906620d945e88023015a073c0ec816d15d6241c1798c0d2cee2eba056c73117a2004caa595af19d62ebc17a8a81155e303405687cd0d8217bc116825f1406112404e824f033505b65e887cb155e2a040fe801303b205b460192f311b6472c0ea80c9014607a2133d3c517a1096623a93c50a65093e0c68be081b707bc04580da849b1ef434693ec831f2abc00b4157819a410409d9464810b00a411c8920801b063c0064049810a0122012c5ef02ad00460088024847b1afc13d41f783ee0962021c1db008508ce242928e840f028421041158872107a065c5ab0465010e0e78320806b053c01a8043031e4f72021c14f008600ec2534043891e00d415982c1057a004c02194b900a2092c00d85910f4e1c442e787610e9e1a641164043806a0af4a5c80510496006c33a4035806a093c11e4035829e4f7402182c3049208a40a78115006a014c010800d282a186c15182c3049208a4a6d8013049a3472021d4db006a04542d480130076053c12594b9094e16443d389170936136445783e2806b053c1fb8ced003604542d480130076053c125822905860adc02189d72972404482084a70196024486b8667040e106c01a87a306520dac85790c72182429c42a906a822b053c9ee8115001e014413382c30496006c8274267822a003c0a784cf1a8a21a430d424f849e4fbc3198277279a05140bb424f829e404211ec14f047a52e2126c79b029e133c24783e3297108f68088c6b27dd08d614f82e8845f0d3c18d82ca80971dc46e287630095089e0098597156a187441a8b4c837b004c4f9807b1ade18c40d881bc843f10e45b04213831a2a0a063c72f0a46031a0e8c51127c9071621d9315038a08d20e0c46714e906ce84386888357512c22441058142449a06dc6051225010e0a282c3008617f428081ab0366486448892ed276632ac08280db0de221040e080f9131d07061b5911e836706cc0d58501028a166415b82c30086028466882130c3a17ac0e0828125da4ecc65581db020a036c1b584f3223e2fcc88d41c18a0206ac0d980a104260adc66885fd25ee07045428a7114e61c9419a81f71e8a446c1ec8a32838314040d581b301421fe45c792f70a020284109801b056e0b0c02180e9082e199c0e081d10d8507060e086c2842703e42d041d1970a59142d0940b09ea4c5a0e0d2f701d21b7ca1b41b3835605142cc82c300861fe42f681b30c3a17b400780f901221f3c26c84e912bd06ce2f6814524322444957861725da4ecc0ed80b1047603e44d183c901b613ba0d5c1450b320adc16187f9035617b40d99219255e185c9db823b0c0e24ba0d9c5ed028a16643fc801b238a24bc3578ff30c3906ae2808599056e0b0c02187f90366005400d81ab0c2217ac8ee836b014207042bb92b3155649fc958818d16d1070605080150a02010c965818d1eae57ac1e882a91eb506ce28081450586010c3fc810b2432244495792ed04724edc9d98cab03b602c4122823b00de24bc08280db0de2008c1798c51179213cc1ce8bcd163a140c29a41aba8324714497419f9ece51ac7134177888e05da0bfc441195e005a0bbd1b3002d0576224801682af17e40af4153806e4e0203fca1f005201fc8ec414d816e101c254839e826717b430e86190eda04ca03fc07f03d1046e7b380a0822f105c557967d195d04360e0882480df01bc537410baa6e2baa069c44502a503467ac82ce815b1b043a6406f97420a345d7404981d213d40be811a806b4a643ef816e805f0284865401f8142005a003c85310660b4c91380070d1d005e0178faf002e439c01a801e805f053c01d8063029e014c0378049203e00ec00c8117001e0084872802f1b86435c23b84830036438c10f90ea80df014c0108475005e4f54024c24921ad00be2809308804312640d5401f8b0217040248faf21ae014c03790eb216a034c37f8213043600f4086906d004200bc00f845d02761204871869701ca12aca42847300523a1c1de84f080df17040248faf216a034c10d82b9021a00bc83640498b8208bc86b4021874a434402985c10b4615ac988401f8c1a0ac48544017802e173c12480ac802f03a402490e3002e43ac2c590e308fe03a400d824927aa007c80f90e52b5603d414e817102762c1466c4017802600c41078249029a008400b4049a16a004c07480490b2601bc38b8031091a159c2d685af23f2083c00795d701e64394b08819f281a2d4a024c249203e43ac24490b5102643440748c37015a370c413855d0ace15a42d9883320da012491590a905a20394a429199059e0d0430e82ae815b407c61b882f111e201c41388b1216a01bc875920109120574868817721c602b409d8ee7019a03448548697049a09a400b8157155102b680f90b500de) (ReplayFast.packedGroup 6 0x34834803d22a6051447b803300c648641f9804f27b253144974033a1f600640a2879500b22aec22491a4803300341249068801b086c72680191f06003409d814f02a201748f480f5105e46a44478033235a0e9c1d291a52306526425585691d0e0fec20191970ea211d461a4033801a053c02e813b01ea46a4409918302a200647c183a3234a00cc1f3844d2356136c01f4033814243ea006c019001a52e402e8033234a25c41d383a3235a460ca2f9241235100ce00c800d297201747c1821b1c9a30dc417888f0066460c224801b018500ce4259197186a3bec23a8c5b235100660068a87001a00e410d8e4d0276053c0a581510026001402e8029019a2cb40b8809e801b0074006805d0066014484180532306006410d858f008a46ac8a991e9104e20bc4198893111e48ac16882d30012031c1c183a512e209e48d640c780ba11d423f91a915421a5c807842d09a2465c226949d214901167c1848507ce370a006c14f00a2420c280802123563e0c1f38dc308ea086c00682c708ee46a4550829b263a292401b8053230616ac726804523922082061c3a5235903060da812a815b160ca32405980b22a040058aeb03da2f84000842f2712472c46d91a1180d01660118059181a02b4b148bd0815b008c5f0800f181e02b42888c06815b002c01180ad001e303c0098059181a2bac1798baf01822efc19a80012542301a060c341142e0a7c80b823f236e1ce416a40ad8002301c10f836680b3008c603819b00162bac5f0828900022384442923304cd002e82a800b0046066c0058023000201645e88197066a0d5c5df40598016008c1a3800b0046042402c8bf706ea09640e4400b80b22fdc540800b17fe00040b88be1049e301c05680c1181e096497a824d075e300c1988a23177d030602c8bf706ea02b60058bff180e05c40008bd1032e02b47de405980b208145408c0706ea303c1b883470182008a02ccc0700b200045e8931311062374540813f155e4ba202cc0c317a20cc40878c071502002c5ff80010986303453380ad05ea2ebc0e4812d030a0162061c3312879002e60380010186031c5fb80c90046143c07480f717a2002c60680d525762ebc5528bbe8017002c2608aea81ef030c005837515d503a628780c300162bac37986e7175e303406a837517a1035617a80d48193003c061cc0f0186008c3de800b15d62a040fe8001155e1534470888526ee2f4410280c106e1031e00584bf15d5030e0058aeb150207f40978001097e2fdc4558aaf11b6472c06480a312cd002e0058267180e030c6068001155e2172061cc0700160004b148bd10f962a049d78757175e335c5cc400b8046002c60780c317a2031c5d782f3180e145406a40c7818e303425e800b181e008c00080c317a24ddc43f88ed10fa21c4441881917ee562407440c78016303c011800101862f449bb888311ba24ec60340c38016303c6038023018e2fdc25e8c0d1276235443888d9101a07640619208818f008c0058c0f0a2a07b428680ef11b2235c406881504c62efc01180ef03da0ddc92e8bae8017008c00580c72bae2f42063cc07018e12f45fb40c78002492c95f82f3177e56245d7400b980e3034011800128c6002c28780ef0d2a236446b88e1101a2054442923317a2031c5d78377177e2a040aa818317c1031e17b80fc801707b4250800117ee03e45d78107101a03dc46d88e1239622149198bd106ee031c5df8c031502002c5578943019205ec97e41078002220446c923307162f440638c0281f3041c46c80f7843e53ea000c001180d03a60118c0f0a362f443df904903e22efc1a7872504c650d41db8752800303dc0008023278a2f440748121181a03e45d782f309862baa07cc121181a000401193c5028a03e2090c00100464f145e880e9028a0be409382f515d62ebc11b835a8003000454040c385260a7ca1a8bbe800305c407b800115d6030c090813f89863032090d21917a203a437b82f5175e07ec2bb8cd7276e44f413491df088e183c10340c380022baca1e92650fa2303c060c9cd24b255da000c4d500020cc40608bd119de00040608bd1181a0cc44e6837106e659340e7879b0f32303c92c8bbf13d60cac5d7829310c903061b280e8800303dc000812117fe12f4000811f175e06fc4e68c0d28c61024060953d17a2575c1bb8c0f24b22efa000c13b02e227340008c0d28422364470880d110a07dc5e895d7181e49645df837703b100060f98145155e151c46c88d711b6238440688152396030c09f8187017a070c0008359175e0c3c5cc40f797ee03dc0b68cef264e58a41988a8115d60e24011416d81ee2f440b681c7150248645d7943111b223042608bff26763da45f6416d97a203a407b814515d60bcc5d780f98dd24ee490c40f797ee303407b812717a205b4a1e926515020cc43e881fd181e03e493c416d95022fdc60695bd15d607e42a488d9101a05b40ecd40f175d05b65fb8c0d2b7a2bac0fc854901ee049c5e889cd278a0ddcaeb8023177e4dcc607412786c6486207bcbf7181a56f454081fd0a92235c476843901ee2f4448e8baf28062baca1e926506621f4460783f501f31c94abb40f7981a03a417a8baf19ae1312074c0d501d2135401140e9801e4e8460740d586c636dca97833103b203545d78a17046e486206acdb72a5e))) (q (ReplayFast.packedGroup 6 0x1312060c7cf0026549c029801d13e652e435b80910c86493c7438ced0ebe1d64255931b0181055e0f18f5b19da0ce205ec155286a21d440c81a9017a3bda0a9c80900d9050e2ce8ef4827f1e3475e413785965424785831682671f246418bd28257000caae407180e2005a093c069107e532a090ceb7077a1102087c16317b1041e084819082074a9c2d081032096112482592a70cca16841fd810707ce57f2083d14b2259040e03d8d6e80eb0164a8a909500ea10f41458f8b15ad03f649c827e81f318142888cda80ef01dcb3340f7a19242bc4858bf881e30394027403180620112074cbf514f2016421e9629004603c45c88cef123a03a2078d26d2c3103a61988349067a2eec5fd872502aa4db4af483af10ee235446b89bb174e17fc30194cb10e2205447686dd107a50cc311829511c9039eaa181cc81b311d414d8a4681ab0b9416540cf86d64b4c19c40c9816e1ae40598102818f17bc12e40bf8cce005a042c053101d019e08480d880b7016c4c2404f82a2228c0c5404d80360112025c5910ca6050a022c01d155e01142248247002e012c0268f6d009e3bfc957404f9ece3db4993901123ce06e2026c04b0baa1124022804f19de121c026404f809617542248aaf002e091c6c292ae80971124022804b053a48e4713404d833e389c099964c809711241238249008a004c7b395fb0096008410784cd226e41042d18199125d012e02284491eda01ec0b9813b008a09242248b231ece3db45578013031653240a7820f044649544b8892902ae1b241384045955e02840ae40358542039a010c021297100ce2af856f0bda4432012c02527e6011402a967d0c62104c0198035009617b495a90d701f61b0c93f80a126a2390c2159402809700949f9866f00a900d6019802527e6011497b90d6806700949f980550c6259f433785ed21ae004c03093e3019a04ec209804d297202fc05093c30b320c1c1c08804804b011400e801300661904012826503ca072c31996430f3631ac86b866f019e44a49ac80bf195e23fc49780c90a320c1c03091c306ca358c8178689129e055c1c080a0804b435c019801d0cde00d405f9129004a05c400a8caf02960544030805f12ce03244ff8c2b00ce01ec183851900960f5411240258066051433987cf003a19bc0128035017e17f40228caf0192008c1bd86c302f605f46ae8d6300d20d3c181804f060e30dc41388ef010a0944acf8a84804b0094ad993ef00fa230a042d32b1116179412a403380660156022921921ad012e8c383a522ed00ce00e8033018e435c01285b700aa004c025814b02a2018434488a328460212025c04b003a031c02894b92252435c0198025046e08ec0228013202224bc13084552a11032600e8dca818f092c025c033003a090c15690d7245a0282019c0450066090c02540338066053c8948307003a345c09d8265008a002c8d98c371aba1464413882d11de21ac49280c70dee130418082ff21ae244414680a314ee1a0c53d40c780164edc59080c3085222a446a9619263d030e5d2921f17dd00ce8209129018600cc8948045276e24ba061c03d048609f2025d2af21ad00ce820804b017e4edc019404b802652e401d8051009a0a1431d863716c500ce183826521ae0114000944523664b2c4138d5d006623bc492842911522354b0c919e808b031c99380c721be410400e90d7009652e401a80448097031c3ea927721ae008c0a295d719de1bdc89480c306c6007405f80d5009e0c1c28c8153043a0c0441680ef10d6032417e802b05a255b402587d501971c6c3718198818f031c89480c306c6007486b80cb0fa24f1406780bf01d204eca1e806700b2008c183851902a60c042e38f75019205f423a8533233903a600e90d7019e032c3e8879b018e44a48209011099e133423a80e9299a54fc189917f026e277c1838199019219dc2c640e981961f4406380d5a1ae007430d811a819f053c01a8c870235032e061837301960af402780be81974994267847506f2074c808837321ae031c061801d060e0514aeb833d019200acab6809f1bd20a02064cdc30c363202063c7d7128e435a061caaf13424d8a05fcfe916bd013e86b801d009e019e0a8814b2252090c15f917f017e019c1589102817f17f447f809f0562155c86f944b05d224dc74e927e809f44a4121803d00c6013c0a282bf18d645fc15882e92206019c2fe809f21be095c497409f80b24864aeb93c5067a506c01193952a2a222c72a40678cde55b40158c810769017652d89491b22284a022c021023500fe26786a700ca127a019c28d178d00b6034802d019500ae325800080332abc0ae400d867a156a004c00d20d2090c00c91ad21f600cc0049327289600ac9e684b500b10026019814f00ba00640069069048600f4004402b888e46cc8d24009a1f60024000921915764f3422391a4801343ec0a29153027646b48418efd0c82512400e866f27b219b46548f83082e4cb43db802d263e2c8405e80bf285a236448d803f04ca05ac066804506ca45d4158800900560b4c5d8402b8b4a08342e285a704622ecc8e9867f005501161478ba1109e0b5c40381c301e100fe590942d11b2246c46a80bf017a1694106927f126e390c37d85c50b4e09ac16b818117aa069c0e1871f0e461c8439280cf00ce056a019d0fb0032) (q (ReplayFast.packedGroup 6 0x512cb04805700ca0074083922300ba0ce4861405d802a0fb402bc065003a00540a78243007a004c00882bf0572166c93392ab064e017c03384172c12329402b802306d647e40368085218612fc24b85b900ba2c6c98f8919249201ec8ac83fb0731021623a85330465017603682b9219643241a890a706fe160415340158036019400e801100364f6400a803d2022090c4f6904102d600d420b809300ba4b5c79c87d727bd0056042801b104600449ec9609099e024c02e92d702064b943db8015004602448d88d912561024e042801b006a105c09c408580360044565405d8022006c9ec960900fe4b5c3e787d7010a005402e8091866224bc4f5836a810b006c00892d70fae1f3c0ef8035013601fc038841727b2404400984cd1e5a490c42583ff023253349cd80212a7e548c9ef861f26224f3c11d803d0776025a02ec01b00224b5c3eb87cf0f6e01fc9ec801500ba04d403193dd007a533476c4081abbe1194262407f80360192038c4410065019600892de806f04dc167401f81522f1a003c0071ef2007c0188034800f1a6c00f801b000d007e022801f000f3d2c01b8f1d1eea34cc003401f80ca007c30d82ab0ee2389a032c059008a01c201bc0170492009401b814500ca130499380fb016a4862032c06500220c9a032c017048609247ba802b00b23ddc2e382ad212900de121845d0049001e7bc858b006e237c1d28827105e20b44148f63111e23ac3f080650d4e52642558f270aba15a42cf800728a617247a08f0d0c8211bc24492010916154c39f819e80cb3de47b881751cd1016e008861a80af2bcc16f4047a79a05da01fc01b25a900d6008866e80670824008c013007e004420b8caf006600d47b78080806b004420b803f195e18c408b83d70f9e021402b81bc802300fc009807f0c62024c33286670022184c30889f3006a024403284c50f4206c409787290c5a40943978f3525364d04164403581260044332801313e60244267401180fe024c33386650c6200fc05e8783082a02dc0088ab5006a1e8c9888241137e39e201ac05b007e01fc05e8631082a074c0f08093156a00d4008866706f202dc05986650026097c023835d0b32165c267953f019208bc22f405b80fe18c401f80bd082a02dca5c4035802201fc318803f017a105405b8a86802301fc318803f017a105405980b7002644ac00884c30126199c0e983790f06089c01a82c90662016c1c081c080b753fc6f34035812600fc03f80bd0f0619943188415016602dc009912b00c200449068ab5187e1664261822718a2090400e818b03b6039415282b11c7a3534033850501b2055a008c07f0c6200fc05e84150166004c05b912b03160184049866703a60de40f081db0f0619947688ab5018e25ec01a85990486011c17581310dea12fc2568d4d0da251f400882b100b500d661f8ed7054200d4262848d10c502f603f86310126199c2f6861d0b2e01ec1e386650b3206bc00983ff049601440608c851036097c82080bd156a3b4405f80d50331030603081b2817f0ffc318801501a102f603f809307fe17b433386650c6200fc320861d156a15ec2cc8597035e092c00e80511a2e42ec6dc809701420d8ca2581032ab609941208eb9206d025e03d83c700a2007485d80a102064dec8f3868908d61494068409380360202042c03f27e6004c01986310c261cbc74582cc810300fc012407f807e110400d802480cb07ec7bd403f807e03045bd405b948e033ca7f80f6807f18c4042825700fe16f40608013003a3b4401f86931d12104471381c0807f007400d807f010a265431882571c42090c2de90090d4e014ca5c80c100260b3c1988081007e01840a884bf205e019402d8d4d148d019600e863100fe006c04280fb04ae01944998129271d00fe0608053297201fc12186a71c4216f4804801b010a18c412b8995010203ec1df9011007e127c63f8531002a2e3a032c01b00fe02144ca86310ce6095c2de90090d4e02fc5899309028201ec5d48c7f11c60192040c631014202048788bd9093e12fc03280150a61021603f8e210962128412186a70036014ca5c8667004e174468b808501420fc410a90f1012e370c1c18f851d8a40a2042c07f1c4212c433385d10c620214201884b0b7a4024353824300a652e40608047042a0b2c16781d70e7a024c7ac878709d9024e06086310cce021403f8e210962014ca5c82430b7a004c02384030ba2085416782cb03ae1cf42688331052615ec00d835d004e345c425841709421a9c32085fd06c606acac091a32022410426781eb20de154423a849f276e0b4427a8093017a3c5486e8f3f0b8625fa05ed395017a30dc7928f1f0cf6114445d87eb10a20bf4148818d165502f61ac8023105a20ac435884d05f60a440c680a726e206245de8c0b027a02f2049cd17034242cc78b8221104e20ac458884d052206347a68a4f1ea901fe31880c100fe199c04285eb012501fe00d807f0495037682081650d11021612f84b1010901fe03f949901822ad203fc07f007a014c009859929720304a3e8a8f071901fe01e801b00a64c440a586310026054403f85632972030406e840701c20394318801b01f60ae44ca825705620a9400e81ad06d628440a98bf928ae127a023c667008d030606086310c26004c029801b0122191c4f9945d0362) (ReplayFast.packedGroup 6 0x34344805500863bc416282cb01e62d3201bc013001615dc04985f30d1201549098080806b004c0058145007213047b48084802704ec0a88013289650f41ba8aaf06660164a8a941b00d647fc28a88d511ae21c440a8ce3013e45443028a41286a4c3c1314013a432014490c8011028a5124361800b1d42082c01a841724fe4f64b04802327a2236446a88e110c2210c442800d0496053c02f814b00c200dc009836b058a0154152804f0659004e0a29219002251240058ea12c124f6493f8035082e1b0c105802327a2236443088d510862384442800d0496017c0308037008a002c0308099029e345c00180270296017c00893d92c1205147508151059e41d44e3855b00f617ec6af801312321f6c367852f074a134481e807922a9011690c800b006a0034013814500225124750960927b249fc20b86c30416008c9e888d910c2235442188e1110a092c02f8061006e44640a7806d187e2c8449b855d1b22029c828956908ea4a540248e80806f08ac1bd8023066241ec1a780411c860c0c34486db143a028c2f989ab14e62e2c5ea9569065e021c0448293054a0b74171804b0186048c0928a91183209ca005c053006e002c12380fc801700c40298375040a006c005951528364f14671802323fe2354438814f22a250d4149800d059500de029820519c6014c1028145006e00ec0a488a30ab603fc4fe4037801a014c01b92650f36091c996403780620b2c0299327040a006c01b8045003644dc35440538036051490c8091048e0a0a016c03b02121a9403e80d7005a014c0b7409180364864022c0b9087e0112035c1f303de29fa02dc43d2d1500a602d80110bfa003c01483a100322abc224819d013a02840a2800700b2008c9a58213031a144c0f985c7236a53a48ce862714ee01ac3e2809114d900a60148093002211246bd86e71c420092014c0110051024e006824a812300447b2408d802218d2042c4c1016a0206222802480ef11240af404580660112038c359014e0692033c93325d501960578a728027004c4f1404f8026013a031c01304b5017600981a280af004c088405580260752029c01315e5012e0098a1e8083004c817403d80261cca016c01302cd005e009840e801b00f4006806300a60924012800d002a1122006c0170892090c0068017003a063c90c92af279a23fc06940178492015a006d44b001a2abc00b400d82a2338c93287d1289650f41218001155e003494180fd2836064c04f400d805a4f14011944b155e0004a1e82bf056208a493287d10f3a1e643db8151283e09240a5803d0486004c020800d212a545404f85c703e617f444f85fb070a2e0402a8579088e4cdc20a848b08d2287a020c03d04864f3465a88ff088e057a016d3c50046512c557943d02a249943e8879d0f6e507c124814b007a090c020802d009623fc65a89188097000400690952a2a171c0f990a12102463c3f8889e805b017c93287d1278a054467180410046512c55780010f6e507c124814f048601dc03d928313be03f406690952a2a171c0f98f7d20064284840802d113d010601181470141005e0d5801680730044a24402f80224f62014c8bd009500162ff810c800700bc014800507d2000c7ae4029a2e600442248005a2ca00147ae83e1005d001601c8041208645943fc8025000a014ca5c802900c601b409d8151004e46cc07a91690956053406f4041a196459405083e107963d74020915e8007432c050805d00060f940ca916c80bb45cc00880ba804f561c03280270036388402e406580360044750402780e2004401383fb0411009e028965500be009c05094b9095612fc087402780224644013803280a3014400d805d80ae092a028c0150402042400e93fb02960174ae6824300a2004400d806100ce259c0fd960927b247044e3933300f60ad40a1405d803a019c1988107048e00d420b8013002240049ec814b04860804084801d27f604ec00780512b0201844b391c121e6017401480cd00e2041404083ff1e4638a4095847501590176059807080af08a4121801500224f649968035082e512cb04805700ca00740a78151029600f402f805d08ea131404290f11976291caef8145248e32a498f84f5070a1edc299854504a6259c9fd894b11aa0ac407180c311521a642b38219267e24da042c05d08ea090c00a801127b24cb402b814f0296004c04282c901e2135a042c05d0022582401a8057002a05441218085011a01ec76081bb0a9502360328015289600d420b833100ae0044b04805d08ea021400e809102e20414008808d195214ca048c475098a12ac00893d9029600f40098023069a259c0388081143d021600a805f289600740a7824300223ecc083922312323bfc0b4405d802a00f402f824300224f649968035082e512cb04805700ca00740a7814b0026017422580850046024425f848b0c16025c049902f02d21a2402781e7014611843db8a5706de36440824093829e052c16480931bbd025e0a7814b06620dac164809383aa0cb4152804e812313145fc90c3095638e40d0408584a6041c198848b2185017600a803d00be00740a7814b002601741298967056251f4038405d80ba005402f8011006a58240428243007a004c0388531279a04840b38eb703761a22042c01126b5017600a824300224f649968035082e)))) (q (q (ReplayFast.packedGroup 5 0x6c5cb402795ae0d2c186802306622e5c02a8a6d02aa1f1c3598b8c80030004aeb8b9c8003009c5cb8203283e0002013c023171201540138a8b01b63092013c3371336004c536401dabae006e5ce800194da2e6c01c805900020074013802f10ba10cc00d401d80b22e2c21e8001007207f442e8adf0a22181407c89410dfe04fa000c059007200040fe801d00b65864470888500ca2e2c97d880080cb04b44b3401d805e07f492f801d025a259c051870880b7028c02d4059a78a000201cc001278a00da000c00100720052000c015014210cc04583af00ea0004146806502762e2c8a8837700b10196005806480eb0154219808b018901c601082ce80d707f40fc8a588077019c02a92b726ea4b340e28115179d008600a8021006e0514005803b11ed008600a806b004200a400c811a80df00dc00a401382aa1eec21e8515002501b6220802480d74f1404e406594b210d404e818d0032001a009c01301d62532023c28b0c4e21244828931008e1962009d26311ae20540fe801301da098a004d13f0012466c72586aa80c309dc10b405fa5da05fa023c5c10456024a001c003008d0166001807480af000c074402b800600aa000c00300010156001805880a7000c8cf404180060102028c00300dd013e00180948097000c0324049800644da021c0031fc900fe00190468073000c7fb403780064862019c00328f100be0018c1c804f000c57a401d8006305a00dc003184d00660018448802b000c00c4011950a29c419a8a7280070074028800d006618cc635803900360044046802f006e00fc00a809302760184013814f0006010c9d94033802a006c005944b0066105c01380511fce008c0a78c7302f64aa40e040138a2a498c46b88ed102a235443888e1087a1ef41aa968d286a055477b872510ee021c3a9867d023a01c40d380a5024d003e02483310692003c03f8aaf07020412007c04906860d2401486c100ae172c02c800f21ee40fc11e9531097a004c1e18076801f01242e58aaf0d8200a402b8349001e0cc46f39531224e1124954800680931b04014874c808b190409940438296013a020c00b0215004600892da807f4efc008803e8073004449140378022582201ac43103a100b60068822802702d4909400b8026002c0498239005a00449ec9609006a4b6ca258577028a04ec0a58061001a52e401380510006013c9d940038132008c066803700720b14152948506d6577c036800308ea4a540568f1880730d3c02082b529c6037201bd17b059d00b6009800b005a4bb41cd8080805b004c0058577012608e42f9802d006e38842ed84bf006a004c0058577028a) (q (ReplayFast.packedGroup 4 0x10402980670d5a29cc00887268007015400192b1125e007c0198041006e0a3403b80751796226c041401f8006009c2e091b1125e4ac402a80450036334c03b86250105000e01385c100aa173c2ea87110e32000c0208037028a00fc0008063002e00f41a992cb0e8201440fa828d0f76047c5da8bcd02b2014c02a843b02c2227c46a8385034e01c400f4003804e1c643888031004217040bf802d0002017c001804b0f6a0914165402d80ce09d402a86272b762f3c3fe8a7e804f00a4006802d002a00e4050400180de0002007c00f007500060138000803b0074000405f80be0002001c0030001001e003902280fb001c080407b800e077203cc00702f101de89e800080eb335c0004071a426000201bc265006d01be351800080db24740004065800e19e202ed3b70001016e058800080b3001c80c404b8c7a0002023c237000100e60038019164500be05380ab011d009e07386e900ba044a012c03100e1001e010800680130154020803300a2012c2e38368800f013461b882d11d6006403380290436419c00a80550016051405085e3202200b401283811ece3db400384a323ce2114004857529990076976839b00d9006e21e88c5008d000600d8b8b00020cf400d8b8b19de00745cb401b86c601ba000c00115ae4c9c5c48001004e) (ReplayFast.packedGroup 3 0xd240058c0b087a1f1c57780091822500c00d806d1765002e000805506620cf41a380230012002c010800f00620274a6685c700f1003e004800f00020154010802920820664024801500320192007c055099a01d41458014801701544e98bc11812004c576400980aa0004010834700460d24014800900621b1c049807b00ae145c80880ef00c2002c00e40098042410402680088017015452c86fd15d1002600087d51486032a000c0010007002c00a4001804e000c000800f02e6002401b8043008e01740f0805b046a0982007c00d00b1000600180270b9e1754388800f008200dc0a2800100c6005c028811f009e))) (q (ReplayFast.packedGroup 2 0xba004c00119de0cc4b1480230faa1bdc0038a7f1c5e575c5388a850e4a1e4c108858500aa001c53f806b0e4a00d428a815514b21f1c8ff84090f26235446b8871102a0c449ce82630cb601a407687ee800f000c006800900024f140118cef0052008401282cf013a533403e800700562042004c0550002) (q (ReplayFast.packedGroup 1 0x2a0c03587c7127e4f14aeb837700462a1453894e71276145439281550422290446a88d7006a06042048603102a1b4c36b86f904c606dc00280ed0fda) (ReplayFast.packedGroup 0 0x1800100aa001c004807300da189c1ac8a5914fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39268 : (runProg 6 (evenMask 217) (s39268,get4 s39268 0) p39268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h68 h72 h84 h86 h88 h90 h92 h100 h102 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s39268 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,Z7162,(R u1 Z4 1)⟩,⟨(R u79 Z785 79),Z4496,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2009,(R (R (R Z5408 u22 22) u86 86) u112 112),Z2009,Z2009⟩,⟨Z2761,(R Z6373 u88 88),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z239 65),Z3616,Z7392,(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z4796 u22 22) u72 72) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2146,(R Z5743 u112 112),Z2146,Z2146⟩,⟨(R u49 Z2929 49),Z6586,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3829,Z7587,(R u90 Z491 90)⟩,⟨(R (R Z1420 u20 20) u26 26),Z4997,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2354,Z6043,Z2354,Z2354⟩,⟨(R Z3092 u44 44),Z6711,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z691,Z4140,Z7795,Z691⟩,⟨(R u36 (R u34 Z1723 34) 36),(R Z5183 u112 112),(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6182,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3228,Z7034,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3464,(R Z7209 u88 88),(R u65 Z29 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4612 u102 102),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u36 Z2036 36),Z5463,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2806,Z6418,Z2806,Z2806⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3661,Z7483,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u90 Z1264 90),(R Z4857 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2189,(R Z5802 u102 102),Z2189,Z2189⟩,⟨Z2977,Z6608,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z519 15),Z3864,(R Z7639 u92 92),(R u15 Z519 15)⟩,⟨Z1490,Z5041,Z1490,Z1490⟩,⟨Z2370,Z6078,Z2370,Z2370⟩,⟨(R u63 Z3126 63),Z6914,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z712,(R (R Z4261 u22 22) u86 86),Z7830,Z712⟩,⟨Z1817,(R (R Z5341 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u49 Z2595 49),Z6226,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3252 127),Z7071,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3525,Z7244,(R u65 Z67 65)⟩,⟨Z969,Z4700,Z969,Z969⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),Z5606,(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,⟨Z2859,(R Z6468 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z369,Z3719,(R Z7513 u88 88),Z369⟩,⟨(R u90 Z1333 90),(R (R Z4898 u72 72) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u108 Z2278 108),Z5838,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u90 Z3004 90),Z6641,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z3986 u22 22) u72 72) u86 86),(R Z7672 u92 92),(R Z588 u44 44)⟩,⟨(R u90 Z1532 90),(R (R Z5083 u22 22) u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6114 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3182,Z6964,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4290 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),(R (R Z5361 u22 22) u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2647,Z6279,Z2647,Z2647⟩,⟨(R u63 Z3269 63),Z7106,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3575,Z7282,(R u84 (R u68 Z181 68) 84)⟩,⟨(R Z1074 u86 86),(R Z4749 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2116,Z5662,Z2116,Z2116⟩,⟨Z2891,Z6512,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z449 65),Z3764,(R Z7545 u88 88),(R u65 Z449 65)⟩,⟨Z1366,(R (R Z4944 u22 22) u86 86),Z1366,Z1366⟩,⟨Z2329,Z5895,Z2329,Z2329⟩,⟨(R u63 Z3037 63),Z6671,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4058 u22 22) u86 86),Z7710,(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5146,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6147,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3212,Z6991,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z751 79),(R Z4336 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u34 Z1937 34),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u49 Z2707 49),Z6326,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3320,Z7126,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,Z7170,(R u1 Z12 1)⟩,⟨Z811,Z4508,Z811,Z811⟩,⟨Z2019,(R (R (R Z5413 u22 22) u86 86) u112 112),Z2019,Z2019⟩,⟨(R Z2776 u22 22),(R Z6379 u88 88),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z258,Z3632,(R Z7410 u88 88),Z258⟩,⟨Z1191,(R Z4806 u72 72),Z1191,Z1191⟩,⟨(R u34 Z2156 34),Z5752,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u113 Z2943 113),Z6591,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3842,Z7611,(R u90 Z497 90)⟩,⟨Z1456,(R Z5008 u112 112),Z1456,Z1456⟩,⟨Z2358,Z6051,Z2358,Z2358⟩,⟨(R Z3096 u44 44),Z6890,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z696,Z4160,Z7801,Z696⟩,⟨(R u36 Z1771 36),(R (R Z5315 u22 22) u86 86),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2548 49),Z6199,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3235 63),Z7042,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R Z7214 u88 88),(R u65 Z34 65)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4638,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z2040,Z5491,Z2040,Z2040⟩,⟨(R u63 Z2824 63),Z6428,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3680,(R Z7494 u88 88),(R u15 Z309 15)⟩,⟨(R u90 Z1271 90),(R (R Z4870 u72 72) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2214 u44 44),(R Z5808 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2988 u26 26),Z6620,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z539 79),Z3874,(R Z7653 u92 92),(R u79 Z539 79)⟩,⟨Z1495,Z5050,Z1495,Z1495⟩,⟨Z2393,Z6090,Z2393,Z2393⟩,⟨(R u63 Z3140 63),Z6930,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z716,(R (R Z4268 u22 22) u86 86),Z7842,Z716⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R Z5346 u22 22) u86 86),(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,⟨(R u49 Z2608 49),Z6234,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3256 127),(R Z7084 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3542,Z7258,(R u1 Z102 1)⟩,⟨(R u84 (R u68 Z1012 68) 84),(R Z4712 u112 112),(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R Z5623 u102 102),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,⟨Z2871,(R Z6482 u92 92),Z2871,Z2871⟩⟩,⟨⟨(R Z378 u4 4),Z3733,(R Z7518 u88 88),(R Z378 u4 4)⟩,⟨(R (R u90 Z1337 90) u92 92),Z4908,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z5849 u112 112),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨Z3008,Z6647,Z3008,Z3008⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4016 u72 72) u102 102),(R Z7677 u92 92),(R u108 Z595 108)⟩,⟨(R u90 Z1539 90),(R (R Z5087 u22 22) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2477 u44 44),Z6125,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3195,(R Z6974 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4298 u22 22) u86 86) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1923,(R (R Z5366 u22 22) u86 86),Z1923,Z1923⟩,⟨(R Z2669 u20 20),Z6287,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨(R u63 Z3273 63),(R Z7111 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3582,Z7292,(R u1 Z200 1)⟩,⟨Z1133,(R (R Z4764 u72 72) u112 112),Z1133,Z1133⟩,⟨Z2128,(R Z5698 u112 112),Z2128,Z2128⟩,⟨Z2902,Z6524,Z2902,Z2902⟩⟩,⟨⟨Z459,Z3771,(R Z7550 u88 88),Z459⟩,⟨(R Z1388 u92 92),(R (R (R Z4948 u22 22) u86 86) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2341,Z5931,Z2341,Z2341⟩,⟨(R u127 Z3051 127),Z6694,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4072,Z7720,(R u79 Z658 79)⟩,⟨Z1624,(R Z5160 u102 102),Z1624,Z1624⟩,⟨(R u113 Z2531 113),Z6158,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3216,Z7012,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z757 79),Z4426,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u34 Z1943 34),(R (R Z5391 u22 22) u86 86),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2727 113),Z6340,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3327,Z7142,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3449,Z7186,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4538 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2027,(R (R Z5417 u22 22) u86 86),Z2027,Z2027⟩,⟨Z2781,(R Z6391 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R Z271 u22 22),Z3641,Z7441,(R Z271 u22 22)⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R Z4834 u72 72) u112 112),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2168,(R (R Z5792 u102 102) u112 112),Z2168,Z2168⟩,⟨(R u113 Z2953 113),Z6596,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3848,Z7622,(R u90 Z502 90)⟩,⟨Z1470,(R (R Z5025 u102 102) u112 112),Z1470,Z1470⟩,⟨Z2362,Z6059,Z2362,Z2362⟩,⟨(R u108 Z3105 108),Z6899,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z704,(R Z4174 u112 112),Z7813,Z704⟩,⟨(R Z1791 u33 33),(R (R Z5320 u22 22) u86 86),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2568 113),Z6208,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3241 63),Z7050,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3496,(R Z7230 u92 92),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z939 u20 20),(R Z4658 u112 112),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2044,Z5591,Z2044,Z2044⟩,⟨(R u127 Z2840 127),Z6440,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3697,(R (R Z7503 u88 88) u92 92),(R u79 Z340 79)⟩,⟨(R u90 Z1319 90),(R (R Z4874 u72 72) u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u108 Z2223 108),(R (R Z5812 u102 102) u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2992,Z6626,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),Z3880,(R Z7659 u92 92),(R u79 Z550 79)⟩,⟨Z1500,(R (R Z5073 u22 22) u86 86),Z1500,Z1500⟩,⟨(R (R Z2398 u102 102) u112 112),Z6095,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3154 127),(R Z6948 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z720,(R (R (R Z4277 u22 22) u86 86) u102 102),Z720,Z720⟩,⟨(R Z1892 u33 33),(R (R Z5350 u22 22) u86 86),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2623 113),Z6250,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3260 127),(R Z7089 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3551,Z7266,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1044 u22 22),Z4724,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2104 u33 33),Z5637,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2878,(R Z6487 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z414 1),Z3746,(R Z7532 u88 88),(R u1 Z414 1)⟩,⟨Z1341,(R Z4917 u112 112),Z1341,Z1341⟩,⟨Z2295,(R Z5859 u112 112),Z2295,Z2295⟩,⟨Z3012,Z6658,Z3012,Z3012⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R (R Z4034 u72 72) u112 112),(R Z7685 u92 92),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1553,(R Z5118 u102 102),Z1553,Z1553⟩,⟨(R u49 Z2510 49),Z6136,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3199,(R Z6979 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4304 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u34 Z1929 34),(R (R Z5370 u22 22) u86 86),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2684,Z6298,Z2684,Z2684⟩,⟨(R u127 Z3294 127),(R Z7116 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3589,Z7331,(R u65 Z221 65)⟩,⟨Z1154,(R (R (R Z4787 u22 22) u72 72) u86 86),Z1154,Z1154⟩,⟨Z2134,(R (R Z5721 u102 102) u112 112),Z2134,Z2134⟩,⟨(R Z2909 u88 88),Z6571,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z480 u26 26),Z3797,(R Z7556 u88 88),(R Z480 u26 26)⟩,⟨Z1393,Z4953,Z1393,Z1393⟩,⟨Z2345,Z5951,Z2345,Z2345⟩,⟨(R u127 Z3062 127),Z6702,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,(R Z4088 u102 102),Z7729,Z671⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5164 u102 102),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2535 113),Z6163,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3220,Z7016,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z761 15),Z4448,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1983,(R (R Z5396 u22 22) u86 86),Z1983,Z1983⟩,⟨(R u113 Z2738 113),(R Z6350 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3376,Z7149,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R (R Z7203 u88 88) u92 92),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4604 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z2031 36),Z5443,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6402 u92 92),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3651,Z7465,(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1257 u26 26),(R (R Z4840 u72 72) u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2175 108),(R (R Z5798 u102 102) u112 112),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2961,Z6602,Z2961,Z2961⟩⟩,⟨⟨Z512,Z3859,(R Z7634 u92 92),Z512⟩,⟨Z1479,Z5035,Z1479,Z1479⟩,⟨Z2366,Z6071,Z2366,Z2366⟩,⟨(R u108 Z3114 108),Z6906,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z708,Z4188,Z7820,Z708⟩,⟨(R Z1812 u100 100),(R (R Z5324 u22 22) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2574 113),Z6219,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3248 127),Z7057,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3517,(R Z7236 u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u84 Z949 84),Z4688,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u36 Z2048 36),(R Z5599 u102 102),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2849 127),(R Z6458 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3704,(R (R Z7508 u88 88) u92 92),(R u79 Z346 79)⟩,⟨(R u90 Z1323 90),(R (R Z4885 u72 72) u112 112),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2230,(R Z5819 u112 112),Z2230,Z2230⟩,⟨(R u90 Z2998 90),Z6632,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z3910 u22 22) u86 86),(R Z7667 u92 92),(R u79 Z557 79)⟩,⟨Z1516,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6102,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3165 127),(R Z6955 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4284 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1897 u33 33),(R (R Z5355 u22 22) u86 86),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u113 Z2634 113),Z6267,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3265 63),(R Z7094 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,Z7274,(R u65 Z128 65)⟩,⟨Z1064,(R (R (R Z4735 u22 22) u72 72) u86 86),Z1064,Z1064⟩,⟨(R Z2109 u33 33),(R Z5649 u112 112),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2884,Z6503,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z440 65),Z3760,(R Z7539 u88 88),(R u65 Z440 65)⟩,⟨Z1355,(R (R Z4939 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2319,(R Z5871 u112 112),Z2319,Z2319⟩,⟨(R u63 Z3024 63),Z6664,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4044 u72 72),Z7701,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5134 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z6142,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3208,Z6985,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4310 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1933,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1933,Z1933⟩,⟨(R Z2694 u100 100),Z6318,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨(R Z3316 u112 112),Z7121,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3602,Z7379,(R u65 Z232 65)⟩,⟨Z1171,(R (R (R Z4792 u22 22) u72 72) u86 86),Z1171,Z1171⟩,⟨Z2142,Z5735,Z2142,Z2142⟩,⟨(R u49 Z2917 49),Z6576,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3817,(R Z7564 u88 88),(R Z484 u26 26)⟩,⟨Z1413,Z4984,Z1413,Z1413⟩,⟨Z2350,Z6035,Z2350,Z2350⟩,⟨Z3075,Z6707,Z3075,Z3075⟩⟩,⟨⟨Z684,Z4120,Z7778,Z684⟩,⟨(R (R Z1657 u88 88) u92 92),Z5176,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2540 113),Z6170,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3224,Z7021,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z765 15),Z4464,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2002,(R (R Z5401 u22 22) u86 86),Z2002,Z2002⟩,⟨(R u113 Z2745 113),(R Z6366 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3395,Z7155,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,Z7167,(R u1 Z5 1)⟩,⟨(R u79 Z787 79),(R Z4498 u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2010,(R (R Z5409 u22 22) u86 86),Z2010,Z2010⟩,⟨Z2764,(R Z6374 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z244,Z3618,Z7397,Z244⟩,⟨(R Z1180 u88 88),(R (R (R Z4797 u22 22) u72 72) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u34 Z2153 34),(R Z5747 u112 112),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u49 Z2930 49),Z6587,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z492,Z3830,Z7598,Z492⟩,⟨Z1447,(R Z5003 u102 102),Z1447,Z1447⟩,⟨Z2355,(R Z6046 u88 88),Z2355,Z2355⟩,⟨Z3093,Z6884,Z3093,Z3093⟩⟩,⟨⟨Z693,Z4144,Z7796,Z693⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5186,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2545 49),(R Z6186 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3229,Z7036,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3465,(R Z7211 u88 88),(R u65 Z30 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4616 u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u36 Z2037 36),(R Z5474 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z2811 63),Z6423,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z300,Z3665,Z7486,Z300⟩,⟨(R u90 Z1265 90),(R Z4858 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2203,(R (R Z5803 u102 102) u112 112),Z2203,Z2203⟩,⟨Z2979,Z6615,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z524 15),Z3866,(R Z7640 u92 92),(R u15 Z524 15)⟩,⟨Z1491,(R Z5043 u112 112),Z1491,Z1491⟩,⟨Z2380,Z6079,Z2380,Z2380⟩,⟨(R u63 Z3127 63),Z6915,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z713,(R (R Z4262 u22 22) u86 86),Z7831,Z713⟩,⟨(R u36 (R u34 Z1819 34) 36),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R u49 Z2597 49),Z6227,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3253 127),Z7078,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,Z7245,(R u65 Z69 65)⟩,⟨(R u84 (R u68 Z999 68) 84),Z4704,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5607,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨Z2863,(R Z6470 u92 92),Z2863,Z2863⟩⟩,⟨⟨(R Z375 u4 4),Z3721,(R Z7514 u88 88),(R Z375 u4 4)⟩,⟨(R u90 Z1334 90),(R (R Z4899 u72 72) u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u108 Z2284 108),(R Z5839 u112 112),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3005,Z6642,Z3005,Z3005⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R (R Z3988 u22 22) u72 72) u86 86),(R Z7674 u92 92),(R (R Z590 u4 4) u44 44)⟩,⟨(R u90 Z1533 90),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6115 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3186,Z6970,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4292 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1919 u102 102),(R (R Z5362 u22 22) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u36 Z2655 36),Z6282,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨(R u63 Z3270 63),(R Z7107 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u100 100),Z3578,Z7287,(R (R (R u68 Z189 68) u72 72) u100 100)⟩,⟨Z1075,(R (R (R Z4752 u22 22) u72 72) u86 86),Z1075,Z1075⟩,⟨Z2121,(R (R Z5676 u102 102) u112 112),Z2121,Z2121⟩,⟨Z2896,Z6518,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z450 65),Z3765,(R Z7546 u88 88),(R u65 Z450 65)⟩,⟨Z1367,(R (R Z4945 u22 22) u86 86),Z1367,Z1367⟩,⟨Z2330,Z5903,Z2330,Z2330⟩,⟨(R u127 Z3045 127),Z6690,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4060 u22 22) u86 86),Z7714,(R u79 Z648 79)⟩,⟨Z1606,(R Z5157 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2528 113),Z6153,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3213,Z7002,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z752 79),Z4340,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1940,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1940,Z1940⟩,⟨(R u49 Z2717 49),Z6334,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3323,Z7127,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3432,Z7171,(R (R u1 Z18 1) u33 33)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4512,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2022,(R (R (R Z5414 u22 22) u86 86) u112 112),Z2022,Z2022⟩,⟨(R Z2777 u22 22),(R Z6386 u88 88),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z262,Z3635,Z7422,Z262⟩,⟨Z1192,(R (R Z4809 u72 72) u112 112),Z1192,Z1192⟩,⟨(R u108 Z2163 108),(R Z5789 u102 102),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2946 113),Z6592,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z498,Z3843,Z7614,Z498⟩,⟨Z1464,Z5011,Z1464,Z1464⟩,⟨Z2359,(R Z6054 u92 92),Z2359,Z2359⟩,⟨(R Z3097 u44 44),Z6893,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z697,Z4168,Z7802,Z697⟩,⟨(R u36 Z1772 36),(R (R Z5316 u22 22) u86 86),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6202,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u63 Z3237 63),Z7046,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z7226,Z35⟩,⟨Z917,Z4640,Z917,Z917⟩,⟨(R u36 Z2041 36),(R Z5499 u112 112),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u63 Z2826 63),Z6434,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3683,(R Z7495 u88 88),(R u15 Z314 15)⟩,⟨Z1274,(R (R Z4871 u72 72) u102 102),Z1274,Z1274⟩,⟨(R u108 Z2217 108),(R Z5809 u102 102),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2989 u26 26),Z6622,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z543 79),Z3875,(R Z7654 u92 92),(R u79 Z543 79)⟩,⟨Z1496,(R Z5052 u112 112),Z1496,Z1496⟩,⟨(R (R Z2395 u102 102) u112 112),Z6091,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3151 127),Z6943,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z717,(R (R Z4269 u22 22) u86 86),Z7851,Z717⟩,⟨Z1871,(R (R Z5347 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u49 Z2610 49),(R Z6238 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3257 127),(R Z7086 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3546,Z7262,(R u1 Z104 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),(R Z4714 u112 112),(R (R (R u84 Z1018 84) u88 88) u92 92),(R (R (R u84 Z1018 84) u88 88) u92 92)⟩,⟨Z2083,Z5632,Z2083,Z2083⟩,⟨Z2872,(R Z6483 u92 92),Z2872,Z2872⟩⟩,⟨⟨(R Z379 u4 4),Z3735,(R Z7519 u88 88),(R Z379 u4 4)⟩,⟨(R (R u90 Z1338 90) u92 92),Z4910,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z5853 u112 112),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u90 Z3009 90),Z6650,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R Z4018 u72 72),(R Z7682 u92 92),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1542,Z5091,Z1542,Z1542⟩,⟨Z2478,Z6126,Z2478,Z2478⟩,⟨Z3196,(R Z6975 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4300 u22 22) u86 86) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u34 Z1925 34),(R (R Z5367 u22 22) u86 86),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2678,Z6290,Z2678,Z2678⟩,⟨(R u63 Z3274 63),(R Z7112 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3585,(R Z7309 u88 88),(R u1 Z201 1)⟩,⟨Z1136,(R Z4767 u72 72),Z1136,Z1136⟩,⟨Z2130,(R Z5704 u112 112),Z2130,Z2130⟩,⟨Z2906,Z6526,Z2906,Z2906⟩⟩,⟨⟨Z460,Z3773,(R Z7551 u88 88),Z460⟩,⟨(R Z1389 u92 92),(R (R Z4949 u22 22) u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2342,Z5939,Z2342,Z2342⟩,⟨(R u127 Z3056 127),Z6695,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4076,Z7722,(R u79 Z659 79)⟩,⟨Z1629,(R (R Z5161 u102 102) u112 112),Z1629,Z1629⟩,⟨(R u113 Z2532 113),Z6159,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3217,Z7013,Z3217,Z3217⟩⟩,⟨⟨Z758,Z4428,Z758,Z758⟩,⟨Z1944,(R (R (R Z5393 u22 22) u86 86) u112 112),Z1944,Z1944⟩,⟨(R u113 Z2731 113),Z6342,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3328,Z7144,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R Z7188 u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4548,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2028,Z5432,Z2028,Z2028⟩,⟨Z2790,(R Z6394 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R Z272 u22 22),Z3642,Z7454,(R Z272 u22 22)⟩,⟨Z1235,(R Z4835 u72 72),Z1235,Z1235⟩,⟨Z2169,(R Z5795 u102 102),Z2169,Z2169⟩,⟨(R u113 Z2955 113),Z6598,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z503,Z3849,Z7629,Z503⟩,⟨Z1471,(R Z5027 u102 102),Z1471,Z1471⟩,⟨Z2363,Z6066,Z2363,Z2363⟩,⟨Z3108,Z6900,Z3108,Z3108⟩⟩,⟨⟨Z705,(R Z4176 u112 112),Z7815,Z705⟩,⟨Z1808,(R (R Z5321 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u113 Z2569 113),Z6210,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3242 63),Z7051,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R Z7231 u92 92),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z4660 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2045,Z5593,Z2045,Z2045⟩,⟨(R u127 Z2841 127),Z6442,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3699,(R (R Z7504 u88 88) u92 92),(R u79 Z341 79)⟩,⟨(R u90 Z1320 90),(R (R Z4875 u72 72) u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2224 108),(R (R Z5813 u102 102) u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2994,Z6627,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z551 79),Z3881,(R Z7660 u92 92),(R u79 Z551 79)⟩,⟨Z1503,(R (R Z5075 u22 22) u86 86),Z1503,Z1503⟩,⟨(R (R Z2400 u102 102) u112 112),Z6096,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3162 127),(R Z6950 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z721,(R (R (R Z4278 u22 22) u86 86) u102 102),Z721,Z721⟩,⟨(R Z1893 u33 33),(R (R Z5351 u22 22) u86 86),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2624 113),Z6258,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3261 127),(R Z7091 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3553,Z7269,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1046 u22 22),Z4728,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2105 u33 33),(R Z5639 u112 112),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2880,(R Z6490 u92 92),Z2880,Z2880⟩⟩,⟨⟨(R u1 Z415 1),Z3756,(R Z7533 u88 88),(R u1 Z415 1)⟩,⟨Z1343,Z4919,Z1343,Z1343⟩,⟨Z2300,(R Z5863 u112 112),Z2300,Z2300⟩,⟨Z3018,Z6659,Z3018,Z3018⟩⟩,⟨⟨Z618,(R (R Z4036 u72 72) u112 112),(R Z7687 u92 92),Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5120,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),Z6138,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3200,(R Z6980 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4305 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u34 Z1930 34),(R (R Z5371 u22 22) u86 86),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u84 Z2686 84),(R Z6302 u92 92),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨(R u127 Z3295 127),(R Z7117 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3591,(R Z7334 u92 92),(R u65 Z225 65)⟩,⟨Z1155,(R (R (R Z4788 u22 22) u72 72) u86 86),Z1155,Z1155⟩,⟨Z2135,(R Z5723 u102 102),Z2135,Z2135⟩,⟨(R Z2910 u88 88),Z6572,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z481,Z3810,(R Z7561 u88 88),Z481⟩,⟨Z1400,Z4955,Z1400,Z1400⟩,⟨Z2347,Z6030,Z2347,Z2347⟩,⟨(R u127 Z3063 127),Z6703,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z676,Z4104,Z7730,Z676⟩,⟨(R (R Z1654 u88 88) u92 92),Z5167,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2536 113),Z6164,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3221,Z7018,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z762 15),Z4452,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1989,(R (R Z5398 u22 22) u86 86),Z1989,Z1989⟩,⟨(R u113 Z2739 113),(R (R Z6354 u88 88) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3378,Z7150,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R Z7206 u88 88),(R u65 Z26 65)⟩,⟨Z864,(R (R Z4606 u102 102) u112 112),Z864,Z864⟩,⟨Z2032,Z5457,Z2032,Z2032⟩,⟨(R (R Z2803 u86 86) u102 102),Z6406,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3652,Z7470,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R Z1259 u26 26),(R Z4848 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2178 108),(R Z5799 u102 102),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2965,Z6603,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z513 15),Z3860,(R Z7635 u92 92),(R u15 Z513 15)⟩,⟨Z1480,Z5037,Z1480,Z1480⟩,⟨Z2367,Z6074,Z2367,Z2367⟩,⟨(R Z3119 u92 92),Z6909,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z709,(R (R Z4253 u22 22) u86 86),Z7821,Z709⟩,⟨(R Z1813 u100 100),(R (R Z5325 u22 22) u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2576 113),Z6222,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3249 127),Z7062,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3519,(R Z7237 u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u84 Z950 84),Z4692,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z2049 36),Z5601,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2850 127),(R Z6460 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z349 u72 72),Z3706,(R (R Z7509 u88 88) u92 92),(R Z349 u72 72)⟩,⟨(R u90 Z1324 90),(R Z4886 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2241,(R Z5824 u112 112),Z2241,Z2241⟩,⟨(R u90 Z3001 90),Z6638,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z565,Z3922,(R Z7669 u92 92),Z565⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5080 u22 22) u86 86),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6103,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3166 127),(R Z6956 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4285 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1911,(R (R Z5356 u22 22) u86 86),Z1911,Z1911⟩,⟨(R u113 Z2635 113),Z6268,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3266 63),Z7096,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3560,Z7275,(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R Z4738 u72 72),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2110,Z5656,Z2110,Z2110⟩,⟨Z2885,Z6504,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z441 65),Z3761,(R Z7542 u88 88),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z4940 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2326,Z5879,Z2326,Z2326⟩,⟨(R u63 Z3025 63),Z6667,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z643,(R Z4048 u72 72),Z7702,Z643⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5139 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6143,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3209,Z6988,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4312 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1934,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1934,Z1934⟩,⟨Z2700,Z6322,Z2700,Z2700⟩,⟨Z3317,Z7122,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3613,Z7380,(R u65 Z233 65)⟩,⟨Z1174,(R (R (R Z4793 u22 22) u72 72) u86 86),Z1174,Z1174⟩,⟨Z2143,Z5736,Z2143,Z2143⟩,⟨(R u49 Z2920 49),Z6578,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3823,(R Z7566 u88 88),(R Z485 u26 26)⟩,⟨(R (R Z1415 u20 20) u26 26),Z4986,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2351,Z6038,Z2351,Z2351⟩,⟨Z3080,Z6708,Z3080,Z3080⟩⟩,⟨⟨Z688,(R (R Z4126 u22 22) u86 86),Z7779,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5177,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z6174,Z2541,Z2541⟩,⟨Z3225,Z7026,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z766 15),Z4468,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2004,(R (R Z5402 u22 22) u86 86),Z2004,Z2004⟩,⟨Z2750,(R Z6367 u88 88),Z2750,Z2750⟩,⟨Z3397,Z7156,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z7168,(R u1 Z8 1)⟩,⟨(R u79 Z790 79),Z4502,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2015,(R (R Z5411 u22 22) u86 86),Z2015,Z2015⟩,⟨Z2767,(R Z6375 u88 88),Z2767,Z2767⟩⟩,⟨⟨Z247,Z3619,(R (R Z7399 u88 88) u92 92),Z247⟩,⟨Z1181,(R (R (R Z4798 u22 22) u72 72) u86 86),Z1181,Z1181⟩,⟨(R u34 Z2154 34),(R Z5748 u112 112),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u49 Z2932 49),Z6588,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3831,Z7604,(R u90 Z495 90)⟩,⟨Z1452,Z5005,Z1452,Z1452⟩,⟨Z2356,(R Z6047 u88 88),Z2356,Z2356⟩,⟨(R Z3094 u44 44),(R Z6887 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z694,(R Z4154 u102 102),Z7799,Z694⟩,⟨Z1765,(R Z5189 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2546 49),Z6190,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3233 63),(R Z7039 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3467,(R Z7212 u88 88),(R u65 Z31 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4620 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2038,(R (R Z5477 u102 102) u112 112),Z2038,Z2038⟩,⟨(R u63 Z2814 63),Z6424,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3666,Z7488,(R u15 Z305 15)⟩,⟨(R u90 Z1267 90),(R (R Z4868 u72 72) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2204,(R Z5806 u102 102),Z2204,Z2204⟩,⟨Z2986,Z6618,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z529 15),Z3868,(R Z7642 u92 92),(R u15 Z529 15)⟩,⟨Z1492,(R Z5047 u112 112),Z1492,Z1492⟩,⟨Z2381,Z6086,Z2381,Z2381⟩,⟨(R u63 Z3128 63),Z6916,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z714,(R (R Z4264 u22 22) u86 86),Z7832,Z714⟩,⟨(R u36 (R u34 Z1821 34) 36),(R (R Z5344 u22 22) u86 86),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R u49 Z2598 49),Z6230,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3254 127),Z7081,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z88,Z3538,Z7246,Z88⟩,⟨(R u84 Z1000 84),Z4708,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R Z5618 u102 102),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨Z2866,(R Z6478 u92 92),Z2866,Z2866⟩⟩,⟨⟨(R Z376 u4 4),Z3722,(R Z7515 u88 88),(R Z376 u4 4)⟩,⟨(R (R u90 Z1335 90) u92 92),(R (R Z4900 u72 72) u112 112),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),(R Z5843 u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u90 Z3006 90),Z6643,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4000 u72 72),(R Z7675 u92 92),(R (R Z591 u4 4) u44 44)⟩,⟨Z1536,(R (R Z5085 u22 22) u86 86),Z1536,Z1536⟩,⟨(R Z2475 u44 44),Z6118,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3189,(R Z6971 u92 92),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4294 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1920 u102 102),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u36 Z2661 36),Z6283,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨(R u63 Z3271 63),(R Z7109 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z194,Z3579,Z7288,Z194⟩,⟨Z1129,(R Z4756 u72 72),Z1129,Z1129⟩,⟨Z2122,(R Z5689 u112 112),Z2122,Z2122⟩,⟨Z2897,Z6519,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z452 65),Z3767,(R Z7548 u88 88),(R u65 Z452 65)⟩,⟨Z1382,(R (R Z4946 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2338,(R Z5907 u92 92),Z2338,Z2338⟩,⟨(R u127 Z3049 127),Z6691,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4064,Z7715,(R u79 Z656 79)⟩,⟨Z1617,(R Z5158 u102 102),Z1617,Z1617⟩,⟨(R u113 Z2529 113),Z6154,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3214,Z7007,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z753 79),Z4364,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u34 Z1941 34),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u49 Z2718 49),Z6338,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3324,Z7138,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7172,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4522,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2024,(R (R Z5415 u22 22) u86 86),Z2024,Z2024⟩,⟨(R Z2778 u22 22),(R Z6387 u88 88),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z265,Z3637,(R Z7427 u92 92),Z265⟩,⟨Z1202,(R Z4827 u72 72),Z1202,Z1202⟩,⟨(R u108 Z2165 108),(R Z5790 u102 102),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2947 113),Z6594,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3845,Z7615,(R u90 Z499 90)⟩,⟨Z1465,(R Z5022 u102 102),Z1465,Z1465⟩,⟨Z2360,(R Z6055 u92 92),Z2360,Z2360⟩,⟨Z3099,Z6894,Z3099,Z3099⟩⟩,⟨⟨Z702,Z4169,Z7805,Z702⟩,⟨(R u36 Z1773 36),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2550 49),Z6206,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3238 63),Z7047,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R Z7227 u92 92),(R u1 Z40 1)⟩,⟨Z934,Z4644,Z934,Z934⟩,⟨(R u36 Z2042 36),Z5587,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z2834 127),Z6438,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3684,(R Z7500 u88 88),(R u15 Z317 15)⟩,⟨Z1280,(R (R (R Z4872 u72 72) u102 102) u112 112),Z1280,Z1280⟩,⟨(R u108 Z2218 108),(R Z5810 u102 102),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2990 u26 26),Z6623,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z544 79),Z3878,(R Z7656 u92 92),(R u79 Z544 79)⟩,⟨Z1497,(R Z5053 u112 112),Z1497,Z1497⟩,⟨(R (R Z2396 u102 102) u112 112),Z6092,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3152 127),Z6944,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z718,(R (R Z4270 u22 22) u86 86),Z7852,Z718⟩,⟨Z1873,(R (R (R Z5348 u22 22) u86 86) u112 112),Z1873,Z1873⟩,⟨(R u113 Z2621 113),Z6242,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3258 127),(R Z7087 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3547,Z7263,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z4718 u112 112),Z1023,Z1023⟩,⟨Z2084,(R Z5634 u112 112),Z2084,Z2084⟩,⟨Z2874,(R Z6484 u92 92),Z2874,Z2874⟩⟩,⟨⟨Z406,Z3742,(R Z7520 u88 88),Z406⟩,⟨(R u90 Z1339 90),(R Z4912 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z5857 u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u90 Z3010 90),Z6651,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4020 u72 72),(R Z7683 u92 92),(R u108 Z604 108)⟩,⟨(R u90 Z1545 90),Z5115,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2479 u44 44),Z6134,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3197,(R Z6976 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4301 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1927,(R (R Z5368 u22 22) u86 86),Z1927,Z1927⟩,⟨(R u84 Z2680 84),Z6291,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨(R u127 Z3291 127),(R Z7114 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3586,(R Z7313 u88 88),(R u1 Z206 1)⟩,⟨Z1150,(R (R (R Z4784 u22 22) u72 72) u86 86),Z1150,Z1150⟩,⟨Z2131,(R Z5718 u102 102),Z2131,Z2131⟩,⟨(R Z2907 u88 88),Z6530,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z470,Z3774,(R Z7553 u88 88),Z470⟩,⟨(R Z1390 u92 92),(R (R Z4950 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2343,Z5943,Z2343,Z2343⟩,⟨(R u127 Z3057 127),Z6698,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4080,Z7727,(R u79 Z660 79)⟩,⟨Z1630,(R Z5162 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2533 113),Z6160,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3218,Z7014,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z759 15),(R Z4436 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,(R (R Z5394 u22 22) u86 86),Z1977,Z1977⟩,⟨(R u113 Z2732 113),Z6346,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3372,Z7145,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R Z7190 u92 92),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4590 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,Z5436,Z2029,Z2029⟩,⟨(R Z2800 u102 102),(R Z6398 u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z273 u22 22),Z3644,Z7459,(R Z273 u22 22)⟩,⟨Z1248,(R Z4836 u72 72),Z1248,Z1248⟩,⟨Z2172,(R Z5796 u102 102),Z2172,Z2172⟩,⟨(R u113 Z2956 113),Z6599,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3854,Z7631,(R u90 Z504 90)⟩,⟨Z1473,(R Z5028 u102 102),Z1473,Z1473⟩,⟨Z2364,Z6067,Z2364,Z2364⟩,⟨(R u108 Z3109 108),(R Z6903 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z706,Z4180,Z7816,Z706⟩,⟨Z1809,(R (R Z5322 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u113 Z2571 113),Z6211,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3244 63),Z7052,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3500,(R Z7234 u92 92),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z941 u20 20),Z4664,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2046,Z5596,Z2046,Z2046⟩,⟨(R u127 Z2846 127),Z6446,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3701,(R (R Z7505 u88 88) u92 92),(R u79 Z343 79)⟩,⟨(R u90 Z1321 90),(R Z4877 u72 72),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2225 108),(R Z5816 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u90 Z2995 90),Z6630,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z555 79),Z3882,(R Z7663 u92 92),(R u79 Z555 79)⟩,⟨Z1504,(R (R Z5076 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2401,Z6098,Z2401,Z2401⟩,⟨(R u127 Z3163 127),(R Z6951 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z722,(R (R (R Z4280 u22 22) u86 86) u102 102),Z722,Z722⟩,⟨(R Z1894 u33 33),(R (R Z5352 u22 22) u86 86),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u113 Z2632 113),Z6262,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3263 127),(R Z7092 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,Z7270,(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),Z4732,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2107 u33 33),(R Z5643 u112 112),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2882,Z6498,Z2882,Z2882⟩⟩,⟨⟨(R u1 Z426 1),Z3758,(R Z7535 u88 88),(R u1 Z426 1)⟩,⟨Z1345,Z4920,Z1345,Z1345⟩,⟨Z2313,(R Z5864 u112 112),Z2313,Z2313⟩,⟨(R u63 Z3019 63),Z6662,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4038 u72 72),Z7697,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5123 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),Z6139,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3201,(R Z6981 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4306 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u34 Z1931 34),(R (R Z5372 u22 22) u86 86),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u84 Z2688 84),Z6306,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨(R u127 Z3297 127),Z7119,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3595,(R Z7336 u92 92),(R u65 Z226 65)⟩,⟨Z1167,(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),Z1167,Z1167⟩,⟨Z2136,(R Z5724 u102 102),Z2136,Z2136⟩,⟨(R Z2911 u88 88),Z6574,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z482 u26 26),Z3813,(R Z7562 u88 88),(R Z482 u26 26)⟩,⟨Z1401,Z4963,Z1401,Z1401⟩,⟨Z2348,Z6031,Z2348,Z2348⟩,⟨Z3068,Z6704,Z3068,Z3068⟩⟩,⟨⟨Z677,Z4112,Z7732,Z677⟩,⟨(R Z1655 u92 92),Z5173,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2537 113),Z6166,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3222,Z7019,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z763 15),(R Z4454 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1990,(R (R (R Z5399 u22 22) u86 86) u112 112),Z1990,Z1990⟩,⟨(R u113 Z2743 113),(R Z6358 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3380,Z7151,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R Z7207 u88 88),(R u65 Z27 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4608 u102 102) u112 112),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2034,Z5461,Z2034,Z2034⟩,⟨(R (R Z2804 u86 86) u102 102),Z6414,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3654,Z7471,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R Z1260 u26 26),(R Z4852 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2181,(R Z5800 u102 102),Z2181,Z2181⟩,⟨Z2966,Z6604,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z517 15),Z3861,(R Z7636 u92 92),(R u15 Z517 15)⟩,⟨Z1481,(R Z5038 u112 112),Z1481,Z1481⟩,⟨Z2368,Z6075,Z2368,Z2368⟩,⟨Z3124,Z6910,Z3124,Z3124⟩⟩,⟨⟨Z710,(R (R Z4254 u22 22) u86 86),Z7827,Z710⟩,⟨(R Z1814 u100 100),(R (R Z5326 u22 22) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2593 u98 98),Z6224,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u127 Z3250 127),Z7067,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3521,Z7239,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u84 Z951 84),(R Z4694 u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2050,(R Z5604 u112 112),Z2050,Z2050⟩,⟨(R u127 Z2852 127),(R Z6462 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z356,Z3716,(R (R Z7510 u88 88) u92 92),Z356⟩,⟨(R u90 Z1331 90),(R (R Z4890 u72 72) u112 112),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u108 Z2271 108),(R Z5828 u112 112),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3002,Z6639,Z3002,Z3002⟩⟩,⟨⟨Z568,(R Z3976 u72 72),(R Z7670 u92 92),Z568⟩,⟨(R u90 Z1527 90),(R (R Z5081 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6106,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3175,(R Z6957 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4286 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1912,(R (R (R Z5359 u22 22) u86 86) u112 112),Z1912,Z1912⟩,⟨(R u113 Z2636 113),Z6270,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3267 63),Z7101,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3561,Z7276,(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),(R Z4740 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2112,Z5658,Z2112,Z2112⟩,⟨Z2886,Z6507,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z446 65),Z3762,(R Z7543 u88 88),(R u65 Z446 65)⟩,⟨Z1363,(R (R Z4941 u22 22) u86 86),Z1363,Z1363⟩,⟨Z2327,Z5883,Z2327,Z2327⟩,⟨(R u63 Z3031 63),Z6668,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4052,Z7708,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5141,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6144,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3210,Z6989,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z749 79),Z4320,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u34 Z1935 34),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨(R u49 Z2705 49),Z6323,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3318,Z7124,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3614,Z7381,(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z4794 u22 22) u72 72) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u34 Z2144 34),Z5737,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u49 Z2921 49),Z6579,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z486,Z3826,(R Z7576 u92 92),Z486⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4987 u112 112),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2352,Z6039,Z2352,Z2352⟩,⟨Z3084,Z6709,Z3084,Z3084⟩⟩,⟨⟨Z689,(R (R Z4128 u22 22) u86 86),Z7780,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5178,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6178 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3226,Z7031,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z767 15),Z4484,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2006,(R (R (R Z5404 u22 22) u86 86) u112 112),Z2006,Z2006⟩,⟨Z2753,(R Z6370 u88 88),Z2753,Z2753⟩,⟨Z3399,Z7157,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3418,Z7169,(R u1 Z9 1)⟩,⟨(R (R Z810 u72 72) u112 112),Z4504,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨Z2016,(R (R (R Z5412 u22 22) u86 86) u112 112),Z2016,Z2016⟩,⟨(R Z2775 u22 22),(R Z6378 u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z249,Z3620,(R Z7404 u88 88),Z249⟩,⟨Z1190,(R Z4800 u72 72),Z1190,Z1190⟩,⟨Z2155,(R Z5749 u112 112),Z2155,Z2155⟩,⟨(R u113 Z2940 113),Z6590,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z496,Z3832,Z7609,Z496⟩,⟨Z1454,Z5007,Z1454,Z1454⟩,⟨Z2357,Z6050,Z2357,Z2357⟩,⟨(R Z3095 u44 44),(R Z6889 u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z695,(R Z4156 u102 102),Z7800,Z695⟩,⟨(R u36 Z1770 36),(R (R Z5314 u22 22) u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6198,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u63 Z3234 63),(R Z7041 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R Z7213 u88 88),(R u65 Z32 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4634 u112 112),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z2039,(R Z5478 u102 102),Z2039,Z2039⟩,⟨(R u63 Z2815 63),Z6426,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3670,(R Z7490 u88 88),(R u15 Z308 15)⟩,⟨(R u90 Z1268 90),(R (R Z4869 u72 72) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2212 u44 44),(R (R Z5807 u102 102) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2987 u26 26),Z6619,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),Z3873,(R Z7652 u92 92),(R u15 Z531 15)⟩,⟨Z1494,Z5049,Z1494,Z1494⟩,⟨Z2384,Z6087,Z2384,Z2384⟩,⟨(R u63 Z3136 63),Z6925,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z715,(R (R Z4266 u22 22) u86 86),Z7839,Z715⟩,⟨(R u36 (R u34 Z1830 34) 36),(R (R Z5345 u22 22) u86 86),(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R u49 Z2606 49),Z6231,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3255 127),(R (R Z7083 u88 88) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,Z7247,(R u1 Z100 1)⟩,⟨(R u84 (R u68 Z1006 68) 84),(R Z4710 u112 112),(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R Z5621 u102 102) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨Z2870,(R Z6479 u92 92),Z2870,Z2870⟩⟩,⟨⟨Z377,Z3724,(R Z7516 u88 88),Z377⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z4905 u22 22) u86 86),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z5847 u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u90 Z3007 90),Z6644,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4014 u72 72) u102 102),(R Z7676 u92 92),(R u68 Z593 68)⟩,⟨(R u90 Z1538 90),(R (R Z5086 u22 22) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2476 u44 44),(R Z6122 u92 92),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3194,(R Z6973 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4296 u22 22) u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1922 u102 102),(R (R Z5365 u22 22) u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u36 Z2664 36),Z6286,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨(R u63 Z3272 63),(R Z7110 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3581,Z7290,(R u1 Z199 1)⟩,⟨Z1130,(R Z4757 u72 72),Z1130,Z1130⟩,⟨Z2125,(R Z5694 u112 112),Z2125,Z2125⟩,⟨Z2899,Z6522,Z2899,Z2899⟩⟩,⟨⟨Z455,Z3769,(R Z7549 u88 88),Z455⟩,⟨Z1383,(R (R Z4947 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2339,Z5911,Z2339,Z2339⟩,⟨(R u127 Z3050 127),Z6692,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4070,Z7719,(R u79 Z657 79)⟩,⟨Z1623,(R Z5159 u102 102),Z1623,Z1623⟩,⟨(R u113 Z2530 113),Z6155,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3215,Z7009,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z754 79),Z4368,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u34 Z1942 34),(R (R Z5390 u22 22) u86 86),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u49 Z2719 49),Z6339,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3325,Z7141,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R Z7176 u92 92),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4530,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2025,(R (R Z5416 u22 22) u86 86),Z2025,Z2025⟩,⟨(R Z2779 u22 22),(R Z6390 u88 88),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z270 u22 22),Z3639,Z7435,(R Z270 u22 22)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z4831 u72 72),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u108 Z2166 108),(R Z5791 u102 102),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u113 Z2952 113),Z6595,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3847,Z7617,(R u90 Z501 90)⟩,⟨Z1469,(R Z5024 u102 102),Z1469,Z1469⟩,⟨Z2361,Z6058,Z2361,Z2361⟩,⟨(R u108 Z3100 108),Z6895,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z703,Z4172,Z7812,Z703⟩,⟨(R u36 Z1774 36),(R (R Z5319 u22 22) u86 86),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6207,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u63 Z3239 63),Z7049,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R Z7229 u92 92),(R u1 Z41 1)⟩,⟨Z935,Z4648,Z935,Z935⟩,⟨(R u36 Z2043 36),(R Z5589 u102 102),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z2837 127),Z6439,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3686,(R (R Z7501 u88 88) u92 92),(R u15 Z320 15)⟩,⟨Z1287,(R (R Z4873 u72 72) u102 102),Z1287,Z1287⟩,⟨(R u108 Z2219 108),(R (R Z5811 u102 102) u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2991 u26 26),Z6624,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z545 79),Z3879,(R Z7657 u92 92),(R u79 Z545 79)⟩,⟨Z1499,Z5056,Z1499,Z1499⟩,⟨(R Z2397 u112 112),Z6094,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3153 127),(R (R Z6947 u88 88) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z719,(R (R Z4272 u22 22) u86 86),Z719,Z719⟩,⟨Z1879,(R (R Z5349 u22 22) u86 86),Z1879,Z1879⟩,⟨(R u113 Z2622 113),(R Z6246 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3259 127),(R Z7088 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3550,Z7265,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1037,(R Z4720 u112 112),Z1037,Z1037⟩,⟨Z2096,Z5636,Z2096,Z2096⟩,⟨Z2875,(R Z6486 u92 92),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z411 1),Z3745,(R Z7521 u88 88),(R u1 Z411 1)⟩,⟨(R (R u90 Z1340 90) u92 92),Z4916,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z5858 u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u90 Z3011 90),Z6652,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),(R Z4028 u72 72),(R Z7684 u92 92),(R u108 (R u68 Z606 68) 108)⟩,⟨(R Z1550 u86 86),Z5116,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2509 49),Z6135,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3198,(R Z6978 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4302 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1928,(R (R (R Z5369 u22 22) u86 86) u112 112),Z1928,Z1928⟩,⟨(R u84 Z2682 84),(R Z6294 u88 88),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨(R u127 Z3292 127),(R Z7115 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3587,(R Z7314 u88 88),(R u1 Z213 1)⟩,⟨Z1153,(R (R (R Z4786 u22 22) u72 72) u86 86),Z1153,Z1153⟩,⟨Z2133,(R Z5720 u102 102),Z2133,Z2133⟩,⟨(R Z2908 u88 88),Z6570,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z472,Z3794,(R Z7555 u88 88),Z472⟩,⟨(R Z1392 u92 92),(R (R Z4951 u22 22) u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2344,Z5947,Z2344,Z2344⟩,⟨(R u127 Z3061 127),Z6699,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z669,(R Z4086 u102 102),Z7728,Z669⟩,⟨Z1631,(R Z5163 u102 102),Z1631,Z1631⟩,⟨(R u113 Z2534 113),Z6162,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3219,Z7015,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z760 15),Z4440,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1978,(R (R Z5395 u22 22) u86 86),Z1978,Z1978⟩,⟨(R u113 Z2733 113),Z6347,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3375,Z7148,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,Z7200,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4592 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2030,Z5440,Z2030,Z2030⟩,⟨(R Z2801 u86 86),(R Z6399 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3649,Z7461,(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1256 u26 26),(R Z4838 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2174 108),(R Z5797 u102 102),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2958 113),Z6600,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z507,Z3858,Z7632,Z507⟩,⟨Z1478,Z5029,Z1478,Z1478⟩,⟨Z2365,Z6070,Z2365,Z2365⟩,⟨(R u108 Z3111 108),(R Z6905 u92 92),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z707,Z4184,Z7817,Z707⟩,⟨Z1810,(R (R (R Z5323 u22 22) u86 86) u112 112),Z1810,Z1810⟩,⟨(R u113 Z2572 113),Z6218,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3247 63),(R Z7054 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3505,(R Z7235 u92 92),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u84 Z948 84),Z4684,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z2047 36),Z5597,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2847 127),(R Z6450 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3703,(R (R Z7506 u88 88) u92 92),(R u79 Z344 79)⟩,⟨(R u90 Z1322 90),(R (R Z4879 u72 72) u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2229,Z5817,Z2229,Z2229⟩,⟨Z2997,Z6631,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z556 79),Z3885,(R Z7665 u92 92),(R u79 Z556 79)⟩,⟨Z1510,(R (R Z5077 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6099,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3164 127),(R Z6952 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z723,(R (R Z4282 u22 22) u86 86),Z723,Z723⟩,⟨(R Z1896 u33 33),(R (R (R Z5354 u22 22) u86 86) u102 102),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u113 Z2633 113),Z6266,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3264,(R Z7093 u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,Z7271,(R u65 Z127 65)⟩,⟨Z1063,(R Z4733 u72 72),Z1063,Z1063⟩,⟨(R Z2108 u33 33),(R Z5648 u112 112),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2883,Z6500,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z437 65),Z3759,(R Z7536 u88 88),(R u65 Z437 65)⟩,⟨Z1349,(R (R Z4937 u22 22) u86 86),Z1349,Z1349⟩,⟨Z2318,(R Z5865 u112 112),Z2318,Z2318⟩,⟨(R u63 Z3023 63),Z6663,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4040 u72 72),Z7698,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5125,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z6140,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3203,Z6984,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4308 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1932,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1932,Z1932⟩,⟨(R u84 Z2691 84),Z6314,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨(R u127 Z3299 127),Z7120,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3596,Z7370,(R u65 Z227 65)⟩,⟨Z1168,(R (R (R Z4791 u22 22) u72 72) u86 86),Z1168,Z1168⟩,⟨(R u34 Z2141 34),(R Z5734 u112 112),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2912,Z6575,Z2912,Z2912⟩⟩,⟨⟨(R Z483 u26 26),Z3816,(R Z7563 u88 88),(R Z483 u26 26)⟩,⟨Z1404,(R Z4982 u102 102),Z1404,Z1404⟩,⟨Z2349,Z6034,Z2349,Z2349⟩,⟨Z3071,Z6706,Z3071,Z3071⟩⟩,⟨⟨Z683,Z4116,Z7769,Z683⟩,⟨(R Z1656 u88 88),(R Z5174 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2538 113),Z6167,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3223,Z7020,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z764 15),Z4460,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2001,(R (R Z5400 u22 22) u86 86),Z2001,Z2001⟩,⟨(R u113 Z2744 113),(R Z6359 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3394,Z7154,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R Z7208 u88 88),(R u65 Z28 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4610 u102 102),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u36 Z2035 36),Z5462,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6416,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3656,Z7472,(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1262 90),(R (R Z4855 u72 72) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2187 u98 98),(R Z5801 u102 102),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2976,Z6607,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z518 15),Z3863,(R Z7637 u92 92),(R u15 Z518 15)⟩,⟨Z1482,Z5040,Z1482,Z1482⟩,⟨Z2369,Z6076,Z2369,Z2369⟩,⟨(R u63 Z3125 63),Z6911,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z711,(R (R Z4256 u22 22) u86 86),Z7828,Z711⟩,⟨(R Z1815 u100 100),(R (R Z5340 u22 22) u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2594,Z6225,Z2594,Z2594⟩,⟨(R u127 Z3251 127),(R Z7068 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,Z7241,(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R Z4696 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z5605,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨Z2855,(R Z6466 u92 92),Z2855,Z2855⟩⟩,⟨⟨Z367,Z3718,(R (R Z7511 u88 88) u92 92),Z367⟩,⟨(R u90 Z1332 90),(R (R Z4894 u72 72) u112 112),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u108 Z2272 108),(R Z5834 u112 112),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3003,Z6640,Z3003,Z3003⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R (R Z3985 u22 22) u72 72) u86 86),(R Z7671 u92 92),(R (R Z587 u4 4) u44 44)⟩,⟨Z1530,(R (R Z5082 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6110,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,(R Z6958 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4288 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1913,(R (R Z5360 u22 22) u86 86),Z1913,Z1913⟩,⟨Z2645,Z6278,Z2645,Z2645⟩,⟨(R u63 Z3268 63),Z7103,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3572,Z7277,(R u84 (R u68 Z175 68) 84)⟩,⟨(R Z1072 u86 86),(R (R Z4747 u72 72) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2115,(R Z5659 u112 112),Z2115,Z2115⟩,⟨Z2888,Z6510,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z447 65),Z3763,(R Z7544 u88 88),(R u65 Z447 65)⟩,⟨Z1364,(R (R (R Z4943 u22 22) u86 86) u102 102),Z1364,Z1364⟩,⟨Z2328,Z5891,Z2328,Z2328⟩,⟨(R u63 Z3036 63),Z6670,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4057 u22 22) u86 86),Z7709,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5144 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6146,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3211,Z6990,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z750 79),Z4324,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u34 Z1936 34),(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u49 Z2706 49),Z6324,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3319,Z7125,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3615,Z7387,(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),(R (R (R (R Z4795 u22 22) u72 72) u86 86) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u34 Z2145 34),(R Z5739 u112 112),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u49 Z2926 49),Z6580,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3828,(R Z7577 u92 92),(R u90 Z488 90)⟩,⟨(R (R Z1418 u20 20) u26 26),Z4990,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2353,Z6042,Z2353,Z2353⟩,⟨Z3086,Z6710,Z3086,Z3086⟩⟩,⟨⟨Z690,Z4132,Z7781,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5179 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6179 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3227,Z7032,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z768 15),Z4492,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2007,(R (R Z5405 u22 22) u86 86),Z2007,Z2007⟩,⟨Z2755,(R Z6371 u88 88),Z2755,Z2755⟩,⟨Z3412,Z7159,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39268 ok39268)
