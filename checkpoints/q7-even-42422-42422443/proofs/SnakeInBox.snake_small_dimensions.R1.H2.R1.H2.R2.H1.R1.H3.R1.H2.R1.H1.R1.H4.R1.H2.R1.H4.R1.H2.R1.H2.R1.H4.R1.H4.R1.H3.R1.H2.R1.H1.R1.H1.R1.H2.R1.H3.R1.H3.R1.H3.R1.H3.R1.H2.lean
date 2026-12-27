import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s10183 : Store4 := (node (node (node (node (node (lf 155655) (lf 9224371956382669815962) (lf 954863182198259764) (lf 155655)) (node (lf 1826967) (lf 16443654356) (lf 15838576648) (lf 1826967)) (node (lf 1548349) (lf 3359035) (lf 15838576708) (lf 1548349)) (node (lf 59928820162629) (lf 5100699672) (lf 59928820162629) (lf 59928820162629))) (node (node (lf 5301985295) (lf 1827031) (lf 138546787221556) (lf 5301985295)) (node (lf 15704998059) (lf 2072701) (lf 4563861516) (lf 15704998059)) (node (lf 8389107741) (lf 3514795) (lf 111055641018424) (lf 8389107741)) (node (lf 7583965263) (lf 105560632983576) (lf 7583965263) (lf 7583965263))) (node (node (lf 31337759285257) (lf 1941613) (lf 864793391090106426) (lf 31337759285257)) (node (lf 16241868979) (lf 1056879) (lf 14764703764) (lf 16241868979)) (node (lf 11806492703664705601568) (lf 864770297587499024) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6241820741) (lf 1135026961187029016) (lf 6241820741) (lf 6241820741))) (node (node (lf 103364831715482) (lf 1657395039200723052) (lf 1135012667536048192) (lf 103364831715482)) (node (lf 35737953558581) (lf 1056833) (lf 103366038880306) (lf 35737953558581)) (node (lf 1704134) (lf 79172354015248) (lf 1704134) (lf 1704134)) (node (lf 1761367) (lf 9298023790048298139676) (lf 1761367) (lf 1761367)))) (node (node (node (lf 1188963496839159814) (lf 6241869853) (lf 954865381221548084) (lf 1188963496839159814)) (node (lf 4362346521) (lf 16577880247) (lf 11408850956) (lf 4362346521)) (node (lf 4094124085) (lf 3506497) (lf 120959835799626) (lf 4094124085)) (node (lf 59929625468997) (lf 8053489688) (lf 59929625468997) (lf 59929625468997))) (node (node (lf 1187857) (lf 942115) (lf 117655797940276) (lf 1187857)) (node (lf 7315365901) (lf 141304224719085) (lf 114354578554892) (lf 7315365901)) (node (lf 139101174472861) (lf 3482023) (lf 936859778536783940) (lf 139101174472861)) (node (lf 7583965201) (lf 116553870311448) (lf 7583965201) (lf 7583965201))) (node (node (lf 3959660571) (lf 8389501005) (lf 105561169952832) (lf 3959660571)) (node (lf 64324987412501) (lf 2105583) (lf 120952453529620) (lf 64324987412501)) (node (lf 1153027620231151776) (lf 79172890460176) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852433429) (lf 837755296490618908) (lf 7852433429) (lf 7852433429))) (node (node (lf 120958896808090) (lf 1657395039200706640) (lf 117655797940300) (lf 120958896808090)) (node (lf 66524816023607) (lf 3326217) (lf 13959299128) (lf 66524816023607)) (node (lf 15705161931) (lf 864776894657298456) (lf 15705161931) (lf 15705161931)) (node (lf 1108007568553853078) (lf 85769960947740) (lf 1108007568553853078) (lf 1108007568553853078)))) (node (node (node (lf 15944059559947) (lf 8389369885) (lf 927847081589604404) (lf 15944059559947)) (node (lf 10805813393) (lf 8389615707) (lf 557068) (lf 10805813393)) (node (lf 8389107771) (lf 3342661) (lf 129756331606096) (lf 8389107771)) (node (lf 12322920481182758551566) (lf 954863182198259736) (lf 12322920481182758551566) (lf 12322920481182758551566))) (node (node (lf 114359947894926) (lf 7852564549) (lf 138546787582004) (lf 114359947894926)) (node (lf 104465350082702) (lf 139104664527037) (lf 1062963868517138444) (lf 104465350082702)) (node (lf 532543) (lf 3424633) (lf 8707800062571324244042) (lf 532543)) (node (lf 120410953392339) (lf 8053686296) (lf 120410953392339) (lf 120410953392339))) (node (node (lf 14698127515) (lf 1957999) (lf 9298113881832055013440) (lf 14698127515)) (node (lf 64325524299797) (lf 2023663) (lf 458790) (lf 64325524299797)) (node (lf 680003) (lf 702640714760290320) (lf 680003) (lf 680003)) (node (lf 64327135043605) (lf 85769960456220) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 1319067) (lf 16443662515) (lf 138546787582064) (lf 1319067)) (node (lf 66524279119897) (lf 3326229) (lf 12617023548) (lf 66524279119897)) (node (lf 44535388921869) (lf 85769423388696) (lf 44535388921869) (lf 44535388921869)) (node (lf 991317) (lf 864786794020339758) (lf 991317) (lf 991317)))) (node (node (node (lf 5167620109) (lf 138553297944788) (lf 1135012667535654964) (lf 5167620109)) (node (lf 3959808043) (lf 16980599019) (lf 14764703756) (lf 3959808043)) (node (lf 4362575901) (lf 3391835) (lf 129757136912476) (lf 4362575901)) (node (lf 8781650092016033906830) (lf 954865381221548056) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 29139004497941) (lf 15906726059) (lf 864793388137316410) (lf 29139004497941)) (node (lf 1466419) (lf 9445872513900345000124) (lf 458772) (lf 1466419)) (node (lf 1581247) (lf 3416479) (lf 1581247) (lf 1581247)) (node (lf 5704933445) (lf 116555749425176) (lf 5704933445) (lf 5704933445))) (node (node (lf 51129237020685) (lf 16040943823) (lf 981890279399964736) (lf 51129237020685)) (node (lf 104465887019158) (lf 8658067569) (lf 103365502009386) (lf 104465887019158)) (node (lf 11953940565911115702338) (lf 79172890689552) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 134155184283858) (lf 837755300114546716) (lf 134155184283858) (lf 134155184283858))) (node (node (lf 1826977) (lf 68727597867061) (lf 163848) (lf 1826977)) (node (lf 103916399648939) (lf 3457325) (lf 134153036005436) (lf 103916399648939)) (node (lf 59929625469003) (lf 95665565057048) (lf 59929625469003) (lf 59929625469003)) (node (lf 121510733439179) (lf 7896161322331974303790) (lf 121510733439179) (lf 121510733439179))))) (node (node (node (node (lf 9518817198302440800262) (lf 1810525) (lf 100063074762804) (lf 9518817198302440800262)) (node (lf 2214830097) (lf 16913440980) (lf 16375513096) (lf 2214830097)) (node (lf 35738222026805) (lf 3350935) (lf 16375513156) (lf 35738222026805)) (node (lf 44535388872717) (lf 116553870114840) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 11745239183) (lf 1827023) (lf 113257751363636) (lf 11745239183)) (node (lf 4093992973) (lf 114852675792889672658419772) (lf 111055640920076) (lf 4093992973)) (node (lf 106115557187741) (lf 3375473) (lf 120952453627960) (lf 106115557187741)) (node (lf 5436465169) (lf 105561169854488) (lf 5436465169) (lf 5436465169))) (node (node (lf 1677893641) (lf 68727060930637) (lf 954868679756578880) (lf 1677893641)) (node (lf 31339638579221) (lf 1007727) (lf 15838576660) (lf 31339638579221)) (node (lf 11806492703664705568800) (lf 79169937670160) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6241820693) (lf 8053981208) (lf 6241820693) (lf 6241820693))) (node (node (lf 120957017759898) (lf 1657386792662171728) (lf 113257214492748) (lf 120957017759898)) (node (lf 31339772813337) (lf 17249050817) (lf 12616958008) (lf 31339772813337)) (node (lf 50033081294923) (lf 79172890886160) (lf 50033081294923) (lf 50033081294923)) (node (lf 5839151175) (lf 954848888547278876) (lf 5839151175) (lf 5839151175)))) (node (node (node (lf 145136608681990) (lf 6241820749) (lf 102262098051124) (lf 145136608681990)) (node (lf 270361) (lf 16577650871) (lf 11945787404) (lf 270361)) (node (lf 33539064504349) (lf 3522881) (lf 129755928952906) (lf 33539064504349)) (node (lf 51132458639373) (lf 138546787024920) (lf 51132458639373) (lf 51132458639373))) (node (node (lf 10035389081661512728588) (lf 1990891) (lf 119854821228596) (lf 10035389081661512728588)) (node (lf 164933992415274) (lf 141304224719069) (lf 129749620391948) (lf 164933992415274)) (node (lf 105565801365660) (lf 3506545) (lf 1062960569982206020) (lf 105565801365660)) (node (lf 14027448465) (lf 117653516156952) (lf 14027448465) (lf 14027448465))) (node (node (lf 6107144219) (lf 16913375466) (lf 1135012667535753280) (lf 6107144219)) (node (lf 33538930286613) (lf 2105567) (lf 115454224400404) (lf 33538930286613)) (node (lf 140750441922720) (lf 1134986279256260624) (lf 140750441922720) (lf 140750441922720)) (node (lf 64327672045637) (lf 864776894657495068) (lf 64327672045637) (lf 64327672045637))) (node (node (lf 120958896832669) (lf 16577896691) (lf 8053981260) (lf 120958896832669)) (node (lf 66524279136281) (lf 3326221) (lf 14764703800) (lf 66524279136281)) (node (lf 15705260235) (lf 85767007469592) (lf 15705260235) (lf 15705260235)) (node (lf 712789) (lf 864786790262145070) (lf 712789) (lf 712789)))) (node (node (node (lf 1946296333) (lf 139103053766869) (lf 954868679756480564) (lf 1946296333)) (node (lf 12953329821) (lf 8389615675) (lf 13288128524) (lf 12953329821)) (node (lf 4362575925) (lf 3342663) (lf 134154378182736) (lf 4362575925)) (node (lf 114912858300559) (lf 100063074762776) (lf 114912858300559) (lf 114912858300559))) (node (node (lf 13959954577) (lf 16040960235) (lf 864791191529979958) (lf 13959954577)) (node (lf 130854635823274) (lf 139104664395965) (lf 311316) (lf 130854635823274)) (node (lf 516155) (lf 3449251) (lf 516155) (lf 516155)) (node (lf 133055538430163) (lf 138546787221528) (lf 133055538430163) (lf 133055538430163))) (node (node (lf 14698373275) (lf 7584211023) (lf 963875880890449984) (lf 14698373275)) (node (lf 11363716799950966136882) (lf 2023647) (lf 13959299110) (lf 11363716799950966136882)) (node (lf 1459212463857246274) (lf 864770297587728400) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 134705007206611) (lf 1134992876326256668) (lf 134705007206611) (lf 134705007206611))) (node (node (lf 1319063) (lf 16309182643) (lf 1564728) (lf 1319063)) (node (lf 66524816023577) (lf 3391773) (lf 114361826410556) (lf 66524816023577)) (node (lf 51132458688581) (lf 85769960259608) (lf 51132458688581) (lf 51132458688581)) (node (lf 696345) (lf 9298023799943902789678) (lf 696345) (lf 696345)))) (node (node (node (lf 9887797112474236461066) (lf 121510666338460) (lf 116553870311476) (lf 9887797112474236461066)) (node (lf 12483674283) (lf 16980599003) (lf 15838576652) (lf 12483674283)) (node (lf 8389140541) (lf 3408225) (lf 134155183489116) (lf 8389140541)) (node (lf 1712209) (lf 105558217064472) (lf 1712209) (lf 1712209))) (node (node (lf 10182981046451145187346) (lf 16040943787) (lf 7600923351756606799930) (lf 10182981046451145187346)) (node (lf 32439284441139) (lf 9445872513899808129212) (lf 12616957972) (lf 32439284441139)) (node (lf 1564859) (lf 3473789) (lf 1564859) (lf 1564859)) (node (lf 7852433491) (lf 116556286296088) (lf 7852433491) (lf 7852433491))) (node (node (lf 51131384569877) (lf 16040943791) (lf 981890279936835648) (lf 51131384569877)) (node (lf 135252682399922) (lf 1056893) (lf 129753781469226) (lf 135252682399922)) (node (lf 12027736550504384708614) (lf 864770301345923088) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16376307922) (lf 7600923335263932383260) (lf 16376307922) (lf 16376307922))) (node (node (lf 1269911) (lf 66528305913909) (lf 458760) (lf 1269911)) (node (lf 103916399583387) (lf 3359023) (lf 13556596804) (lf 103916399583387)) (node (lf 51132458688525) (lf 1135002771930857496) (lf 51132458688525) (lf 51132458688525)) (node (lf 121510733439131) (lf 954858786031042606) (lf 121510733439131) (lf 121510733439131))))) (node (node (node (node (lf 2617319431) (lf 6241869901) (lf 100063611633716) (lf 2617319431)) (node (lf 4362346525) (lf 8121147447) (lf 163852) (lf 4362346525)) (node (lf 4362575931) (lf 3440961) (lf 129755660517446) (lf 4362575931)) (node (lf 51132727140365) (lf 117653515960344) (lf 51132727140365) (lf 51132727140365))) (node (node (lf 13892722831) (lf 1585337443753263136) (lf 116555749425204) (lf 13892722831)) (node (lf 7315365931) (lf 114852675792889672121417788) (lf 120952453529612) (lf 7315365931)) (node (lf 139101174472891) (lf 3408241) (lf 990902974870536248) (lf 139101174472891)) (node (lf 7583965261) (lf 1135012667535654936) (lf 7583965261) (lf 7583965261))) (node (node (lf 3825410069) (lf 8389533805) (lf 981890277923455040) (lf 3825410069)) (node (lf 64325255864371) (lf 2105595) (lf 16375513108) (lf 64325255864371)) (node (lf 106115624304800) (lf 954842291477086224) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852433477) (lf 138546787516440) (lf 7852433477) (lf 7852433477))) (node (node (lf 990895282853224602) (lf 13577380161132323242064) (lf 113257751363660) (lf 990895282853224602)) (node (lf 66524279136309) (lf 3326211) (lf 557112) (lf 66524279136309)) (node (lf 128657491869899) (lf 927820695592353808) (lf 128657491869899) (lf 128657491869899)) (node (lf 1108007568553951430) (lf 85769960652828) (lf 1108007568553951430) (lf 1108007568553951430)))) (node (node (node (lf 145137145552902) (lf 8389369933) (lf 102262634922036) (lf 145137145552902)) (node (lf 270353) (lf 8121131065) (lf 458764) (lf 270353)) (node (lf 68723570860085) (lf 3547567) (lf 134153975529546) (lf 68723570860085)) (node (lf 59928551661581) (lf 864791188308672536) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 10738606222) (lf 1982698) (lf 8053981236) (lf 10738606222)) (node (lf 164933992415244) (lf 141304224653533) (lf 936859778536783884) (lf 164933992415244)) (node (lf 138551351550138) (lf 3539313) (lf 1062963868517138500) (lf 138551351550138)) (node (lf 14027440272) (lf 119852807847960) (lf 14027440272) (lf 14027440272))) (node (node (lf 6107389979) (lf 1941738) (lf 927847084408291392) (lf 6107389979)) (node (lf 64325524332597) (lf 2056439) (lf 120952453627924) (lf 64325524332597)) (node (lf 565315) (lf 702640710196887568) (lf 565315) (lf 565315)) (node (lf 51132995510293) (lf 954848888547082268) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 221207) (lf 16846332147) (lf 963886876543598676) (lf 221207)) (node (lf 35737953542169) (lf 3457297) (lf 15838576696) (lf 35737953542169)) (node (lf 44535388921925) (lf 927827290380009496) (lf 44535388921925) (lf 44535388921925)) (node (lf 991319) (lf 954858784151732270) (lf 991319) (lf 991319)))) (node (node (node (lf 42333143965709) (lf 139103053766813) (lf 105560632983604) (lf 42333143965709)) (node (lf 12953329809) (lf 8255135803) (lf 13556596748) (lf 12953329809)) (node (lf 35738221977629) (lf 3408207) (lf 129756465823826) (lf 35738221977629)) (node (lf 8781650092566125297806) (lf 100063611633688) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 3422724115) (lf 16846266603) (lf 864791192066850870) (lf 3422724115)) (node (lf 1071961176664260750) (lf 139104127525053) (lf 11408850964) (lf 1071961176664260750)) (node (lf 516151) (lf 3219847) (lf 516151) (lf 516151)) (node (lf 133055538446547) (lf 113257214492696) (lf 133055538446547) (lf 133055538446547))) (node (node (lf 1286173) (lf 7584210991) (lf 963875881427320896) (lf 1286173)) (node (lf 11363716799950966136852) (lf 9445859000902036996286) (lf 16375513126) (lf 11363716799950966136852)) (node (lf 1459221259950268482) (lf 79169937899536) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 134155184283858) (lf 7084387479601361141788) (lf 134155184283858) (lf 134155184283858))) (node (node (lf 1319055) (lf 2007157) (lf 1826872) (lf 1319055)) (node (lf 94905178124558541550665754) (lf 3490077) (lf 120958896275516) (lf 94905178124558541550665754)) (node (lf 59928551710789) (lf 95662612267032) (lf 59928551710789) (lf 59928551710789)) (node (lf 991257) (lf 954858784151928878) (lf 991257) (lf 991257)))) (node (node (node (lf 3154255887) (lf 138553297944732) (lf 7516815412) (lf 3154255887)) (node (lf 128655344124075) (lf 16980598971) (lf 16375513100) (lf 128655344124075)) (node (lf 4094074909) (lf 3473761) (lf 134156257230956) (lf 4094074909)) (node (lf 5436465229) (lf 927847081589604376) (lf 5436465229) (lf 5436465229))) (node (node (lf 10182981059645553156114) (lf 15772246187) (lf 7822284280641524072506) (lf 10182981059645553156114)) (node (lf 12483739827) (lf 9335178535360133824700) (lf 557076) (lf 12483739827)) (node (lf 1564855) (lf 3383707) (lf 1564855) (lf 1564855)) (node (lf 5704933397) (lf 1135023662652096536) (lf 5704933397) (lf 5704933397))) (node (node (lf 51131384569869) (lf 16040714415) (lf 9298140903429819285568) (lf 51131384569869)) (node (lf 1107989974220161174) (lf 1056881) (lf 134151828045866) (lf 1107989974220161174)) (node (lf 14430101703) (lf 927820693310636048) (lf 14430101703) (lf 14430101703)) (node (lf 134155184283858) (lf 864776897878818844) (lf 134155184283858) (lf 134155184283858))) (node (node (lf 1269903) (lf 139104664576213) (lf 12616957960) (lf 1269903)) (node (lf 9224227824150620029082) (lf 3424565) (lf 13959299140) (lf 9224227824150620029082)) (node (lf 59928551710733) (lf 100059182432280) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224371956933029675162) (lf 954858786567913518) (lf 9224371956933029675162) (lf 9224371956933029675162))))) (node (node (node (node (lf 4764803079) (lf 8389369947) (lf 864793387331960884) (lf 4764803079)) (node (lf 270365) (lf 16577880279) (lf 3758260236) (lf 270365)) (node (lf 35738222026781) (lf 3473729) (lf 114362765934666) (lf 35738222026781)) (node (lf 59928820162573) (lf 7516618776) (lf 59928820162573) (lf 59928820162573))) (node (node (lf 13892968591) (lf 942183) (lf 116556286296116) (lf 13892968591)) (node (lf 7315218445) (lf 114852675792886373586534460) (lf 111055641018380) (lf 7315218445)) (node (lf 139100906021021) (lf 3457393) (lf 9003074060844199149628) (lf 139100906021021)) (node (lf 5436448785) (lf 113254932774936) (lf 5436448785) (lf 5436448785))) (node (node (lf 3825410057) (lf 7584194637) (lf 105560633081920) (lf 3825410057)) (node (lf 33538661834773) (lf 2105591) (lf 103358120001556) (lf 33538661834773)) (node (lf 140750441922748) (lf 79172353589264) (lf 140750441922748) (lf 140750441922748)) (node (lf 5704818709) (lf 138546787581976) (lf 5704818709) (lf 5704818709))) (node (node (lf 990895282853224602) (lf 1657395039200723024) (lf 116556286296140) (lf 990895282853224602)) (node (lf 35737953558553) (lf 3211529) (lf 13556596792) (lf 35737953558553)) (node (lf 14631420107) (lf 85765396856856) (lf 14631420107) (lf 14631420107)) (node (lf 1108007568553951382) (lf 927827293198991388) (lf 1108007568553951382) (lf 1108007568553951382)))) (node (node (node (lf 5033271307) (lf 6241755165) (lf 105558217064500) (lf 5033271307)) (node (lf 532513) (lf 13872528070710259515448) (lf 12616957964) (lf 532513)) (node (lf 4094124061) (lf 3195205) (lf 120960238452816) (lf 4094124061)) (node (lf 59929625468941) (lf 100060658843672) (lf 59929625468941) (lf 59929625468941))) (node (node (lf 13959831694) (lf 7315693637) (lf 138546787516468) (lf 13959831694)) (node (lf 11142328850567594852366) (lf 139104664527069) (lf 1062960569982205964) (lf 11142328850567594852366)) (node (lf 138551351550108) (lf 3375481) (lf 990907372917112900) (lf 138551351550108)) (node (lf 102158438002440724053245970) (lf 7516815384) (lf 102158438002440724053245970) (lf 102158438002440724053245970))) (node (node (lf 12550643867) (lf 2064621) (lf 954868682172563520) (lf 12550643867)) (node (lf 64325255864341) (lf 2056431) (lf 990907372917112852) (lf 64325255864341)) (node (lf 581699) (lf 7822122127965194256400) (lf 581699) (lf 581699)) (node (lf 64327672045589) (lf 85769423585308) (lf 64327672045589) (lf 64327672045589))) (node (node (lf 221199) (lf 16443662547) (lf 116556286525524) (lf 221199)) (node (lf 66524816023605) (lf 3522833) (lf 16375513144) (lf 66524816023605)) (node (lf 59928820162635) (lf 954848888546885656) (lf 59928820162635) (lf 59928820162635)) (node (lf 712729) (lf 864786791067549742) (lf 712729) (lf 712729)))) (node (node (node (lf 5167521805) (lf 139103053717661) (lf 105561169854516) (lf 5167521805)) (node (lf 1400875) (lf 16980599027) (lf 13959299084) (lf 1400875)) (node (lf 68723839311925) (lf 3342675) (lf 134154512400466) (lf 68723839311925)) (node (lf 8781650092566125265038) (lf 102259682131992) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 5570207763) (lf 15906726091) (lf 9298023804341949300790) (lf 5570207763)) (node (lf 130854635823246) (lf 9445872513900345131228) (lf 11945787412) (lf 130854635823246)) (node (lf 516143) (lf 3391869) (lf 516143) (lf 516143)) (node (lf 6241820755) (lf 963886874261880856) (lf 6241820755) (lf 6241820755))) (node (node (lf 33537050976269) (lf 7449731119) (lf 9298122889031309770816) (lf 33537050976269)) (node (lf 93696104730989123407855638) (lf 8658067577) (lf 11408965674) (lf 93696104730989123407855638)) (node (lf 1459221260487139394) (lf 954842291477315600) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 14765695186) (lf 7600896313666168111132) (lf 14765695186) (lf 14765695186))) (node (node (lf 1564833) (lf 68727597867093) (lf 98312) (lf 1564833)) (node (lf 94905178124558541550600218) (lf 3440941) (lf 129754989428796) (lf 94905178124558541550600218)) (node (lf 42336231399437) (lf 954858784151683096) (lf 42336231399437) (lf 42336231399437)) (node (lf 12765696388745191309338) (lf 7822347324439237607470) (lf 12765696388745191309338) (lf 12765696388745191309338)))) (node (node (node (lf 5301739535) (lf 1827035) (lf 8053686324) (lf 5301739535)) (node (lf 15704899755) (lf 16846119099) (lf 103358120001548) (lf 15704899755)) (node (lf 8389107765) (lf 3490145) (lf 990895278289027128) (lf 8389107765)) (node (lf 62127843434573) (lf 954868679756480536) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 14429905047) (lf 9224444023324234301610) (lf 864793390553235514) (lf 14429905047)) (node (lf 16241836211) (lf 9445872510601273245884) (lf 13959299092) (lf 16241836211)) (node (lf 1564847) (lf 79168327057424) (lf 1564847) (lf 1564847)) (node (lf 46734814781461) (lf 117655797940248) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 85837127663781805736280076) (lf 13577380161132323242064) (lf 105561170247744) (lf 85837127663781805736280076)) (node (lf 135252682399894) (lf 8657969217) (lf 11945836594) (lf 135252682399894)) (node (lf 1712327) (lf 954842291477512208) (lf 1712327) (lf 1712327)) (node (lf 16376365269) (lf 864776898415689756) (lf 16376365269) (lf 16376365269))) (node (node (lf 1237135) (lf 16913441010) (lf 13959299080) (lf 1237135)) (node (lf 9224227824150619963546) (lf 3359031) (lf 14764703812) (lf 9224227824150619963546)) (node (lf 51132727140421) (lf 105557411659800) (lf 51132727140421) (lf 51132727140421)) (node (lf 9224371956933029609626) (lf 864791188308672564) (lf 9224371956933029609626) (lf 9224371956933029609626))))))
set_option maxRecDepth 524288 in
private def p10183 : Prog := (q (q (ReplayFast.packedGroup 6 0xa2c01f40d7850a035a170c07b00e6018a0b5c233045900ce11e821502d500ae12c822c803b00740d4802b0065017e04382e100bd04c61708130866b091416c8264866707b40fa8384865708e4050429f833a06841d7420b874e06941da41378a5200ea07fc13709620c1a029c29f00a603fa0bdc17b04150c9e0fa83a8864708f40b5432185ce0032005c15705ce002a125c24b05f708ac13f41e183c20bec1d5431b83c207d41d541e183c207b4234431580860032187c04700190c3611b824a827304f409c80e885ff09f41ff4153800a00341738152803f02340d1801e854f091415342918522098a17dc1f508d10bce179824707890bd60d881e485e7092412283ae8447049c11142ef811e0c9a07ec04f01f900ae1df802a83cf06c40f342e584ba0b9216dc017093500fe01f81e884c70b6c13142e5804e02da152c195080a04fa14cc14b058e0b240df4243848a06a416d8033052a0c74161815482b702cc05882d102b506fe05b815b80fe037a0a0c1b10a4504fe01381be80bf046402f404980920bec2164067811e0c82024c067009200ba02fc14100be0bd4184401f803e00aa033c3590092056c24b4049866604fc216841f04860f4416e824705ca04fc048832b063e089402480668487090c20b820f0531019e101820500cd090e09f82a507a20b742568431041a090c112831d06020b9613282530356108a152c2dd041e089418d831d05fe0c04024825f0862090c13282c302420a9212fc095061d095e17283148447013c244420b893212440b98494832305dc280416382c6095c0c8413f86b2097c216841f035a088c177820d0416081409f843085df091c019830d06390bb611c824c827f109c09f842a82f70bb40c5817b09f50bb627f81770a11019e177806685330464190425f883e0f441078359010610b412f841702320bca12fc25f086201240a3c2e3028d097e1078033063a0bb418d8299002a020c090825e861b0c04094429585ba0c3401941f7852a058c0fb42fb834a107a07bc21100df021c0d48013006603dc18e806f05da00aa179c1a906410b06012803084d30b6c106824904c70c34112425f8a76017a10fc05103fd04d615881de81ef021c17940af852604d412a809906460bec0fe80f7015d04a613482c104c50216042832c8093107c216810105ba069412f843100920f440948417011e0c84102820b0856109c10f813f827e06c421481ef071101260808087041e0894190831b082e0a64024425f834a0b740808243041a097c112833381160e2212fc31b063a0bfc18082a50586097a196c2df02810ca601180b4815b050405682f9060d0c9e170814085e700cc179805e86430b8429b81408093049420680190092017a18cc4ff03061262181c181092109ce181832c81ef01bc07b41bf84ba02d20ddc1bb037d099e1398266861b0a9417f831a861713b426b80a709190bbe028842a84e70bbc196415b802e107a0aac30104c9050e13980c0826b0b6409a413182620cd203bc0770a4104de0988142815f04dc057414f829e056a0a6c14d02a906be0a881ae86070c3418542ef861a0bba17ac32105e9000e181800285d70c0c17542e986060ba2180c329064d0be619482f885fb0ccc17e42ff86720cda172c339063107f619e830082670cf417f400385ca000a07ac13301e903de09980f68373071c0dc413b843e07f207ec13b01f900ce0468032872b09cc0da413f842a0e52059c13f016506661118198832f088c0cb40db827a036a06fc13d01bd07a611081e883cf08840f340d9827a036206ec13d01b9079611081e4828f04e40a3414582720512100c21f040107fe10f81fe895b024c25645238442148a292c13d0a49145e049814882af05340ab435d834a0d7227ac4c109ea015c24c41bb837607240e284ca86630ccc198429d858e0b3415b41bf8a0613140df851681fb0a7407e40ff827603fa244c13b053a03fa202c23d014102de09f80b6814b122424780a509350ffe12d822c82a705340a9437d81ca0ec2075c04308f503a61c680e901d60ffc079840481d7039c075841681d30e341c4837d01d20dfa0acc14d031601640ac80350a530c44178c30305e112c6194832704cd0c9619b8339064912b6094830f85c6052209ac255048a0992019c2dd03520892017c03300ea00ba06bc13501ad0b9e173830e86bb06a40d0835c85f70cf417d42f386360a6619c82f2852f0a6414b822c895312b429684a90a5112b6256817702ea12c2256c531031a12b20a5c139029514ee037802a895305f40ba84a8832b088c01381948a7308dc1264335811e0cd429bc22506120c7e190831e866b023c0a1406b84e602fa034c023012a00b201ec06900e201aa01ac0c903a200d401e42e7866a0b9a29ac2b5049d1496145803f01b9056611881d102b1148e145803f03cd148603a8073016e0b4406f41fd853607f221ac23d02d1065612e8194816b04fc05a42bf844609740cc42bd857a0b1415f417982f213fa058c13f01610efe18e82ed86520bb20a4c13902910e5614d805103f905060988140871b0e541df80f101ca0e321dfc395086a038c1d1439581de0384076839483d707cc0f881eb077d10f6084843c899f133c29181770a49133e0bd818b0a4111a61d881ef08d106e60dc81c1099d14ce05480a50911) (q (ReplayFast.packedGroup 6 0x128a0fdc1fb0369032625c84ef0192137a0c7c17503c1062e0c58491031e13fa0c5c2270312062c24d42278a32063424c417582ea089a166c2af049d07060e081c709810b2e158814683470d741b081a308c506a60908119083106461a181a9075d05f626784a082eb05d40c8849a82eb05d40be84908517085401e41778a0614340bb849c83cf139c246817709c9067e0cf81e6803f068400f417182260a2a0b6c16d02e2141c0bb8496830f014c1ca41838306126c18184968307060c27e818d0a21060e0c381830a010afe078844e856f03bc07683ba80db01b41d8404d81e60132153c12f09c50a8e0a58280853f09e41e5811b07a50a6e08783ca8517041408c83c88433076c10c4287864e119a141c12f09ed029624684ed0152138a01dc03b0692029213cc113023a047c1f0406d87660e5c036838e82db05c40c1816d092909de02481f5070109ae098844284cf011402384788443064c06e40bf8122018a035c06b017d07461cd819d83ea11220c9c289045904de1ae81a7033902ce19580b2810301c41534079851601e2000c22f038e010c19c813706220004040415182a209320b8c49109fa05c427d403583a200d4294833680f301e40c9414b84d601e603c822104850206174831480f311d403c808105a6037c165814b0719098e0998449073603c42074207888a081c22542618766081c1d6423d811e099211cc22b049907ae0f5837703ea0ff20f5c1f103e60de20c7c18f0a0103d6106806680f708e4163807a81af035c0f580f4813f08f404f41e784a6091c132407b8362079c109807a817f079401f8287017d041e043810684870ccc024423985360ada11ac20502a9007e16e825304ce007a119c1a5041e019a07fc08f0342094c07f4229870e09141c54137826e055a05dc0bb09e9089e24a84fb031a142a07fc2df01fd089616782b88417133c25241fd8a3202ac28441e3859a0ae20dec21703b906de0dc84cd037a14ba0ccc1b7099500960128198835f06840d741cf84aa0552006c2e7001906be1298154804f009c15f41978422021c1314193846608d416a40b587fe08b411c80b482f30aa415681de82a308cc11c8328829f053c0a880e701c610520a8c38701c20e820a7c403072603b42194097812e0e7a092c2af061902de01180b6821b021c1048224820f091c0d2820f02a900ee0808341014900de0ae81ab032d0056002830e800706f40014011864604fc0b340098326059a001c043006e054400381e3002a08a4113814f06260bc41748003007600440044015808600dc00381e3035e0c5c17882e90076005400440e5853e082a055c17502f1025e1d48097068a0ee4086836f041e01bc08e8382812f02ac04b831d01ca097c086836f0706047407283bb0506041c27c40e581560ddc04c8399077604941de828304ee0ef41dc8245049e1472055c0d507760a0c06a83bd04ee02ac1dc82450a3a137411c809e8157095c05540d585c60cf2055c09501560ef4171814a81570e441dc83bb048a04341b7812101560bdc17c82fd06760e0c09082a101ca09e406a828302c6016424e410d821a0eea0a2c11f0485043625683bd07060a0c13b811f021a0e44036839902460ee4122824f0a4d043625683bd0706047c13b82d701260514091839907720a4c12282a306760c0412b837704aa0982036c10d00d904ce099804d076104ce07780f3070102ee0e7848500b6123a036c0e501760a1414982d704f201b4197828e80db04cc0fe806c86a702540a24197804a065a196c237045900c604a803084db005c00c834c84d709b413582d484f7024415382b500c5073627e850f039a12fa10fc21f02260414204421f887a104a0e5c1cb09fe146c0e884c0839f016402e84ba83930a6c10f40fd824e03f20c0c27b08d505be25481cf0302061c0b784a6838b07240e281c70989073e0e78171030614aa0e7c4ab02da12ba0c2c185031613f20e5c1cf098a072c25e41cf839e07342814273804600b20aac2dd02a90996196827304c9072628181c909790d2626c80a709ed0d06051853309b50cfe1b281f5067d099616f8264867f07c41cf40f588da07bc1dd40d783ea07c41db406d81ae01b407a42b784260ada13dc1f5075d04560ae803e8217042c08a835b01e20d0208ac0ed01de0d22085c04906a603cc19f41038206105421f810b07b901fe047808701160da2039c07300fd041e13d82770779040e08183cf020e102a081c11502060f6213fc27104fd0ede0f683b6877f07d422f43b583ae077c137827e80630094018409d8476027209dc245048e108203dc07b02750a66119824c84af01dc14c404d81da0122010c04d04ae008213bc27704f20e0a10fc215043d0aee16782c9024e0aea0aac15504490e26122844a870b11c40fa83c481f703ec1e181f308dd0d961d181f3089d06761b2819d06c10d661d081ef08a503ee0fa81f10771028607d80a080ff01fc016433d812a052a018c1ab00610b9e173814c863b008c058415582aa0c7216cc2d9067a03bc07683c2867b0124079838685b3117c20a80f1074101c6038807d00590a9e04880608523024401641f7840e0a420b1c2d9054d02be08880ae811b071419b401d811a0072010c02102c5013602681f681ef048407b40858232021219cc1c702ad0cde1188156807f) (ReplayFast.packedGroup 6 0x7c1d883af04c60e6c13a838103da0eac08982ef060a0cc417e82df01a602e4292838f050a0a3a030c1ab02ba058200fc0d506860ec41d784ad0076004c00f848d074e0184167403d817600f401d4075875e0e9c0d0839a80d304b4000812a809b01341e380ef071501961b980ed07bd016e25f847f0086047427e805b0a26134c0a9818300ea04940b6405b89fa11fc046831105d2134c00a84e880af068c01d4053815a0a9a01fc4e300b613aa012c15f049e00fc1588025049e0a1c010803f049a08dc15881cb01aa014a01fc24d046e093c06a823905da00840328001050201cc0eb803f01b203a40be805680cb0084127824d046e03540ef81cb050e014e024817c804301a403b802100ca14d40a482ed0436014c11c80730182036407480a280ef0004127406982e2093a01bc093006d015e02b803a80c3045418d40598542093c122803b02420a0a01dc36b03ea0f9201ac335023e0c940b140338a0202ac27d402b8702091c1c340278382070c25e401186e60da407783668003004400082af056200f200ec1ef03ea1152000c01d031612b402a826309da12e4272800108f5007600e80110556085c02c401d80d200740d68027057600740088069095a062c01582ff04c60274185402b831601f425f81cd08fe13a402083a8804f004425682b305a200ec11d80a501b603a200ec01104ba00ac13880fd013a0074159803a803b0974008802b04e203f4137825905aa12b404e8199006900460138217042a080c008806900660ad411c80cd003a06cc0dd401d884a07ac20d8357002e0072019c0110066049c04d8027042e12b40e2803580920c2a019c027042e033404080330075009e01a8027095a02f40748158804f009c01ac1270079009e01384ad05c200d40de8061018208ac06f4061839601240ac40358286149406e8221051208dc01a4027802212b415e829d024e026c0134035839206d2013c1cb05c20c2c02480b501b90046008803504b60894013815b00ee028201ac027002206fc14e803503c5009e25680e9004e049c05e801102b100d609380b2804f00440348035057900460138011032a0224034807d015208e403040a989e614440548496802308540084027842e085403481ad004e057406b4089811201a417281ac81130ad40938101042a080c03484ad054a01f4008816f02ce144c25f80cf09d1020615c841a80d301a403880be80d300bc0cd84ad0406085410b829100e20204004827b056605d40e283a904ce09aa032c2ad049d013e09d841d049210ba01bc04f02460192005c069006e0224011802908f602c426882ed000a13b400584e4811309cc03b8089072203841c1409780460a42044c0ed01ce100201bc09707ea0fec0d2824700d20ddc044819f04ca0fdc0f78251006e0fe204bc06902260fb2034c06907fa07d404b406980d20cfa036c24502a900ce0c5803302e9016602c82a280bf01640a5404b8096017a02ec06d0701016609c8472807f00fc0c34021849e0abc010405780ba01642528057099102660c4817280ff0984106818480d708bc006400b845e002a012c025058a0b1c01082390a7200bc0af807300e207a40ff8136804b008409a806a8043075415a82170426080c120825f00fe0bb414c8539004a0774081847d09c6008402380e4804307740a8825f00fe090408184d909f2019c04c828d0041040e08181af02090776038848883ab057c0174149812a05220d0c253034208f2079c2b10495012616e8049056e0afa024c04901e6104a050c0a100c5056627584b9091a139426f815909dd036e06d8271045905fe105824902fd06de0168023013506a624e818d0a0505fe123846082f3022c047837e821f0bcc0db4105821e0f5c08283da821f043c08c843a82cf019c20740ad84f2059a02fc20900bd01e603c80ac80d70a5c127403f807e01aa0b8c2af0279059e0d4829e8213081c1068108827b0ad401a411d89fa071c25f40c789be138c06384b88213081c102845c81a305fc0244083886a059a02ec05900ba016c2434079823a05c408483d480b3131c28f8059093d00d61278147048200d403c80cd010501e61268237019a01e407481e704ed01e606680d1027a093c176824d04720304244817900f207ea041c1c5010502b60b8829b080d020e1e68357084a104c169808305be046405641a3802e0d3201ac0550472093c01e828b042e0ab417682230366030428b81bb043e00d20c2c205078103462928242819b034406684c5019613e2066c0cd019e12ea0bfc3cb01e60d9a068c4e309de034425c413f808611da09bc1b503a902d60a181dc804f04fc191802680fb04dc0d1407580ea0c642874075830a12440bf849680c302d403e807500c108961648224830f061c0a141e3858e078a15cc1f307010a5e14b82b885bb0eec04b80ef07050b3e167838085af12d405384848147123426b80a309c502661f780990871059e0298166826b0ad409a4287850e07cc0f883b085ab09f411642d385a6006400b834e85a70f8c009835e82e705cc28542cf86fa0e3a0c9c013091d037e0c980de836f06dc1d74227848a0f1a105c389088d06e612384ec836f09141d94199837206dc0e18198804311341f8845b004211020fdc1df03f6076a01ac4bb09e213e401a84e082fb133c105817d02e6))) (q (ReplayFast.packedGroup 5 0x6c1b48057020d003e004800f081e0024007801b0796105408382530356104200dc0010015003e00483bf001e022c004819b03ea0cfc00e81ab028211340e8845b04a6091c11a400f80120e341df80310339002e005800f0012098a007c00b0012009401484ed09ca014c117805501220534016848d0622008c05382eb09ae006c04f800f09cd002e012800b009e13b40058009006a013420c4035833600d40058049012e0162024c00902f2066c01a841507d6083412a806c806b046c07a400b804a002c01a824909d900d61c2800b006300940dc400b8336002c01a80ed0226043c1e28067047a00c402440358012066c0bf8461074a022c0718437006a07bc0aa845700ba0504084403588c2094412a80b707e5002e01a80ed023e0924004819b041a022c0f9826903ee002c161806d029e11640a08358806b00240cd805f0742015c1068035051a0e8a02fc11f033603d202ec45103e60e9202cc00902fe009409780ad09ed015e0d580568063094405b400982be06ac19e80d5058e016400481e500ba075c10c82fb02ca00c202ec33d0012016416280d5035601c4100816905f6076a004c059067a0b1c06a815f00120bd41da81f9006300940c7400981aa0ed419e82c9058a0b1c06a8353012a009410e8123036e01cc01681e9001208fc0184059867a0b1c0af80d700e607a2019c2030065015e129839c801703ec0e7800a8093066c047805700920dea01cc01f007200ea025c0c9019e031425b401181a200440788064806300c40f0816902e90126106801e804f070401384fe807f092c01ec00101e60b34165803d02d609f413782710332012406384b9007e0f3201ec24b055203cc166804b02f600f2019c1fd013200ca012c025005d015e12a8264806f015c136803680a3089c1e1404b80be0cb201bc01306a9006600b801906a1007e1d7801f076600dc02c801f07660ebc12280510096064401b805d0735012e048806f006e0e6c025805d85de0c1c1808129075d014600f8061076500de00f83b3075e01741a180f70076024c1228037072e0444149829500fe080c0288062806f007c1d983af00ba0d0c07b803b00ea080c01b4075803e0ecc1d7805d068605141c0405d803e0ecc1d78245049e0254037807500760e0408f84f702460e5c02e80af04ae0dd203ac121010e0844122806d0586065a037c19b05820392030c11f0701012e00f83b3022e0e0200fc07d075e007c1cd80610686000401d8119002601bc025820303c20a1c1d681b103b101861d8807d075e007c1cd82df000200ec08c808506120c7c0f883a903c201840728075021a090403d83ac80fb) (q (ReplayFast.packedGroup 4 0x160078245003500060028001005a00640018005090a04fc0154005800a001c000800905660ac40c58038801300640038001014a051c065802303260042003c019090a12f425c80010006063400f80f10011001600680cd0016001c00282410616033c16b400d80960012003c019000500162418503098a13bc26a8041000a001c0bb801900d6000a003c48309aa001400385390005001e2418503045e06a40064003898612042768041003e130c021800300b6004c0d2801a80070b6c26180430a02071c00e8003000e057c282400389861404118851d02be141424d818b0006074c28a4013834e016a003c007008614040e3802e801703e405e809b04ae01a2004c0090076004c0054019849e00f4127802503be00840138077003200fc0af80290922123424e849308ee08c40238007005f0c840ab4019850e14e40b6400980120062016c009006d00a600482d2804b002409e40238012042a00ec0090689006e0048346801f00241a5400b86c6002601780090302003c00581ab003e07d407f84648013002c007819b001204c400d820f07d207d41b84009801606ac0078009004a066c0988033041e006c00e8101010601e200ec08f033e0db40fa83e68017003c0058009000204cc00882d904660464008400f801e007c004800f0742) (ReplayFast.packedGroup 2 0x500021214127800308f212f40c6822f029a0c4417484b9002a12ca002c001049e002400380010009002602280ea800b000c0028017003d001e00c848d008a000c0008007093a0a340284007891a000400380c304fe122a003c0010032000c24680450451))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10183 : (runProg 5 (evenMask 217) (s10183,get4 s10183 0) p10183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  intro h22 h24 h44 h48 h76 h82 h86 h88 h90 h100 h102 h108 h112 h116 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u84 := (R (R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90) u114 114)
  have u66 := (R (R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u84 (R u82 Z1000 82) 84) 116)
  have u92 := (R u116 (R u84 (R u82 Z1011 82) 84) 116)
  have u68 := (R u116 (R u84 (R u82 Z1012 82) 84) 116)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2693 84) 100) 116)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have good : Claims4 f s10183 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2347,(R Z5514 u90 90),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R (R (R Z3015 u90 90) u114 114) u124 124),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u79 Z753 79)⟩,⟨Z1500,Z3589,(R (R (R Z7529 u24 24) u88 88) u98 98),Z1500⟩,⟨Z1936,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1936,Z1936⟩⟩,⟨⟨(R u15 Z320 15),(R u127 (R u79 Z2446 79) 127),(R (R Z5558 u90 90) u102 102),(R u15 Z320 15)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),Z3177,(R (R (R Z6972 u70 70) u92 92) u98 98),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,⟨(R u22 Z1520 22),Z3763,(R (R Z7644 u92 92) u98 98),(R u22 Z1520 22)⟩,⟨(R u48 Z2038 48),(R (R Z5009 u76 76) u120 120),(R u48 Z2038 48),(R u48 Z2038 48)⟩⟩,⟨⟨Z579,Z2753,(R Z5661 u124 124),Z579⟩,⟨(R (R (R Z1286 u73 73) u81 81) u90 90),(R u63 Z3234 63),(R (R (R Z7091 u24 24) u74 74) u88 88),(R (R (R Z1286 u73 73) u81 81) u90 90)⟩,⟨(R Z1630 u24 24),(R Z4740 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u44 Z2147 44),(R Z5050 u76 76),(R u44 Z2147 44),(R u44 Z2147 44)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R (R Z2881 u24 24) u52 52),(R Z5751 u120 120),(R (R Z718 u70 70) u74 74)⟩,⟨Z1395,(R u63 (R u48 Z3274 48) 63),(R (R Z7490 u24 24) u88 88),Z1395⟩,⟨(R (R u100 (R (R Z1866 u68 68) u98 98) 100) u108 108),(R (R Z4873 u102 102) u120 120),(R (R u100 (R (R Z1866 u68 68) u98 98) 100) u108 108),(R (R u100 (R (R Z1866 u68 68) u98 98) 100) u108 108)⟩,⟨Z2189,Z5147,Z2189,Z2189⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u36 36),(R u48 Z2352 48),(R Z5525 u90 90),(R (R Z163 u2 2) u36 36)⟩,⟨(R u15 Z764 15),(R u127 Z3057 127),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u15 Z764 15)⟩,⟨(R u22 Z1505 22),Z3618,(R (R Z7542 u24 24) u88 88),(R u22 Z1505 22)⟩,⟨Z1941,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1941,Z1941⟩⟩,⟨⟨Z353,(R u49 Z2522 49),(R (R Z5575 u90 90) u124 124),Z353⟩,⟨(R u22 Z1096 22),Z3214,(R (R Z6994 u70 70) u98 98),(R u22 Z1096 22)⟩,⟨Z1542,Z3830,(R Z7741 u98 98),Z1542⟩,⟨(R u48 Z2050 48),(R (R Z5022 u76 76) u102 102),(R u48 Z2050 48),(R u48 Z2050 48)⟩⟩,⟨⟨(R u15 Z621 15),(R u22 Z2773 22),(R (R Z5723 u102 102) u124 124),(R u15 Z621 15)⟩,⟨Z1298,(R u127 Z3250 127),(R (R Z7114 u74 74) u92 92),Z1298⟩,⟨(R Z1656 u88 88),(R (R Z4749 u76 76) u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u44 Z2152 44),(R Z5103 u90 90),(R u44 Z2152 44),(R u44 Z2152 44)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z2885 u24 24) u52 52),(R (R Z5805 u102 102) u124 124),(R (R Z722 u70 70) u74 74)⟩,⟨Z1401,Z3359,(R (R (R Z7505 u24 24) u88 88) u92 92),Z1401⟩,⟨(R (R (R Z1920 u69 69) u97 97) u102 102),(R Z4910 u76 76),(R (R (R Z1920 u69 69) u97 97) u102 102),(R (R (R Z1920 u69 69) u97 97) u102 102)⟩,⟨(R Z2240 u108 108),(R (R Z5190 u120 120) u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩⟩,⟨⟨⟨Z249,(R u48 Z2364 48),(R Z5534 u90 90),Z249⟩,⟨(R u79 Z786 79),(R u63 Z3127 63),(R (R (R (R Z6949 u24 24) u70 70) u88 88) u98 98),(R u79 Z786 79)⟩,⟨(R u22 Z1509 22),Z3641,(R (R Z7550 u24 24) u88 88),(R u22 Z1509 22)⟩,⟨(R Z2001 u47 47),(R Z4984 u76 76),(R Z2001 u47 47),(R Z2001 u47 47)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R u49 Z2549 49),(R (R Z5586 u90 90) u124 124),(R (R Z404 u68 68) u88 88)⟩,⟨(R (R Z1176 u83 83) u88 88),Z3221,(R Z7020 u70 70),(R (R Z1176 u83 83) u88 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3860,Z7801,(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2110,(R (R (R Z5027 u76 76) u102 102) u124 124),Z2110,Z2110⟩⟩,⟨⟨(R u79 Z648 79),Z2806,Z5737,(R u79 Z648 79)⟩,⟨Z1307,(R u127 Z3257 127),(R (R (R (R Z7308 u24 24) u83 83) u88 88) u92 92),Z1307⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4766 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2156,(R (R Z5113 u90 90) u124 124),Z2156,Z2156⟩⟩,⟨⟨(R u79 Z742 79),(R u113 Z2947 113),(R (R Z5872 u120 120) u124 124),(R u79 Z742 79)⟩,⟨Z1410,Z3420,(R (R (R Z7512 u24 24) u88 88) u98 98),Z1410⟩,⟨Z1928,(R (R Z4918 u76 76) u120 120),Z1928,Z1928⟩,⟨(R u48 (R u44 Z2254 44) 48),(R Z5462 u124 124),(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩⟩⟩,⟨⟨⟨(R u22 Z267 22),(R (R Z2395 u102 102) u112 112),(R Z5541 u90 90),(R u22 Z267 22)⟩,⟨(R u22 Z1025 22),(R u127 Z3152 127),(R (R (R Z6955 u24 24) u70 70) u88 88),(R u22 Z1025 22)⟩,⟨(R u22 Z1514 22),Z3735,(R (R Z7562 u24 24) u88 88),(R u22 Z1514 22)⟩,⟨Z2029,(R Z4995 u76 76),Z2029,Z2029⟩⟩,⟨⟨Z471,(R u113 Z2733 113),(R Z5654 u102 102),Z471⟩,⟨Z1235,Z3226,(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),Z1235⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3875,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u44 Z2138 44),(R (R Z5039 u76 76) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩⟩,⟨⟨Z689,(R u127 Z2846 127),(R Z5744 u120 120),Z689⟩,⟨(R (R Z1388 u83 83) u92 92),(R u63 Z3266 63),(R (R Z7400 u24 24) u88 88),(R (R Z1388 u83 83) u92 92)⟩,⟨(R Z1737 u2 2),(R (R Z4824 u90 90) u124 124),(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z5135 u120 120),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩⟩,⟨⟨(R u79 Z746 79),Z2978,(R (R (R (R Z6734 u24 24) u68 68) u74 74) u88 88),(R u79 Z746 79)⟩,⟨Z1478,Z3531,(R (R Z7521 u24 24) u88 88),Z1478⟩,⟨Z1932,(R (R Z4964 u76 76) u124 124),Z1932,Z1932⟩,⟨Z2326,Z5488,Z2326,Z2326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2348,(R (R Z5518 u90 90) u120 120),(R (R u1 Z18 1) u2 2)⟩,⟨(R u15 Z760 15),(R (R (R Z3017 u90 90) u114 114) u124 124),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u15 Z760 15)⟩,⟨Z1501,Z3613,(R (R (R Z7530 u24 24) u88 88) u98 98),Z1501⟩,⟨Z1937,(R (R Z4972 u76 76) u90 90),Z1937,Z1937⟩⟩,⟨⟨(R u79 Z334 79),(R u127 (R u79 Z2447 79) 127),(R (R Z5564 u90 90) u124 124),(R u79 Z334 79)⟩,⟨(R u22 Z1084 22),Z3199,(R (R Z6974 u70 70) u92 92),(R u22 Z1084 22)⟩,⟨Z1529,Z3826,(R (R Z7648 u92 92) u98 98),Z1529⟩,⟨(R u48 Z2039 48),(R (R Z5010 u76 76) u124 124),(R u48 Z2039 48),(R u48 Z2039 48)⟩⟩,⟨⟨(R u44 Z580 44),Z2767,(R Z5718 u102 102),(R u44 Z580 44)⟩,⟨Z1291,(R u63 Z3238 63),(R (R (R Z7093 u24 24) u74 74) u88 88),Z1291⟩,⟨(R Z1631 u24 24),(R (R Z4742 u76 76) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u44 Z2149 44),(R (R (R Z5054 u76 76) u120 120) u124 124),(R u44 Z2149 44),(R u44 Z2149 44)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z2882 u24 24) u52 52),(R (R Z5793 u102 102) u120 120),(R (R Z719 u70 70) u74 74)⟩,⟨Z1397,(R u127 Z3294 127),(R (R (R Z7501 u24 24) u88 88) u92 92),Z1397⟩,⟨Z1873,(R (R Z4874 u102 102) u124 124),Z1873,Z1873⟩,⟨(R u44 Z2191 44),(R Z5158 u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u20 20) u36 36),(R u48 Z2359 48),(R (R Z5529 u90 90) u120 120),(R (R (R Z164 u2 2) u20 20) u36 36)⟩,⟨(R u48 (R u15 Z765 15) 48),(R u127 Z3063 127),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1506,Z3619,(R (R Z7544 u24 24) u88 88),Z1506⟩,⟨Z1942,(R (R Z4978 u76 76) u90 90),Z1942,Z1942⟩⟩,⟨⟨(R Z377 u24 24),(R u113 Z2534 113),(R (R Z5579 u90 90) u124 124),(R Z377 u24 24)⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u24 24),Z3215,(R (R Z6999 u70 70) u98 98),(R (R u22 (R Z1098 u18 18) 22) u24 24)⟩,⟨(R (R Z1547 u86 86) u90 90),Z3831,(R Z7746 u98 98),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u100 Z2063 100),(R (R Z5023 u76 76) u102 102),(R u100 Z2063 100),(R u100 Z2063 100)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z2800 u102 102) u114 114) u120 120),(R Z5724 u102 102),(R u15 Z622 15)⟩,⟨Z1300,(R u127 Z3251 127),(R (R Z7131 u74 74) u98 98),Z1300⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z4750 u76 76),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2153,(R Z5104 u90 90),Z2153,Z2153⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R u113 Z2940 113),(R (R (R Z5814 u102 102) u120 120) u124 124),(R (R Z723 u70 70) u74 74)⟩,⟨Z1404,Z3380,(R (R (R Z7508 u24 24) u88 88) u92 92),Z1404⟩,⟨(R (R (R Z1922 u69 69) u97 97) u102 102),(R (R Z4912 u76 76) u102 102),(R (R (R Z1922 u69 69) u97 97) u102 102),(R (R (R Z1922 u69 69) u97 97) u102 102)⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z5420 u90 90),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩⟩⟩,⟨⟨⟨(R u22 Z261 22),Z2380,(R Z5535 u90 90),(R u22 Z261 22)⟩,⟨(R u79 Z787 79),(R u63 Z3128 63),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u79 Z787 79)⟩,⟨(R u22 Z1511 22),Z3651,(R (R Z7551 u24 24) u88 88),(R u22 Z1511 22)⟩,⟨Z2007,(R (R Z4988 u76 76) u120 120),Z2007,Z2007⟩⟩,⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),(R u113 Z2727 113),(R Z5605 u120 120),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,⟨(R (R Z1177 u83 83) u88 88),Z3222,(R (R (R (R Z7054 u24 24) u74 74) u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3861,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z5028 u76 76) u102 102),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩⟩,⟨⟨(R u79 Z660 79),(R u63 Z2814 63),(R Z5740 u120 120),(R u79 Z660 79)⟩,⟨(R Z1310 u18 18),(R u127 Z3258 127),(R (R (R Z7313 u24 24) u83 83) u88 88),(R Z1310 u18 18)⟩,⟨(R (R Z1734 u2 2) u36 36),(R Z4815 u90 90),(R (R Z1734 u2 2) u36 36),(R (R Z1734 u2 2) u36 36)⟩,⟨Z2168,(R Z5114 u90 90),Z2168,Z2168⟩⟩,⟨⟨(R u79 Z743 79),(R u113 Z2958 113),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u79 Z743 79)⟩,⟨Z1413,Z3452,(R (R Z7515 u24 24) u88 88),Z1413⟩,⟨Z1929,(R (R Z4919 u76 76) u124 124),Z1929,Z1929⟩,⟨(R u48 (R u44 Z2255 44) 48),Z5463,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z2396 u102 102) u112 112),(R (R Z5552 u90 90) u102 102),(R Z269 u2 2)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R u127 Z3153 127),(R (R (R Z6957 u24 24) u70 70) u88 88),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,⟨(R u22 Z1515 22),Z3759,(R (R Z7563 u24 24) u88 88),(R u22 Z1515 22)⟩,⟨Z2030,(R (R Z5003 u76 76) u102 102),Z2030,Z2030⟩⟩,⟨⟨(R Z481 u2 2),(R u113 Z2739 113),Z5655,(R Z481 u2 2)⟩,⟨Z1236,Z3227,(R (R (R Z7084 u24 24) u74 74) u88 88),Z1236⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3877,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u44 Z2139 44),(R (R Z5040 u76 76) u124 124),(R u44 Z2139 44),(R u44 Z2139 44)⟩⟩,⟨⟨Z690,(R u127 Z2847 127),(R Z5745 u124 124),Z690⟩,⟨(R (R Z1389 u83 83) u92 92),(R u63 (R u48 Z3267 48) 63),(R (R Z7409 u24 24) u88 88),(R (R Z1389 u83 83) u92 92)⟩,⟨(R Z1789 u36 36),(R Z4857 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2186 u74 74) u98 98) u108 108),Z5140,(R (R (R Z2186 u74 74) u98 98) u108 108),(R (R (R Z2186 u74 74) u98 98) u108 108)⟩⟩,⟨⟨(R u79 Z747 79),Z2981,(R (R (R (R Z6794 u24 24) u68 68) u88 88) u92 92),(R u79 Z747 79)⟩,⟨Z1481,Z3536,(R (R (R Z7523 u24 24) u88 88) u98 98),Z1481⟩,⟨Z1933,(R Z4965 u76 76),Z1933,Z1933⟩,⟨Z2328,(R Z5491 u120 120),Z2328,Z2328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u48 Z2350 48),(R (R Z5519 u90 90) u124 124),(R u1 Z91 1)⟩,⟨(R u15 Z761 15),(R u63 Z3025 63),(R (R (R (R Z6887 u24 24) u70 70) u74 74) u88 88),(R u15 Z761 15)⟩,⟨(R u22 Z1502 22),Z3616,(R (R Z7537 u24 24) u88 88),(R u22 Z1502 22)⟩,⟨Z1939,(R (R Z4973 u76 76) u90 90),Z1939,Z1939⟩⟩,⟨⟨(R u79 Z335 79),(R u48 (R Z2478 u47 47) 48),(R (R Z5569 u90 90) u120 120),(R u79 Z335 79)⟩,⟨(R u22 Z1085 22),Z3201,(R (R Z6978 u70 70) u92 92),(R u22 Z1085 22)⟩,⟨Z1530,Z3827,(R Z7663 u92 92),Z1530⟩,⟨(R u48 Z2044 48),(R Z5011 u76 76),(R u48 Z2044 48),(R u48 Z2044 48)⟩⟩,⟨⟨(R u44 Z581 44),(R u22 Z2768 22),(R Z5720 u102 102),(R u44 Z581 44)⟩,⟨Z1292,(R u127 Z3248 127),(R (R (R Z7094 u24 24) u74 74) u88 88),Z1292⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z4744 u76 76),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u44 Z2150 44),(R (R Z5055 u76 76) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩⟩,⟨⟨(R Z720 u74 74),(R Z2883 u24 24),(R (R Z5794 u102 102) u124 124),(R Z720 u74 74)⟩,⟨Z1398,Z3327,(R (R (R (R Z7502 u24 24) u88 88) u92 92) u98 98),Z1398⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z4880 u120 120),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R Z2236 u108 108),(R (R Z5163 u102 102) u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u20 20) u36 36),(R u48 Z2362 48),(R (R Z5530 u90 90) u124 124),(R (R (R Z165 u2 2) u20 20) u36 36)⟩,⟨(R u48 (R u15 Z767 15) 48),(R u44 Z3087 44),(R (R (R (R Z6947 u24 24) u70 70) u88 88) u92 92),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1507,Z3620,(R (R Z7545 u24 24) u88 88),Z1507⟩,⟨Z1943,(R Z4980 u76 76),Z1943,Z1943⟩⟩,⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R Z5584 u90 90) u120 120) u124 124),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),Z3217,(R Z7009 u70 70),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨(R (R Z1548 u86 86) u90 90),Z3832,(R Z7752 u98 98),(R (R Z1548 u86 86) u90 90)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R Z5024 u76 76) u102 102),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z2802 u86 86) u102 102) u114 114) u120 120),(R Z5730 u124 124),(R u15 Z634 15)⟩,⟨Z1301,(R u127 Z3253 127),(R (R Z7133 u74 74) u98 98),Z1301⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4754 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2154,(R Z5108 u90 90),Z2154,Z2154⟩⟩,⟨⟨(R u15 Z731 15),(R u113 Z2943 113),(R Z5841 u124 124),(R u15 Z731 15)⟩,⟨Z1406,Z3395,(R (R (R Z7510 u24 24) u88 88) u92 92),Z1406⟩,⟨Z1925,(R Z4913 u76 76),Z1925,Z1925⟩,⟨(R u48 (R u44 Z2248 44) 48),(R Z5424 u90 90),(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩⟩⟩,⟨⟨⟨Z262,Z2384,(R (R Z5539 u90 90) u120 120),Z262⟩,⟨(R u79 Z792 79),(R u63 Z3140 63),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u79 Z792 79)⟩,⟨Z1512,Z3682,(R (R Z7555 u24 24) u88 88),Z1512⟩,⟨Z2027,(R (R Z4989 u76 76) u124 124),Z2027,Z2027⟩⟩,⟨⟨(R u1 Z414 1),(R u113 Z2731 113),(R Z5606 u124 124),(R u1 Z414 1)⟩,⟨(R Z1179 u88 88),Z3223,(R (R (R Z7068 u24 24) u74 74) u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3868,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z5033 u76 76) u120 120),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩⟩,⟨⟨Z671,(R u63 Z2815 63),(R Z5741 u124 124),Z671⟩,⟨(R Z1314 u18 18),(R u127 Z3263 127),(R (R (R Z7319 u24 24) u83 83) u88 88),(R Z1314 u18 18)⟩,⟨(R (R Z1735 u2 2) u36 36),(R (R Z4817 u90 90) u102 102),(R (R Z1735 u2 2) u36 36),(R (R Z1735 u2 2) u36 36)⟩,⟨(R (R Z2183 u98 98) u108 108),Z5127,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩⟩,⟨⟨(R u79 Z744 79),Z2965,(R (R (R Z6356 u24 24) u88 88) u92 92),(R u79 Z744 79)⟩,⟨Z1470,Z3456,(R (R Z7518 u24 24) u88 88),Z1470⟩,⟨Z1930,(R (R Z4957 u76 76) u102 102),Z1930,Z1930⟩,⟨(R u48 (R u44 Z2261 44) 48),(R Z5474 u102 102),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z2398 u102 102) u112 112),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u15 Z308 15)⟩,⟨(R (R Z1071 u81 81) u86 86),(R u127 Z3154 127),(R (R (R Z6958 u24 24) u70 70) u88 88),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u22 Z1517 22),Z3761,(R (R Z7566 u24 24) u88 88),(R u22 Z1517 22)⟩,⟨(R u48 Z2032 48),(R Z5004 u76 76),(R u48 Z2032 48),(R u48 Z2032 48)⟩⟩,⟨⟨(R Z484 u2 2),(R u113 Z2745 113),Z5656,(R Z484 u2 2)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),Z3228,(R (R (R (R Z7085 u24 24) u74 74) u88 88) u98 98),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3881,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u44 Z2140 44),(R Z5041 u76 76),(R u44 Z2140 44),(R u44 Z2140 44)⟩⟩,⟨⟨Z691,(R u127 Z2852 127),Z5746,Z691⟩,⟨(R Z1390 u92 92),(R u63 (R u48 Z3272 48) 63),(R (R Z7410 u24 24) u88 88),(R Z1390 u92 92)⟩,⟨(R u100 Z1796 100),(R Z4868 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z5145 u120 120),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩⟩,⟨⟨(R u79 Z748 79),Z2997,(R (R (R Z6795 u24 24) u68 68) u88 88),(R u79 Z748 79)⟩,⟨Z1496,Z3566,(R (R (R Z7524 u24 24) u88 88) u98 98),Z1496⟩,⟨Z1934,(R (R Z4966 u76 76) u90 90),Z1934,Z1934⟩,⟨Z2344,(R Z5492 u124 124),Z2344,Z2344⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R u48 Z2351 48),(R Z5521 u90 90),(R u1 Z92 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R u127 Z3056 127),(R (R (R Z6889 u70 70) u74 74) u92 92),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1503,Z3617,(R (R Z7539 u24 24) u88 88),Z1503⟩,⟨Z1940,(R (R (R Z4976 u76 76) u90 90) u120 120),Z1940,Z1940⟩⟩,⟨⟨(R u79 Z346 79),(R u49 Z2515 49),(R (R Z5570 u90 90) u124 124),(R u79 Z346 79)⟩,⟨(R u22 Z1086 22),Z3203,(R (R Z6993 u70 70) u98 98),(R u22 Z1086 22)⟩,⟨Z1536,Z3829,Z7732,Z1536⟩,⟨(R u48 Z2045 48),(R (R Z5021 u76 76) u102 102),(R u48 Z2045 48),(R u48 Z2045 48)⟩⟩,⟨⟨(R u44 Z585 44),(R u22 Z2769 22),(R (R Z5722 u102 102) u120 120),(R u44 Z585 44)⟩,⟨Z1294,(R u127 Z3249 127),(R (R Z7107 u74 74) u92 92),Z1294⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z4748 u76 76) u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u44 Z2151 44),(R (R Z5056 u76 76) u124 124),(R u44 Z2151 44),(R u44 Z2151 44)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z2884 u24 24) u52 52),(R (R Z5800 u102 102) u124 124),(R Z721 u70 70)⟩,⟨Z1400,Z3352,(R (R (R Z7504 u24 24) u88 88) u92 92),Z1400⟩,⟨(R (R (R Z1919 u69 69) u97 97) u102 102),(R (R Z4907 u76 76) u90 90),(R (R (R Z1919 u69 69) u97 97) u102 102),(R (R (R Z1919 u69 69) u97 97) u102 102)⟩,⟨(R Z2238 u108 108),(R Z5170 u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R u48 Z2363 48),(R (R Z5533 u90 90) u102 102),(R u1 Z201 1)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z3093 u52 52),(R (R (R Z6948 u24 24) u70 70) u88 88),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u22 Z1508 22),Z3633,(R (R Z7548 u24 24) u88 88),(R u22 Z1508 22)⟩,⟨Z1944,(R (R Z4982 u76 76) u102 102),Z1944,Z1944⟩⟩,⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),(R u49 Z2547 49),(R (R Z5585 u90 90) u120 120),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,⟨(R Z1153 u24 24),Z3220,(R Z7014 u70 70),(R Z1153 u24 24)⟩,⟨(R (R Z1552 u86 86) u90 90),Z3858,(R Z7755 u98 98),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2107,(R (R (R Z5026 u76 76) u102 102) u120 120),Z2107,Z2107⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z2805 u86 86) u102 102) u114 114) u120 120),(R Z5736 u124 124),(R u79 Z647 79)⟩,⟨Z1304,(R u127 Z3254 127),(R Z7159 u74 74),Z1304⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4761,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2155,(R (R Z5112 u90 90) u120 120),Z2155,Z2155⟩⟩,⟨⟨(R u15 Z732 15),(R u113 Z2946 113),(R (R Z5850 u120 120) u124 124),(R u15 Z732 15)⟩,⟨Z1407,Z3399,(R (R (R Z7511 u24 24) u88 88) u92 92),Z1407⟩,⟨Z1927,(R Z4914 u76 76),Z1927,Z1927⟩,⟨(R u48 (R u44 Z2249 44) 48),(R Z5455 u102 102),(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩⟩⟩,⟨⟨⟨(R u22 Z263 22),Z2393,(R (R Z5540 u90 90) u124 124),(R u22 Z263 22)⟩,⟨Z1023,(R u127 Z3151 127),(R (R (R Z6952 u24 24) u70 70) u88 88),Z1023⟩,⟨Z1513,Z3706,(R (R Z7556 u24 24) u88 88),Z1513⟩,⟨Z2028,(R (R Z4993 u76 76) u102 102),Z2028,Z2028⟩⟩,⟨⟨(R u1 Z415 1),(R u113 Z2732 113),Z5607,(R u1 Z415 1)⟩,⟨(R (R Z1180 u83 83) u88 88),Z3224,(R (R (R Z7082 u24 24) u74 74) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3874,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u44 Z2137 44),(R Z5036 u76 76),(R u44 Z2137 44),(R u44 Z2137 44)⟩⟩,⟨⟨Z688,(R u63 Z2826 63),Z5742,Z688⟩,⟨Z1364,(R u63 Z3265 63),(R (R (R Z7399 u24 24) u88 88) u92 92),Z1364⟩,⟨(R (R Z1736 u2 2) u36 36),(R Z4819 u90 90),(R (R Z1736 u2 2) u36 36),(R (R Z1736 u2 2) u36 36)⟩,⟨(R (R (R Z2184 u74 74) u98 98) u108 108),Z5130,(R (R (R Z2184 u74 74) u98 98) u108 108),(R (R (R Z2184 u74 74) u98 98) u108 108)⟩⟩,⟨⟨(R u79 Z745 79),Z2977,(R (R (R (R Z6717 u24 24) u68 68) u70 70) u88 88),(R u79 Z745 79)⟩,⟨Z1471,Z3530,(R (R Z7520 u24 24) u88 88),Z1471⟩,⟨Z1931,(R Z4959 u76 76),Z1931,Z1931⟩,⟨(R Z2319 u47 47),Z5481,(R Z2319 u47 47),(R Z2319 u47 47)⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),(R u127 (R u79 Z2443 79) 127),(R (R (R Z5557 u90 90) u102 102) u124 124),(R u15 Z309 15)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R u127 Z3166 127),(R (R Z6971 u70 70) u92 92),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R u22 Z1518 22),Z3762,(R Z7639 u92 92),(R u22 Z1518 22)⟩,⟨Z2033,(R Z5005 u76 76),Z2033,Z2033⟩⟩,⟨⟨(R u79 Z557 79),Z2750,(R Z5660 u120 120),(R u79 Z557 79)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u90 90),Z3229,(R (R (R Z7088 u24 24) u74 74) u88 88),(R (R (R Z1285 u73 73) u81 81) u90 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z4737 u76 76) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2145,(R (R Z5045 u76 76) u124 124),Z2145,Z2145⟩⟩,⟨⟨Z695,(R Z2880 u52 52),(R (R Z5750 u120 120) u124 124),Z695⟩,⟨(R (R Z1392 u83 83) u92 92),(R u63 Z3273 63),(R (R (R Z7489 u24 24) u88 88) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z4869 u102 102),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u108 108),(R Z5146 u124 124),(R (R (R Z2188 u74 74) u98 98) u108 108),(R (R (R Z2188 u74 74) u98 98) u108 108)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z3013 u90 90) u114 114) u124 124),(R (R (R Z6799 u24 24) u68 68) u88 88),(R u79 Z751 79)⟩,⟨Z1497,Z3572,(R (R (R Z7527 u24 24) u88 88) u98 98),Z1497⟩,⟨Z1935,(R (R Z4968 u76 76) u90 90),Z1935,Z1935⟩,⟨Z2345,(R Z5510 u90 90),Z2345,Z2345⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10183 ok10183)
