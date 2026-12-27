import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s39577 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 8707755008982864412714) (lf 57349)) (node (lf 2214830097) (lf 1117024662070427760) (lf 2214830097) (lf 2214830097)) (node (lf 972888033719779464) (lf 1080973874214862906) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577880275) (lf 129755190755432) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731907719) (lf 3408255) (lf 7748524327043827548220) (lf 9731907719)) (node (lf 16040452267) (lf 864776894657298456) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610195) (lf 138551887888468) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153058410315055288) (lf 6567707499954620760076) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2214731789) (lf 927831143905607708) (lf 2214731789) (lf 2214731789)) (node (lf 135801968418983) (lf 1117024657037197336) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 846751503112175624) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 9002902897670079692812) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 105564055699520) (lf 3959660571) (lf 3959660571)) (node (lf 16980091037) (lf 7896026214343152943150) (lf 16980091037) (lf 16980091037)) (node (lf 16846266603) (lf 860285396771553322) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 9002983966861419020308) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597575) (lf 3211609) (lf 9002857882564526833714) (lf 1597575)) (node (lf 30239724199943) (lf 1116971880478343184) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058124478226456770) (lf 9298239979323086733370) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980549875) (lf 630578721601978376) (lf 16980549875) (lf 16980549875))) (node (node (lf 11476787339) (lf 878307490117713936) (lf 1098981670956892220) (lf 11476787339)) (node (lf 16174817425) (lf 109963377033240) (lf 16174817425) (lf 16174817425)) (node (lf 103367511432038939215052822) (lf 117661435084884) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250171) (lf 7748380185467472363532) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 878304193596047406) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 918836589034422300) (lf 12953526455) (lf 12953526455)) (node (lf 1925351) (lf 666609717040283660) (lf 1925351) (lf 1925351)) (node (lf 2105585) (lf 7969741118750436147220) (lf 2105585) (lf 2105585))) (node (node (lf 85835946946058649289785356) (lf 13423370324) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12953559225) (lf 927853685101936686) (lf 12953559225) (lf 12953559225)) (node (lf 139104396091627) (lf 105015709335608) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195187) (lf 8707691956389057855526) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 7748479288848530505784) (lf 4630683653)) (node (lf 1400875) (lf 9150404794865009737744) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 927847081992372288) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 8707628889501600137224) (lf 16577880279) (lf 16577880279))) (node (node (lf 112709673787525) (lf 89620666875928) (lf 9002983993249698086980) (lf 112709673787525)) (node (lf 133603213598867) (lf 981890277923356696) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106603545) (lf 981897974504915022) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980598973) (lf 6936777489418304241676) (lf 16980598973) (lf 16980598973))) (node (node (lf 10182728842672787832836) (lf 1135014320159031342) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 103916399648939) (lf 963880281889751068) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693637) (lf 972882532268441612) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 7748461254658811691028) (lf 3326221) (lf 3326221))) (node (node (lf 10805813389) (lf 119860459233370) (lf 10805813389) (lf 10805813389)) (node (lf 11953940565910645915652) (lf 8043645207327418089526) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584210991) (lf 972885278027612228) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 909818391173873702) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 909828286778523704) (lf 10134560903)) (node (lf 352269) (lf 1135017066924834832) (lf 352269) (lf 352269)) (node (lf 184725470298128) (lf 113263389507662) (lf 184725470298128) (lf 184725470298128)) (node (lf 113643749955258445950943288) (lf 7748515291257270468616) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5301985295) (lf 119859854393368) (lf 1062960569982451786) (lf 5301985295)) (node (lf 134153036513428) (lf 131955086458904) (lf 134153036513428) (lf 134153036513428)) (node (lf 14698569883) (lf 1135039055815114836) (lf 14698569883) (lf 14698569883)) (node (lf 1007735) (lf 7453331359479384997900) (lf 1007735) (lf 1007735))) (node (node (lf 963870385950048390) (lf 112163273785402) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124061) (lf 963856087936303132) (lf 4094124061) (lf 4094124061)) (node (lf 16040911015) (lf 909808494965243924) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 882786897804951572) (lf 3391773) (lf 3391773))) (node (node (lf 778263) (lf 117660831105108) (lf 778263) (lf 778263)) (node (lf 127007486189767) (lf 8043708257722201391158) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584194665) (lf 972888576562495562) (lf 7584194665) (lf 7584194665)) (node (lf 3211591) (lf 8707691958588081111082) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3293523) (lf 8707809052178392956970) (lf 155655)) (node (lf 4362346513) (lf 1135043458626453624) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 963882482926272570) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 1099008064269221996) (lf 16309182643) (lf 16309182643))) (node (node (lf 13490004101) (lf 89619861889040) (lf 7748542341442337062972) (lf 13490004101)) (node (lf 96218744414351) (lf 85767544340504) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 1080983770759037018) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615723) (lf 7305577262904345001996) (lf 8389615723) (lf 8389615723))) (node (node (lf 9731956877) (lf 963877533110681628) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 783712102706954268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17181638816) (lf 891787499385962504) (lf 17181638816) (lf 17181638816)) (node (lf 8658067569) (lf 8707809035685718540300) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 981891934036115520) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 918839888777314350) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 882810541734133802) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 6567806593440074252326) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3391835) (lf 8707755013380910923826) (lf 1335443)) (node (lf 1324114368627269638) (lf 900805697044971536) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8634058124478159274122) (lf 963880284305670208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549861) (lf 6936642379230459625480) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624500363) (lf 112163273441296) (lf 8707755023276515573828) (lf 13624500363)) (node (lf 63225878470707) (lf 963870381587218456) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415303) (lf 138552156323924) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366077) (lf 9002758782482003574796) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013723795) (lf 112161864310830) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 9297996768450533867548) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990891) (lf 860285394758287372) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 6936741465019331723284) (lf 3195139) (lf 3195139))) (node (node (lf 10478020865789331144716) (lf 131954818441328) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 565315) (lf 1117004869451841582) (lf 565315) (lf 565315)) (node (lf 132507057823949) (lf 882810542942093372) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359031) (lf 7969840207837843128358) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 9002857885863061717048) (lf 13221568645)) (node (lf 32438747488267) (lf 837748701165731856) (lf 32438747488267) (lf 32438747488267)) (node (lf 100949364644899552838074382) (lf 963875879145603136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577650871) (lf 6936804508817045258248) (lf 16577650871) (lf 16577650871))) (node (node (lf 7526974222789667537028) (lf 107214866432024) (lf 945864780378947654) (lf 7526974222789667537028)) (node (lf 16443187379) (lf 13691846680) (lf 16443187379) (lf 16443187379)) (node (lf 1549304248486510616) (lf 9150548944137946316878) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 17249050861) (lf 9002812825677532119052) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537312389) (lf 109964250497078) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393259) (lf 1135017067730141212) (lf 138001394393259) (lf 138001394393259)) (node (lf 827461) (lf 1062954524816015372) (lf 827461) (lf 827461)) (node (lf 3457297) (lf 9002839851673342902292) (lf 3457297) (lf 3457297))) (node (node (lf 12684861589) (lf 138552156643452) (lf 12684861589) (lf 12684861589)) (node (lf 125907571875973) (lf 112163609296950) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175194343) (lf 1062957271447494724) (lf 16175194343) (lf 16175194343)) (node (lf 3440961) (lf 1062940778773151782) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 8707809059874974351416) (lf 13355835527)) (node (lf 892989) (lf 981896878617214992) (lf 892989) (lf 892989)) (node (lf 50033618231379) (lf 131955087179888) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955257345633878072) (lf 9002893888271801679880) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13892722831) (lf 138551552344088) (lf 1062964968028962898) (lf 13892722831)) (node (lf 31339772796951) (lf 963883575726948376) (lf 31339772796951) (lf 31339772796951)) (node (lf 1126020317460381850) (lf 9298140915524447191126) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 974943) (lf 8707709956493916209164) (lf 974943) (lf 974943))) (node (node (lf 31337759285257) (lf 981886984287633466) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389140541) (lf 1134992876326518812) (lf 8389140541) (lf 8389140541)) (node (lf 1108016365720617126) (lf 105013293416468) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522845) (lf 8707754996888236507156) (lf 3522845) (lf 3522845))) (node (node (lf 1319063) (lf 136352529055828) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 1135007169977679926) (lf 127008023109831) (lf 127008023109831)) (node (lf 17248952557) (lf 1062960569982378058) (lf 17248952557) (lf 17248952557)) (node (lf 3342663) (lf 7453331375972059414570) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1062942977796407338) (lf 1106053)) (node (lf 12953329809) (lf 837748699420622864) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519691862294538) (lf 1135019268766662714) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528306159701) (lf 6272523563778688778248) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5033271307) (lf 734172510832263184) (lf 7969939299124273365052) (lf 5033271307)) (node (lf 1581231) (lf 819750793317302296) (lf 1581231) (lf 1581231)) (node (lf 64327135043605) (lf 1135039060915486832) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 666609717644263436) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715085) (lf 1080971123422527516) (lf 10805715085) (lf 10805715085)) (node (lf 35737953558553) (lf 900819991501651996) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 972882532000006152) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 9002983962463372509196) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627475) (lf 1116999922857476160) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 9298023799943902789678) (lf 1564855) (lf 1564855)) (node (lf 9224444023324234301610) (lf 105014769811498) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522861) (lf 8707628905994274553894) (lf 3522861) (lf 3522861)))) (node (node (node (lf 872488965) (lf 3318163) (lf 8707836078174203740210) (lf 872488965)) (node (lf 15503581351) (lf 918829991159250960) (lf 15503581351) (lf 15503581351)) (node (lf 15906480331) (lf 1135017070146060352) (lf 15906480331) (lf 15906480331)) (node (lf 8121147495) (lf 9002677715489687502856) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957189) (lf 107212048072720) (lf 8707773037675025088580) (lf 1140957189)) (node (lf 1378164162030886930) (lf 1135007169977434136) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 118211661586583) (lf 1135024767532761174) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227553852) (lf 7231889365801174908940) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14161436819) (lf 95668451049518) (lf 14161436819) (lf 14161436819)) (node (lf 2039993) (lf 7896071240443822080028) (lf 2039993) (lf 2039993)) (node (lf 1990819) (lf 882782499154460684) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 8707628896098669903892) (lf 3293443) (lf 3293443))) (node (node (lf 10537361557) (lf 138551887888451) (lf 10537361557) (lf 10537361557)) (node (lf 1614019) (lf 1135002771931168814) (lf 1614019) (lf 1614019)) (node (lf 1080994218402152652) (lf 105015977771068) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3178809) (lf 7305793449980110340134) (lf 3178809) (lf 3178809)))) (node (node (node (lf 882786900221427845) (lf 3457393) (lf 7969876246530466807864) (lf 882786900221427845)) (node (lf 129204361715851) (lf 7896071233846752313360) (lf 129204361715851) (lf 129204361715851)) (node (lf 130855776895174) (lf 1135012667535818816) (lf 130855776895174) (lf 130855776895174)) (node (lf 66528440295481) (lf 8707691939896383438856) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 918820095555379332) (lf 13691543576) (lf 9002983994349209714758) (lf 918820095555379332)) (node (lf 12685090965) (lf 119860189937688) (lf 12685090965) (lf 12685090965)) (node (lf 16711885001) (lf 9298276019115222040654) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527037) (lf 7453313345080875483148) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3691192343) (lf 963877534855512118) (lf 3691192343) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 981896879422521372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134156258156740) (lf 1098955282677751820) (lf 134156258156740) (lf 134156258156740)) (node (lf 3293461) (lf 7969840197942238478356) (lf 3293461) (lf 3293461))) (node (node (lf 270359) (lf 963883583041880142) (lf 270359) (lf 270359)) (node (lf 8412634141899923931268) (lf 981894682144096310) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943791) (lf 945864786217418822) (lf 16040943791) (lf 16040943791)) (node (lf 3547567) (lf 801734199140040746) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 9002983986652628320312) (lf 7305658333200028598407)) (node (lf 1433647) (lf 963849490866536464) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 963883583377424462) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303956283609) (lf 945830695518486536) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 1098997064119681112) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 131948912214040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980336845) (lf 9298276037806919712880) (lf 16980336845) (lf 16980336845)) (node (lf 2105591) (lf 7969876222341210996748) (lf 2105591) (lf 2105591))) (node (node (lf 48932092846089) (lf 1135009371618508858) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115557187741) (lf 9298122869240100470812) (lf 106115557187741) (lf 106115557187741)) (node (lf 1621361843598311524) (lf 1098959680724262932) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3473695) (lf 8707773011286746021908) (lf 3473695) (lf 3473695))) (node (node (lf 1269903) (lf 1117010368419266646) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 918839889582620730) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852679219) (lf 115455701016658) (lf 7852679219) (lf 7852679219)) (node (lf 3260747) (lf 8707709972986590625834) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597573) (lf 3473751) (lf 7969822200036403380274) (lf 1597573)) (node (lf 1400995) (lf 79170474541072) (lf 1400995) (lf 1400995)) (node (lf 113813212455051) (lf 1116994970223018042) (lf 113813212455051) (lf 113813212455051)) (node (lf 13724918087124272316500) (lf 7231754255613330292744) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 9597722763) (lf 819744752043212816) (lf 972880880585080892) (lf 9597722763)) (node (lf 16174669969) (lf 95663149137944) (lf 16174669969) (lf 16174669969)) (node (lf 12544308436063486509076) (lf 981897982155374670) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 16980598971) (lf 6789149493632830849036) (lf 16980598971) (lf 16980598971))) (node (node (lf 3422724115) (lf 1135014318951071772) (lf 3422724115) (lf 3422724115)) (node (lf 1405158271937331224) (lf 9150404801462079504412) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1925349) (lf 1062924286098661384) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 6789149498030877360148) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698373275) (lf 13691846723) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 981894681607225390) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 68727060930661) (lf 1062954527366152242) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457327) (lf 9002812839971183280166) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 9003074055346641010738) (lf 1409392645)) (node (lf 1515687) (lf 918834389205827600) (lf 1515687) (lf 1515687)) (node (lf 13758931085) (lf 981896881838440512) (lf 13758931085) (lf 13758931085)) (node (lf 16712130803) (lf 6789167505832317108232) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321394720907) (lf 1080971122617221136) (lf 8707809066472044118084) (lf 86321394720907)) (node (lf 12550824083) (lf 112163071459352) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270018969750) (lf 1117024662674407536) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980599029) (lf 765688909446594572) (lf 16980599029) (lf 16980599029))) (node (node (lf 46730922074131) (lf 1080959579020197934) (lf 46730922074131) (lf 46730922074131)) (node (lf 67623924949035) (lf 9298023790048298139676) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 909832137485139980) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 6936804515414115024916) (lf 3227913) (lf 3227913))) (node (node (lf 88521223348365) (lf 13691543636) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 918839889314185270) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 891820484734795844) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 8707745999584586399782) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3277173) (lf 7969885253729721565240) (lf 2617319431)) (node (lf 1053937981793255562) (lf 109960827142160) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071970524325265550) (lf 9298140903429819285568) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528305946681) (lf 7969840191345168711688) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3154255887) (lf 13086916632) (lf 8707809069770579001418) (lf 3154255887)) (node (lf 103366442500244) (lf 113263388508184) (lf 103366442500244) (lf 103366442500244)) (node (lf 12765696389844703002650) (lf 1080983764853276756) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1056891) (lf 8707691942095406694412) (lf 1056891) (lf 1056891))) (node (node (lf 14429642899) (lf 864793393975787578) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 927827290783072284) (lf 1548349) (lf 1548349)) (node (lf 7047274567) (lf 860290892853379092) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 7305793440084505690132) (lf 3490073) (lf 3490073))) (node (node (lf 221199) (lf 1117005968225271886) (lf 221199) (lf 221199)) (node (lf 12027736550504854511682) (lf 112162400534582) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8855513644349823500462) (lf 1062958376529264710) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260741) (lf 7231952432688632627242) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1188959098322862084) (lf 3506557) (lf 7969876248729490063420) (lf 1188959098322862084)) (node (lf 11142328850567594852366) (lf 1134986279256752144) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089988771729391762) (lf 117661166649428) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153058410315284696) (lf 1062924286098735112) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9346855575561) (lf 109964250284060) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957911) (lf 1117010363385823256) (lf 101717107957911) (lf 101717107957911)) (node (lf 2072733) (lf 860268901815189512) (lf 2072733) (lf 2072733)) (node (lf 2056431) (lf 7453376395475658784780) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252200188107210760) (lf 112163072270400) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 139100906021021) (lf 9298239962830412316700) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742795) (lf 882796792805621798) (lf 7315742795) (lf 7315742795)) (node (lf 3195173) (lf 8707809040083765051412) (lf 3195173) (lf 3195173))) (node (node (lf 1564815) (lf 1117012567442522202) (lf 1564815) (lf 1564815)) (node (lf 110514274869385) (lf 9298023806540972556346) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577896691) (lf 118754235899992) (lf 16577896691) (lf 16577896691)) (node (lf 3178833) (lf 8707746001783609655338) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 7748542331546732412970) (lf 90117)) (node (lf 4362346525) (lf 1135039058432458864) (lf 4362346525) (lf 4362346525)) (node (lf 110514207752328) (lf 1117002671233892410) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577880243) (lf 129749620686943) (lf 16577880243) (lf 16577880243))) (node (node (lf 110510650499207) (lf 3441023) (lf 7969885255928744820796) (lf 110510650499207)) (node (lf 11745419407) (lf 109961631989784) (lf 11745419407) (lf 11745419407)) (node (lf 48933972369429) (lf 981902379933450326) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410180837560) (lf 6789068428839538032652) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 2214731785) (lf 927848736091652124) (lf 2214731785) (lf 2214731785)) (node (lf 135801968320663) (lf 1135043453861691416) (lf 135801968320663) (lf 135801968320663)) (node (lf 778319) (lf 882810539452432392) (lf 778319) (lf 778319)) (node (lf 1153058960071049406) (lf 909804097522712588) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 6107144219) (lf 107215269298240) (lf 6107144219) (lf 6107144219)) (node (lf 1135012671898730652) (lf 9150404811357684154414) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906726091) (lf 801734198536060970) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 1062930883168501780) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3277145) (lf 882803390479368242) (lf 1204363)) (node (lf 56628540203047) (lf 1134986279256260624) (lf 56628540203047) (lf 56628540203047)) (node (lf 8043708269824413548682) (lf 112163609378880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 139104933028069) (lf 8707493781512778776584) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624270987) (lf 109962102702096) (lf 9003074060844199149628) (lf 13624270987)) (node (lf 131954281660560) (lf 112162400288792) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441748167) (lf 119860458373204) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 7969741114352389636108) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 864786796906020910) (lf 10403094675) (lf 10403094675)) (node (lf 1515703) (lf 837755298235498524) (lf 1515703) (lf 1515703)) (node (lf 1990887) (lf 860278797688422412) (lf 1990887) (lf 1990887)) (node (lf 2105537) (lf 8707610881700160389140) (lf 2105537) (lf 2105537))) (node (node (lf 10477894764999764770828) (lf 117661167542358) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559201) (lf 112161863663662) (lf 12953559201) (lf 12953559201)) (node (lf 132507057873101) (lf 1062950674377728056) (lf 132507057873101) (lf 132507057873101)) (node (lf 3277107) (lf 7231970444888118886438) (lf 3277107) (lf 3277107)))) (node (node (node (lf 565253) (lf 3342697) (lf 7969840217733447778360) (lf 565253)) (node (lf 3959808043) (lf 9297978747454954586128) (lf 3959808043) (lf 3959808043)) (node (lf 5302214727) (lf 7896134310629814681664) (lf 5302214727) (lf 5302214727)) (node (lf 16577880247) (lf 7231925392399170682888) (lf 16577880247) (lf 16577880247))) (node (node (lf 112710479126669) (lf 107212852920344) (lf 1062957271447568452) (lf 112710479126669)) (node (lf 8929061901273685835922) (lf 1080969471201902616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882073) (lf 1117005965339295822) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719085) (lf 7231925394598193938444) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981044251920580612) (lf 837769597188259894) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916399648923) (lf 981894680399265820) (lf 103916399648923) (lf 103916399648923)) (node (lf 893029) (lf 972854491702034444) (lf 893029) (lf 893029)) (node (lf 3375377) (lf 7969822183543728963604) (lf 3375377) (lf 3375377))) (node (node (lf 12684894365) (lf 131955086876784) (lf 12684894365) (lf 12684894365)) (node (lf 11953940565910645915652) (lf 8855301946572114755638) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960527) (lf 107764958167108) (lf 7449960527) (lf 7449960527)) (node (lf 3350935) (lf 9002956955159259398182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 8707773031077955321912) (lf 11208302727)) (node (lf 892971) (lf 927853683088670736) (lf 892971) (lf 892971)) (node (lf 184725470298128) (lf 13691846740) (lf 184725470298128) (lf 184725470298128)) (node (lf 113643749955258445950812216) (lf 7969876220142187741192) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731956875) (lf 136350381572120) (lf 9003074068540780544074) (lf 9731956875)) (node (lf 134153036562580) (lf 136353133035544) (lf 134153036562580) (lf 134153036562580)) (node (lf 16846119115) (lf 1135043453861691476) (lf 16846119115) (lf 16846119115)) (node (lf 1007727) (lf 7748479264659274694668) (lf 1007727) (lf 1007727))) (node (node (lf 13745439023113) (lf 927843788759089210) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107771) (lf 981870486714220572) (lf 8389107771) (lf 8389107771)) (node (lf 16577781959) (lf 945860935041040404) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 8707745989688981749780) (lf 3440925) (lf 3440925))) (node (node (lf 516111) (lf 119857706909780) (lf 516111) (lf 516111)) (node (lf 113812943986823) (lf 9150512902146787754038) (lf 113812943986823) (lf 113812943986823)) (node (lf 8657969257) (lf 111063493050442) (lf 8657969257) (lf 8657969257)) (node (lf 3227975) (lf 9002839863767970807850) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548871) (lf 3375445) (lf 9002956957358282653738) (lf 548871)) (node (lf 10805813393) (lf 702640708586242064) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519692063694914) (lf 981896881435787322) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9224480056519836713138) (lf 1099008059235991647) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13490069641) (lf 95668450910254) (lf 7969903270327254335548) (lf 13490069641)) (node (lf 131403384971431) (lf 963856087935844376) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 1117012567778066522) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389615707) (lf 7453151215494289850380) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956873) (lf 981874339434151964) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 8855220867485170778140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 909832137216704520) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 9002956940865608237068) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361547) (lf 1080969474624847936) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 864786791604420654) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 882798991828877354) (lf 16846250187) (lf 16846250187)) (node (lf 3375405) (lf 6789167522324991524902) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597587) (lf 3473755) (lf 9002902918560800620594) (lf 1597587)) (node (lf 1324114369164140550) (lf 918820095554453520) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 13758980293) (lf 981894682815184960) (lf 13758980293) (lf 13758980293)) (node (lf 1135043461982863588) (lf 7231790284410349322248) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7453250302387237781643) (lf 927831143100301328) (lf 9002902928456405270596) (lf 7453250302387237781643)) (node (lf 1378133375436873746) (lf 981884780365135896) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 119311441649815) (lf 981902380201885782) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020102025499227619436) (lf 6567806579146423091212) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14161207443) (lf 112163273687086) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 900825489059872796) (lf 16711622839) (lf 16711622839)) (node (lf 1925315) (lf 860288693293219852) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 7231889370199221420052) (lf 3219847) (lf 3219847))) (node (node (lf 10478020867438799912972) (lf 131954818023491) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 581699) (lf 1135019267961356334) (lf 581699) (lf 581699)) (node (lf 139104396091597) (lf 882808887433527356) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424567) (lf 846767996390572070) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 7305793459875714990136) (lf 10000375941)) (node (lf 10994736881380318601226) (lf 900825488254566416) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 131405532717255) (lf 981890277923520576) (lf 131405532717255) (lf 131405532717255)) (node (lf 9150697582724241866934) (lf 7231952413996934955016) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 918813498284261508) (lf 105564055535640) (lf 8707809067571555745862) (lf 918813498284261508)) (node (lf 12685041813) (lf 113263120072728) (lf 12685041813) (lf 12685041813)) (node (lf 14564384969) (lf 9298122896727891165262) (lf 14564384969) (lf 14564384969)) (node (lf 141304224653501) (lf 6936804511016068513804) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85771907383428) (lf 112163273752630) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 927853683893977116) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443613413) (lf 1062926485121916940) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 7231970434992514236436) (lf 3490065) (lf 3490065))) (node (node (lf 12684861581) (lf 138552156905596) (lf 12684861581) (lf 12684861581)) (node (lf 125907840311429) (lf 927851486615552054) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175194319) (lf 1098986074036666436) (lf 16175194319) (lf 16175194319)) (node (lf 3473729) (lf 9003074048749571244070) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 9002956965054864048184) (lf 11208417415)) (node (lf 892941) (lf 1080976070419546128) (lf 892941) (lf 892941)) (node (lf 102158438020456222141603906) (lf 136353133691000) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775554777) (lf 891787499989942280) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 11745222795) (lf 783715955829489692) (lf 1098993765584797778) (lf 11745222795)) (node (lf 31339772698647) (lf 981897974504865816) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794253) (lf 9150666042126304673878) (lf 1794253) (lf 1794253)) (node (lf 909407) (lf 9002857861673805905932) (lf 909407) (lf 909407))) (node (node (lf 48929945329673) (lf 981891933633462330) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723839311901) (lf 8043744272225569259548) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642341) (lf 81370840555540) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359007) (lf 9002902902068126203924) (lf 3359007) (lf 3359007))) (node (node (lf 1319055) (lf 138549404860500) (lf 1319055) (lf 1319055)) (node (lf 127007486173319) (lf 8043744286519220420662) (lf 127007486173319) (lf 127007486173319)) (node (lf 140753663541484) (lf 1098989367538212938) (lf 140753663541484) (lf 140753663541484)) (node (lf 3162443) (lf 7748479281151949111338) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1098971775352242218) (lf 1138821)) (node (lf 1319057) (lf 864770297587499024) (lf 1319057) (lf 1319057)) (node (lf 99740291233317385788735498) (lf 963872580610719802) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727329415253) (lf 6567671468958578475016) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5033287691) (lf 878287698908119056) (lf 945859282820808764) (lf 5033287691)) (node (lf 1433745) (lf 864786790262095896) (lf 1433745) (lf 1433745)) (node (lf 12544308436063486623812) (lf 1135043458961997944) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16980599027) (lf 8707529812508821061644) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805715081) (lf 1116982328255512604) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023607) (lf 918834390011133980) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 972852292678778888) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 1062926485121990668) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698111123) (lf 1135012670153392192) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 112163609231406) (lf 1564847) (lf 1564847)) (node (lf 1941613) (lf 1062954526829281322) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 9002776811174164250662) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 9002983983354093436978) (lf 1409359877)) (node (lf 12282290311) (lf 783705505637187600) (lf 12282290311) (lf 12282290311)) (node (lf 13758980237) (lf 927853686309896256) (lf 13758980237) (lf 13758980237)) (node (lf 8121147479) (lf 6936723444023752441864) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946296333) (lf 963859940119330832) (lf 9002920942854914785348) (lf 1946296333)) (node (lf 12550856883) (lf 109963645501464) (lf 12550856883) (lf 12550856883)) (node (lf 1108004270019068102) (lf 1080983771027472474) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020088513050675347516) (lf 7305676342096147333132) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7748434236364146507923) (lf 107214061338670) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 8043645193033766928412) (lf 16711688377) (lf 16711688377)) (node (lf 8929278100447367282850) (lf 891789696731439116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 9002776801278559600660) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186381) (lf 138551888470140) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 9150666020136072118318) (lf 1630403) (lf 1630403)) (node (lf 1135039063399416012) (lf 103361073111100) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3211577) (lf 7748515307749944885286) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 3482023) (lf 882806689014251576) (lf 1105927)) (node (lf 129205167022219) (lf 9150449830861283524624) (lf 129205167022219) (lf 129205167022219)) (node (lf 113813011087502) (lf 8043744292016778559552) (lf 113813011087502) (lf 113813011087502)) (node (lf 70926621122617) (lf 9002839845076273135624) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1171471) (lf 13691805720) (lf 1062958370959196230) (lf 1171471)) (node (lf 16443220153) (lf 131954818023448) (lf 16443220153) (lf 16443220153)) (node (lf 136354006221000) (lf 981902372551442516) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980549821) (lf 7748461250260765179916) (lf 16980549821) (lf 16980549821))) (node (node (lf 5838675991) (lf 981891933365026870) (lf 5838675991) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 1080976071224852508) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 860280997248581652) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 846758100785922068) (lf 3326229) (lf 3326229))) (node (node (lf 270351) (lf 981897979403911246) (lf 270351) (lf 270351)) (node (lf 1026930679425286276) (lf 1080973873946427446) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911055) (lf 972886383981690950) (lf 16040911055) (lf 16040911055)) (node (lf 3178821) (lf 8707664936990316838954) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1062950674377801784) (lf 1122313)) (node (lf 61026049810471) (lf 981863889644453904) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361377491) (lf 981897981886939214) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283577) (lf 8707809033486695284744) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892968591) (lf 864780749122306076) (lf 9003074076237361938520) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 136347495596056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698520733) (lf 107764958093380) (lf 14698520733) (lf 14698520733)) (node (lf 2105583) (lf 882782499758440460) (lf 2105583) (lf 2105583))) (node (node (lf 84628054144109948558278664) (lf 1135014320964337722) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 139101174472891) (lf 8855419025868775440412) (lf 139101174472891) (lf 139101174472891)) (node (lf 1621361844068098150) (lf 860280998456541222) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3490079) (lf 9002920916466635718676) (lf 3490079) (lf 3490079))) (node (node (lf 1564827) (lf 1135024766928781398) (lf 1564827) (lf 1564827)) (node (lf 8486466154191170060422) (lf 864793388674187322) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986896947) (lf 1062964968028889170) (lf 7986896947) (lf 7986896947)) (node (lf 3293515) (lf 9002857878166480322602) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 9002839868166017318962) (lf 1138823)) (node (lf 1466531) (lf 963849490866044944) (lf 1466531) (lf 1466531)) (node (lf 129207314784459) (lf 1135009369000935482) (lf 129207314784459) (lf 129207314784459)) (node (lf 13724936101522781798484) (lf 7305541231908302716936) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10403029131) (lf 878301992559493136) (lf 8707836083671761879100) (lf 10403029131)) (node (lf 1581201) (lf 1080959575597105176) (lf 1581201) (lf 1581201)) (node (lf 1761367) (lf 1080977173957705806) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 6936723446222775697420) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570207763) (lf 819750800632234030) (lf 5570207763) (lf 5570207763)) (node (lf 1405189058732695606) (lf 9297978754052024352796) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1990885) (lf 1098983321566609416) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 6936723450620822208532) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043618171440365453450) (lf 13691846851) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 1080973873409556526) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8389533805) (lf 1098983324385181746) (lf 8389533805) (lf 8389533805)) (node (lf 3506479) (lf 6936804525309719674918) (lf 3506479) (lf 3506479)))) (node (node (node (lf 106501) (lf 3178857) (lf 7231970454783723536440) (lf 106501)) (node (lf 1368201) (lf 819734302656217104) (lf 1368201) (lf 1368201)) (node (lf 130305886822541) (lf 1080976073640771648) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130791) (lf 6936741458422261956616) (lf 16712130791) (lf 16712130791))) (node (node (lf 112709673787531) (lf 1116982327450206224) (lf 9002956971651933814852) (lf 112709673787531)) (node (lf 16308986035) (lf 927847081589604376) (lf 16308986035) (lf 16308986035)) (node (lf 1108003719927611542) (lf 1135039061183922288) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067245757) (lf 8707628891700623392780) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15944596496389) (lf 1080971124630487086) (lf 15944596496389) (lf 15944596496389)) (node (lf 94902964506261946789871642) (lf 112163609083932) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047258181) (lf 909804096918732812) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 7231952420594004721684) (lf 3293449) (lf 3293449))) (node (node (lf 103914654638229) (lf 13690896451) (lf 103914654638229) (lf 103914654638229)) (node (lf 1459221260487139394) (lf 7600923349557583544374) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7584211051) (lf 909834889686761540) (lf 7584211051) (lf 7584211051)) (node (lf 3391803) (lf 9002893904764476096550) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3309941) (lf 891813888269008952) (lf 4764803079)) (node (lf 1053944578863022218) (lf 963880281084444688) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583948817) (lf 9150666030031676768320) (lf 7583948817) (lf 7583948817)) (node (lf 70926621024313) (lf 846751503716155400) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5301739535) (lf 117658683621400) (lf 9002956974950468698186) (lf 5301739535)) (node (lf 134153036562610) (lf 13690896408) (lf 134153036562610) (lf 134153036562610)) (node (lf 12765696389844702937114) (lf 1117012562409111636) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1056887) (lf 9002839847275296391180) (lf 1056887) (lf 1056887))) (node (node (lf 12282159239) (lf 878307492936286266) (lf 12282159239) (lf 12282159239)) (node (lf 4362575931) (lf 7896134290838605381660) (lf 4362575931) (lf 4362575931)) (node (lf 7047274535) (lf 882810540257738772) (lf 7047274535) (lf 7047274535)) (node (lf 3522841) (lf 7453367392674450538516) (lf 3522841) (lf 3522841))) (node (node (lf 516123) (lf 1117005970372755534) (lf 516123) (lf 516123)) (node (lf 12027736546106338197510) (lf 963882482657837110) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974385) (lf 1062958370959122502) (lf 1974385) (lf 1974385)) (node (lf 3293509) (lf 7305739408983605051434) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188963496369373188) (lf 3539325) (lf 882808888037507132) (lf 1188963496369373188)) (node (lf 11142328850567594819598) (lf 9298275985030361579536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 119860189937748) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315284664) (lf 9003074032256896827400) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1140973581) (lf 112161126055964) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 1135024762163740696) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980222109) (lf 860280996443275272) (lf 16980222109) (lf 16980222109)) (node (lf 2056383) (lf 7969885229540465754124) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252200188107194376) (lf 112163273834560) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953559197) (lf 9298275991627431346204) (lf 12953559197) (lf 12953559197)) (node (lf 7315742763) (lf 1062954526560845862) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 9002956945263654748180) (lf 3227941) (lf 3227941))) (node (node (lf 855771900466610318) (lf 1135026963804553306) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 119310502125705) (lf 112163609329722) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846332147) (lf 1062968266563772504) (lf 16846332147) (lf 16846332147)) (node (lf 3211601) (lf 9002893906963499352106) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 548869) (lf 3162451) (lf 909820590197129258) (lf 548869)) (node (lf 2214797329) (lf 1135039060579942512) (lf 2214797329) (lf 2214797329)) (node (lf 118760746303624) (lf 1135017069743407162) (lf 118760746303624) (lf 118760746303624)) (node (lf 16846315731) (lf 134153237332072) (lf 16846315731) (lf 16846315731))) (node (node (lf 13490004103) (lf 3506559) (lf 8707755018878469062716) (lf 13490004103)) (node (lf 16040452263) (lf 112160655245336) (lf 16040452263) (lf 16040452263)) (node (lf 64327135158341) (lf 1117010368754810966) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 6936642381429482881036) (lf 2056315) (lf 2056315))) (node (node (lf 10035172900632860393480) (lf 89620667334684) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 900815593455075356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2105561) (lf 882780300131205128) (lf 2105561) (lf 2105561)) (node (lf 2105473) (lf 7969939272735994298380) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 963877535526600768) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 918836590242381870) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 828755796300333098) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 1098959680724336660) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3342681) (lf 8707746006181656166450) (lf 1335435)) (node (lf 56628540137479) (lf 6715317483540607893520) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634004080183119200394) (lf 927851487286640704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980582645) (lf 9002641686692668473352) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476885643) (lf 109964250185744) (lf 7453376426261984362564) (lf 11476885643)) (node (lf 1466419) (lf 927841584031383576) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 131955086458964) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 747674510937079820) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 878307492130979886) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 8855274910680699322396) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 860280996711710732) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 9002758786880050085908) (lf 3162371) (lf 3162371))) (node (node (lf 10478020867438799962132) (lf 119860190535770) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 17248559293) (lf 981896880630480942) (lf 17248559293) (lf 17248559293)) (node (lf 139104127639757) (lf 1098983324787834936) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309875) (lf 7305757421183091310630) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9463472261) (lf 3178861) (lf 846777891995222072) (lf 9463472261)) (node (lf 7181033515) (lf 900822189719633936) (lf 7181033515) (lf 7181033515)) (node (lf 7449731147) (lf 8043708263219759530048) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 8707664918298619166728) (lf 16577781975) (lf 16577781975))) (node (node (lf 112710479093893) (lf 95668450738200) (lf 1098986069003403332) (lf 112710479093893)) (node (lf 12685090995) (lf 1116998268757737496) (lf 12685090995) (lf 12685090995)) (node (lf 66526426865689) (lf 1135020364117213262) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249050869) (lf 801717706465624076) (lf 17249050869) (lf 17249050869))) (node (node (lf 10182981046450943836164) (lf 864791194952532022) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001394393267) (lf 1080973872201596956) (lf 138001394393267) (lf 138001394393267)) (node (lf 7852564549) (lf 105012756545548) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 828743702276407316) (lf 3408145) (lf 3408145))) (node (node (lf 103914386137229) (lf 131955087138928) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907840344261) (lf 9150449851752004452406) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449731119) (lf 107759119622212) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 8707836071577133973542) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 7969939296925250109496) (lf 13355786375)) (node (lf 7315218445) (lf 112159850397712) (lf 7315218445) (lf 7315218445)) (node (lf 22549495824) (lf 117661436018774) (lf 22549495824) (lf 22549495824)) (node (lf 113643491687329514818043960) (lf 882780300735184904) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731956871) (lf 136352529055768) (lf 8707836095766389784658) (lf 9731956871)) (node (lf 1499191) (lf 138552156323864) (lf 1499191) (lf 1499191)) (node (lf 14698504347) (lf 8855419057754612645974) (lf 14698504347) (lf 14698504347)) (node (lf 1007711) (lf 7969840193544191967244) (lf 1007711) (lf 1007711))) (node (node (lf 31337759301653) (lf 107214866645050) (lf 31337759301653) (lf 31337759301653)) (node (lf 68723570860061) (lf 1080949679992766492) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 945837291984273428) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 9002893894868871446548) (lf 3473693) (lf 3473693))) (node (node (lf 86441664369572614215221262) (lf 119859854393428) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023060679) (lf 981884780365381686) (lf 127008023060679) (lf 127008023060679)) (node (lf 13577380161132323242088) (lf 111057654505546) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260743) (lf 7231970447087142141994) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 972870984980430890) (lf 155659)) (node (lf 12953329821) (lf 783705503086870544) (lf 12953329821) (lf 12953329821)) (node (lf 12175256455500754599946) (lf 1080976073238118458) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007157) (lf 5460866824533992112136) (lf 2007157) (lf 2007157))) (node (node (lf 900799099506311300) (lf 138549404860483) (lf 8707773033276978577468) (lf 900799099506311300)) (node (lf 131403384971407) (lf 1116978477548142616) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972254741) (lf 1135026966287581274) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615675) (lf 7748299120674179547148) (lf 8389615675) (lf 8389615675))) (node (node (lf 88520417976457) (lf 981891931620196380) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653868811560468630) (lf 9150368772665060474908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 909801897895477256) (lf 942181) (lf 942181)) (node (lf 8658034801) (lf 972854492306014220) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550643867) (lf 1080971125838446656) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 8855301942174068244526) (lf 1581247) (lf 1581247)) (node (lf 16846250155) (lf 891817740988891178) (lf 16846250155) (lf 16846250155)) (node (lf 3391789) (lf 6936741474914936373286) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3490139) (lf 909824988243640370) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 702640712344371216) (lf 12282355879) (lf 12282355879)) (node (lf 130305886871749) (lf 1080973874617516096) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023543) (lf 7748299118475156291592) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 927848735286345744) (lf 7748542345840383574084) (lf 1155085)) (node (lf 1378164162030911539) (lf 1080963973643681816) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 135804250415255) (lf 1080981572004216918) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672658419772) (lf 6789167508031340363788) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12013756563) (lf 927837191689322542) (lf 12013756563) (lf 12013756563)) (node (lf 1581241) (lf 918839887569354780) (lf 1581241) (lf 1581241)) (node (lf 1925283) (lf 860290892316508172) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 7748398204264028389396) (lf 3227907) (lf 3227907))) (node (node (lf 86322065875085) (lf 131954818703472) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 981880382318870574) (lf 614467) (lf 614467)) (node (lf 9298240007368016167116) (lf 909832140706365500) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506487) (lf 8707709970787567370278) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221601413) (lf 3408241) (lf 7453367412465659838520) (lf 13221601413)) (node (lf 102816082649227) (lf 918839886764048400) (lf 102816082649227) (lf 102816082649227)) (node (lf 113813078204559) (lf 1080969471202066496) (lf 113813078204559) (lf 113813078204559)) (node (lf 2039929) (lf 7969822176946659196936) (lf 2039929) (lf 2039929))) (node (node (lf 918820095555379338) (lf 107215269134360) (lf 9002956972751445442630) (lf 918820095555379338)) (node (lf 16443220147) (lf 13422460952) (lf 16443220147) (lf 16443220147)) (node (lf 16711885015) (lf 9150566958536455831630) (lf 16711885015) (lf 16711885015)) (node (lf 17249050813) (lf 7231952416195958210572) (lf 17249050813) (lf 17249050813))) (node (node (lf 1237015) (lf 927848737836482614) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 112160655704092) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676933) (lf 1098955282677489676) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 7305757411287486660628) (lf 3178773) (lf 3178773))) (node (node (lf 6936696433977169445004) (lf 113260637093966) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026932878649893058) (lf 109963377279030) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16175194287) (lf 1098986069003329604) (lf 16175194287) (lf 16175194287)) (node (lf 3506497) (lf 6789203553321033809962) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 972878681561825336) (lf 13355901063)) (node (lf 7315365901) (lf 1117004867438575632) (lf 7315365901) (lf 7315365901)) (node (lf 102158438002440724053245970) (lf 138552156946556) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775554745) (lf 8707754990291166740488) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 13892706443) (lf 878297595318222876) (lf 9003074072938827055186) (lf 13892706443)) (node (lf 30239992635415) (lf 1117005965339246616) (lf 30239992635415) (lf 30239992635415)) (node (lf 2072795) (lf 9298276023513268551766) (lf 2072795) (lf 2072795)) (node (lf 115457138689183988937637950) (lf 7305793435686459179020) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48932092846101) (lf 1080966176089964602) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107741) (lf 8855401011470265925660) (lf 8389107741) (lf 8389107741)) (node (lf 13282196226605860044900) (lf 1062930883168428052) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 7748542319452104507412) (lf 3408159) (lf 3408159))) (node (node (lf 1564833) (lf 138551552344148) (lf 1564833) (lf 1564833)) (node (lf 8486466157489772093634) (lf 9150666024534118629430) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990771) (lf 972892974609006674) (lf 1990771) (lf 1990771)) (node (lf 3195211) (lf 7969840210036866383914) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 9003074050948594499626) (lf 1204357)) (node (lf 1581217) (lf 109960826650640) (lf 1581217) (lf 1581217)) (node (lf 120410416455883) (lf 981886979388637242) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867109) (lf 6789032397843495747592) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2885902347) (lf 783715955024183312) (lf 8707809062073997606972) (lf 2885902347)) (node (lf 1974447) (lf 109962840096792) (lf 1974447) (lf 1974447)) (node (lf 12544182333624451366932) (lf 113263388557390) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16980599019) (lf 9002677717688710758412) (lf 16980599019) (lf 16980599019))) (node (node (lf 720655664502898824) (lf 1116999920441557020) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524279136281) (lf 819740899725983772) (lf 66524279136281) (lf 66524279136281)) (node (lf 13060808272824844976194) (lf 105012488110088) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249050865) (lf 1098955282677825548) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627467) (lf 1135014321366990912) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 927851486078681134) (lf 1581121) (lf 1581121)) (node (lf 68727060930667) (lf 1098983323848310826) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408175) (lf 7231925408891845099558) (lf 3408175) (lf 3408175)))) (node (node (node (lf 73733) (lf 3162467) (lf 1062947375842918450) (lf 73733)) (node (lf 15503646887) (lf 7084369458605781860368) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871693) (lf 112163071623232) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 7231871349203642138632) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946263557) (lf 981874338628845584) (lf 7969939303522319876164) (lf 1946263557)) (node (lf 12282388627) (lf 112162668757016) (lf 12282388627) (lf 12282388627)) (node (lf 972895731106496662) (lf 1117012568046501978) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14020102025498824900668) (lf 7748398199865981878284) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1220629) (lf 963865988708352046) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 8855301932278463594524) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 891817738975625228) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 8707664924895688933396) (lf 3178761) (lf 3178761))) (node (node (lf 10537361549) (lf 113263389204558) (lf 10537361549) (lf 10537361549)) (node (lf 1663171) (lf 7896044233139708969014) (lf 1663171) (lf 1663171)) (node (lf 1135037413930598604) (lf 1062954528037240892) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3277113) (lf 7969876236634862157862) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1006706695) (lf 3539313) (lf 8707746009480191049784) (lf 1006706695)) (node (lf 837765199679471754) (lf 9298023783451228373008) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130855776895118) (lf 9150548936441364922432) (lf 130855776895118) (lf 130855776895118)) (node (lf 66528306077785) (lf 7231970428395444469768) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1140973579) (lf 113260637044760) (lf 9003074066341757288518) (lf 1140973579)) (node (lf 16443187349) (lf 136352864600088) (lf 16443187349) (lf 16443187349)) (node (lf 1794139) (lf 1080981565829988436) (lf 1794139) (lf 1794139)) (node (lf 16980484285) (lf 7969822179145682452492) (lf 16980484285) (lf 16980484285))) (node (node (lf 5838921751) (lf 1135007172595253302) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 1117004868243882012) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449944167) (lf 860285395295158292) (lf 7449944167) (lf 7449944167)) (node (lf 3375385) (lf 8707709960891962720276) (lf 3375385) (lf 3375385))) (node (node (lf 778273) (lf 981897981551394894) (lf 778273) (lf 778273)) (node (lf 1026932878448541828) (lf 1117002670965456950) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911023) (lf 972886377539240006) (lf 16040911023) (lf 16040911023)) (node (lf 3195205) (lf 9002812842170206535722) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13745036271623) (lf 3441021) (lf 9003074058645175894072) (lf 13745036271623)) (node (lf 11142112669538808283150) (lf 1080943082922999824) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970954113218) (lf 1117005970708299854) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641107641) (lf 9002956938666584981512) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7600842263877932630150) (lf 878307490923020316) (lf 1099008059235991656) (lf 7600842263877932630150)) (node (lf 93696104730988573316399126) (lf 138546787287064) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2072781) (lf 860264503768612872) (lf 2072781) (lf 2072781)) (node (lf 2105535) (lf 8707745985290935238668) (lf 2105535) (lf 2105535))) (node (node (lf 84628054252200188107210772) (lf 109964048228416) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 9150566931048665137180) (lf 12685107357) (lf 12685107357)) (node (lf 1621361844068098148) (lf 765703202493775910) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3522847) (lf 7969939277134040809492) (lf 3522847) (lf 3522847))) (node (node (lf 1237135) (lf 1080983768276009050) (lf 1237135) (lf 1237135)) (node (lf 8486466157489704943750) (lf 8855301948771138011194) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8255332403) (lf 1098993765584617535) (lf 8255332403) (lf 8255332403)) (node (lf 3342667) (lf 7748515309948968140842) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 846774593460338738) (lf 1204359)) (node (lf 19596607492) (lf 981863889643962384) (lf 19596607492) (lf 19596607492)) (node (lf 129207314800843) (lf 8043744288718243676218) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104933028083) (lf 7748263089678137262088) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11476770955) (lf 837759150552727568) (lf 9002983988851651575868) (lf 11476770955)) (node (lf 1974465) (lf 1116988373152940056) (lf 1974465) (lf 1974465)) (node (lf 48934106587207) (lf 1117005970976735310) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 7231871351402665394188) (lf 16846315707) (lf 16846315707))) (node (node (lf 3422773267) (lf 878301994572759086) (lf 3422773267) (lf 3422773267)) (node (lf 1405189058262908952) (lf 7084387479601361141788) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1876163) (lf 1098953083654496264) (lf 1876163) (lf 1876163)) (node (lf 2105593) (lf 7231871355800711905300) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 113263120769102) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601568) (lf 1117002670428586030) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8389501029) (lf 882810542673657912) (lf 8389501029) (lf 8389501029)) (node (lf 3522863) (lf 7231952430489609371686) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 7305757431078695960632) (lf 4630618117)) (node (lf 1515657) (lf 7896026197850478526480) (lf 1515657) (lf 1515657)) (node (lf 15906480269) (lf 1117004870659801152) (lf 15906480269) (lf 15906480269)) (node (lf 16712130775) (lf 7231889363602151653384) (lf 16712130775) (lf 16712130775))) (node (node (lf 112710479093899) (lf 1134996725959720976) (lf 972885278631592004) (lf 112710479093899)) (node (lf 102816619585683) (lf 105558753935384) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 1135043459230433400) (lf 1777753) (lf 1777753)) (node (lf 16980599021) (lf 9002776796880513089548) (lf 16980599021) (lf 16980599021))) (node (node (lf 46731190542357) (lf 1116988376039227438) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 927851484870721564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 860261) (lf 945860934504169484) (lf 860261) (lf 860261)) (node (lf 3326217) (lf 7305739396888977145876) (lf 3326217) (lf 3326217))) (node (node (lf 10805813397) (lf 13691805780) (lf 10805813397) (lf 10805813397)) (node (lf 1459212463387459588) (lf 864791189650931766) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7584211047) (lf 909834883244310596) (lf 7584211047) (lf 7584211047)) (node (lf 3440955) (lf 8707755006783841157158) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 8707755016679445807160) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 981894679593959440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 22549495886) (lf 9298239982621621616704) (lf 22549495886) (lf 22549495886)) (node (lf 66527500640313) (lf 8707709954294892953608) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3154239499) (lf 117660831105048) (lf 8707836091368343273546) (lf 3154239499)) (node (lf 1098981675520901268) (lf 117661435084824) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 14698569931) (lf 1135026961187029076) (lf 14698569931) (lf 14698569931)) (node (lf 1056879) (lf 7231970430594467725324) (lf 1056879) (lf 1056879))) (node (node (lf 14429642887) (lf 109964250529850) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 8043708243428550230044) (lf 35738222026781) (lf 35738222026781)) (node (lf 6912794663) (lf 882786897200971796) (lf 6912794663) (lf 6912794663)) (node (lf 3244315) (lf 7748515297854340235284) (lf 3244315) (lf 3244315))) (node (node (lf 778267) (lf 1135020366734786638) (lf 778267) (lf 778267)) (node (lf 12027736550504384708614) (lf 1080976072969682998) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129856946281) (lf 1098987168514957382) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342661) (lf 7969822195638356869162) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188963496839159814) (lf 3359103) (lf 8707746011679214305340) (lf 1188963496839159814)) (node (lf 11745452199) (lf 783712100156669976) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 131954818023508) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302812229816) (lf 6124985642184786214924) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1140973577) (lf 112160655564828) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669463) (lf 1080983764853276696) (lf 135802102669463) (lf 135802102669463)) (node (lf 138553096503452) (lf 860288693024784392) (lf 138553096503452) (lf 138553096503452)) (node (lf 2023663) (lf 891789699013197836) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 927847087293972544) (lf 1269787) (lf 1269787)) (node (lf 16980123837) (lf 7084369475098456277038) (lf 16980123837) (lf 16980123837)) (node (lf 7181262891) (lf 1062940778773078054) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 972858890352525332) (lf 3260709) (lf 3260709))) (node (node (lf 1318945) (lf 1135026965952036954) (lf 1318945) (lf 1318945)) (node (lf 119310502109321) (lf 109963645714490) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443662547) (lf 1098997069152944216) (lf 16443662547) (lf 16443662547)) (node (lf 3244369) (lf 7748524317148222898218) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 90119) (lf 3277139) (lf 945849387216158762) (lf 90119)) (node (lf 4362346521) (lf 1135043456478969976) (lf 4362346521) (lf 4362346521)) (node (lf 118760746287240) (lf 112162668970042) (lf 118760746287240) (lf 118760746287240)) (node (lf 16846315699) (lf 134148204068959) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731907717) (lf 3539327) (lf 9002902924058358759484) (lf 9731907717)) (node (lf 16040452239) (lf 927827290380009496) (lf 16040452239) (lf 16040452239)) (node (lf 46734814781461) (lf 1135024767264325718) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615731) (lf 7231790286609372577804) (lf 8389615731) (lf 8389615731))) (node (node (lf 79724190736521) (lf 107212853379100) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925158) (lf 918829991964557340) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777825) (lf 891817738707189768) (lf 1777825) (lf 1777825)) (node (lf 8658067577) (lf 945832894541742092) (lf 8658067577) (lf 8658067577))) (node (node (lf 85232590957988797898440714) (lf 981890282822516800) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516155) (lf 900825490267832366) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 860290894329774122) (lf 16040943819) (lf 16040943819)) (node (lf 3309863) (lf 9003074038853966594068) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3359067) (lf 9002893911361545863218) (lf 1597579)) (node (lf 1324114369164197927) (lf 7084252365015470014480) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 8634058123378647646346) (lf 109964048367680) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712114405) (lf 6789068426640514777096) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624369291) (lf 112161125957648) (lf 891820485338775620) (lf 13624369291)) (node (lf 32439284424723) (lf 100061195714584) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311441748119) (lf 136353133035604) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 8707610877302113878028) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 109964250431534) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 9150422815860589019164) (lf 12953526455) (lf 12953526455)) (node (lf 1892515) (lf 765688908842614796) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 6789167512429386874900) (lf 3187075) (lf 3187075))) (node (node (lf 10478020867438799962124) (lf 119860190797914) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 9445602264933595545760) (lf 1080976072432812078) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139104396091621) (lf 1098979471933562936) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326259) (lf 7748479278952925855782) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 8707709980683172020280) (lf 10000343173)) (node (lf 7181131819) (lf 918836588229115920) (lf 7181131819) (lf 7181131819)) (node (lf 5302214671) (lf 9150512907644345892928) (lf 5302214671) (lf 5302214671)) (node (lf 16577781943) (lf 9002812823478508863496) (lf 16577781943) (lf 16577781943))) (node (node (lf 702640716170477700) (lf 102265520603160) (lf 9003074065242245660740) (lf 702640716170477700)) (node (lf 12416606357) (lf 1135012667535654936) (lf 12416606357) (lf 12416606357)) (node (lf 1549304248486510676) (lf 8043744299713359953998) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 141304224719037) (lf 8707664920497642422284) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537312403) (lf 878307492667850806) (lf 10537312403) (lf 10537312403)) (node (lf 103916399583387) (lf 1117002669220626460) (lf 103916399583387) (lf 103916399583387)) (node (lf 958565) (lf 76972794044428) (lf 958565) (lf 958565)) (node (lf 3440913) (lf 8707691946493453205524) (lf 3440913) (lf 3440913))) (node (node (lf 10537312397) (lf 136353133650040) (lf 10537312397) (lf 10537312397)) (node (lf 112713432342661) (lf 9298023804341949300790) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175194347) (lf 1062957277017636932) (lf 16175194347) (lf 16175194347)) (node (lf 3408193) (lf 9002983976757023670310) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 945857083797553208) (lf 11208351879)) (node (lf 499725) (lf 963882480107700240) (lf 499725) (lf 499725)) (node (lf 1728595) (lf 119860459274330) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445145505848) (lf 8707745983091911983112) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745239183) (lf 138549404860440) (lf 9002984000946279481426) (lf 11745239183)) (node (lf 31339772796967) (lf 113255335444504) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 9150566962934502342742) (lf 138003407790235) (lf 138003407790235)) (node (lf 974959) (lf 846753702739410956) (lf 974959) (lf 974959))) (node (node (lf 31337759301641) (lf 963877535123947578) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575901) (lf 1116978477548601372) (lf 4362575901) (lf 4362575901)) (node (lf 15503777959) (lf 972858889748545556) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 7748524305053594992660) (lf 3490077) (lf 3490077))) (node (node (lf 1319067) (lf 131954482479188) (lf 1319067) (lf 1319067)) (node (lf 118210990497927) (lf 1116992771199762486) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194349) (lf 1062960575552520266) (lf 16175194349) (lf 16175194349)) (node (lf 3293511) (lf 7305757423382114566186) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 9518817189505810874372) (lf 3424597) (lf 8707836073776157229098) (lf 9518817189505810874372)) (node (lf 1319069) (lf 819734300642705424) (lf 1319069) (lf 1319069)) (node (lf 12175328513094792527882) (lf 1117004870257147962) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727597867123) (lf 6124949611188743929864) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1138699) (lf 89619861536784) (lf 9002920938456868274236) (lf 1138699)) (node (lf 8781505959233624260750) (lf 1134992876326060056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 1117024662405972080) (lf 64327403610133) (lf 64327403610133)) (node (lf 8255266875) (lf 7969660049559096819724) (lf 8255266875) (lf 8255266875))) (node (node (lf 9731940489) (lf 1080953531236483100) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 7084369465202851627036) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 945860934235734024) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 8707836057283482812428) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698127515) (lf 1116998271643877440) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 9150449847353957941294) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 909832139498405930) (lf 15772246187) (lf 15772246187)) (node (lf 3457325) (lf 7231889380094826070054) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3539291) (lf 9002920932959310135346) (lf 1089541)) (node (lf 11745419399) (lf 9150287701274697891856) (lf 11745419399) (lf 11745419399)) (node (lf 112713566560397) (lf 1117002671636545600) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147507) (lf 8707529810309797806088) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140957195) (lf 89619862028304) (lf 909834883848290372) (lf 1140957195)) (node (lf 1378164161762451474) (lf 1116992771199516696) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 135804116164807) (lf 1117010369023246422) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227619388) (lf 6936741460621285212172) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14161240211) (lf 927848737299611694) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 864776895999770652) (lf 16711688377) (lf 16711688377)) (node (lf 1990851) (lf 882810539720867852) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 765693307493105684) (lf 3285391) (lf 3285391))) (node (node (lf 103914386186389) (lf 136352865214584) (lf 103914386186389) (lf 103914386186389)) (node (lf 680003) (lf 1080959575597416494) (lf 680003) (lf 680003)) (node (lf 1135039063399416036) (lf 945860937725395004) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522871) (lf 9002857875967457067046) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 7748515317645549535288) (lf 13221666949)) (node (lf 129205167055019) (lf 864770298930003984) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532684431) (lf 1116998268757901376) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528440393833) (lf 828737105206640648) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 918820095354028164) (lf 13423370264) (lf 8707836089169320017990) (lf 918820095354028164)) (node (lf 16443138197) (lf 117661166649368) (lf 16443138197) (lf 16443138197)) (node (lf 136903762043081) (lf 9298140911126400680014) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549869) (lf 7305739392490930634764) (lf 16980549869) (lf 16980549869))) (node (node (lf 1677910023) (lf 107214598209590) (lf 1677910023) (lf 1677910023)) (node (lf 7010609527555859234970) (lf 963882480913006620) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547845) (lf 1098983321835044876) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 7453331363877431509012) (lf 3277077) (lf 3277077))) (node (node (lf 270363) (lf 113262784577614) (lf 270363) (lf 270363)) (node (lf 918844288368394372) (lf 963880283634581558) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040943823) (lf 909835982755938374) (lf 16040943823) (lf 16040943823)) (node (lf 3522881) (lf 6936777505910978658346) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 8707836081472738623544) (lf 13356032135)) (node (lf 1351139265865924620) (lf 1135019265948090384) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 102158438020455122562727954) (lf 113263120121934) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905775325369) (lf 909801898499457032) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11745222791) (lf 878301993364799516) (lf 1062968266563846232) (lf 11745222791)) (node (lf 65424633258023) (lf 119852807913496) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794205) (lf 9150666044325327929434) (lf 1794205) (lf 1794205)) (node (lf 2105595) (lf 7748515293456293724172) (lf 2105595) (lf 2105595))) (node (node (lf 31338296188937) (lf 1116994973108994106) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953559227) (lf 9150548916650155622428) (lf 12953559227) (lf 12953559227)) (node (lf 1621357445551800420) (lf 1098983322371915796) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440927) (lf 909808495569223700) (lf 3440927) (lf 3440927))) (node (node (lf 1269911) (lf 981902379597906006) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 900825491073138746) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852679251) (lf 115461539561554) (lf 7852679251) (lf 7852679251)) (node (lf 3244363) (lf 846770195413827626) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 7231952437086679138354) (lf 1335429)) (node (lf 1368227) (lf 112159849906192) (lf 1368227) (lf 1368227)) (node (lf 129206509478091) (lf 1080966172667183162) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727597867093) (lf 6936606350433440595976) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5033517067) (lf 878297594512916496) (lf 9002956967253887303740) (lf 5033517067)) (node (lf 12953444497) (lf 112161863352344) (lf 12953444497) (lf 12953444497)) (node (lf 12544308436063486623764) (lf 963883583645859918) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980599003) (lf 6272640659568023879692) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 1134996726765027356) (lf 1204243) (lf 1204243)) (node (lf 66524816023577) (lf 7896026204447548293148) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 1062954524547579912) (lf 1892581) (lf 1892581)) (node (lf 2105597) (lf 9003074034455920082956) (lf 2105597) (lf 2105597))) (node (node (lf 14698111115) (lf 13691846819) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 109962840408110) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8389501035) (lf 860290894866645042) (lf 8389501035) (lf 8389501035)) (node (lf 3440943) (lf 8707664934791293583398) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630585349) (lf 3195235) (lf 1098976173398753330) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 900819990696345616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906480325) (lf 963882483328925760) (lf 15906480325) (lf 15906480325)) (node (lf 7986667575) (lf 8707610875103090622472) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887580933094851559428) (lf 1080953530431176720) (lf 945863680867319876) (lf 9887580933094851559428)) (node (lf 16308953267) (lf 109964048203800) (lf 16308953267) (lf 16308953267)) (node (lf 1108004270019068054) (lf 1135026966556016730) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 139105067245805) (lf 7969759128750899150860) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 15944596496403) (lf 981880387217866798) (lf 15944596496403) (lf 15944596496403)) (node (lf 32439015923739) (lf 9150449837458353291292) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 891789698409218060) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 9002812830075578630164) (lf 3211529) (lf 3211529))) (node (node (lf 12684861595) (lf 113263389466702) (lf 12684861595) (lf 12684861595)) (node (lf 1728707) (lf 900825490804703286) (lf 1728707) (lf 1728707)) (node (lf 1135039063399366860) (lf 891820491177246788) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3309881) (lf 882796793409601574) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1543577607) (lf 3195253) (lf 9002893914660080746552) (lf 1543577607)) (node (lf 1053944579064422562) (lf 112163608985616) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 130855776862350) (lf 9298122889031309770816) (lf 130855776862350) (lf 130855776862350)) (node (lf 66528306077753) (lf 7748479262460251439112) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1140973575) (lf 113262784528408) (lf 945866979402203210) (lf 1140973575)) (node (lf 16443220117) (lf 138551887888408) (lf 16443220117) (lf 16443220117)) (node (lf 67626072629275) (lf 1135024762163740756) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513900345131196) (lf 828739304229896204) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 1135019266753396764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986815079) (lf 860288693830090772) (lf 7986815079) (lf 7986815079)) (node (lf 3424537) (lf 9002857866071852417044) (lf 3424537) (lf 3424537))) (node (node (lf 221207) (lf 1080977173353726030) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 1135017069474971702) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 108864469794886) (lf 16040714415) (lf 16040714415)) (node (lf 3227973) (lf 6936804527508742930474) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13745036271621) (lf 3473789) (lf 7748515319844572790844) (lf 13745036271621)) (node (lf 11142328850567594852390) (lf 1116971880478834704) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 981902380672499858) (lf 1135020369217814606) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303956054201) (lf 8707836055084459556872) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1187857) (lf 109961632309276) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 981902372551442456) (lf 101717107957927) (lf 101717107957927)) (node (lf 1679517) (lf 630578720997998600) (lf 1679517) (lf 1679517)) (node (lf 2056439) (lf 9002893890470824935436) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252196339615170568) (lf 109964250579008) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16980091067) (lf 9150666010240467468316) (lf 16980091067) (lf 16980091067)) (node (lf 1925227) (lf 860290894061338662) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 945837292588253204) (lf 3178789) (lf 3178789))) (node (node (lf 1564823) (lf 1117012565295038554) (lf 1564823) (lf 1564823)) (node (lf 119310502125765) (lf 9150449853951027707962) (lf 119310502125765) (lf 119310502125765)) (node (lf 7718199347) (lf 118760074444888) (lf 7718199347) (lf 7718199347)) (node (lf 3490127) (lf 882798992432857130) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335431) (lf 3178841) (lf 8707709977384637136946) (lf 1335431)) (node (lf 1368103) (lf 1080943082922508304) (lf 1368103) (lf 1368103)) (node (lf 129206509461643) (lf 9150566947541339553850) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712114419) (lf 7969624018563054534664) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624254603) (lf 864780748316999696) (lf 1062952873401057340) (lf 13624254603)) (node (lf 1974417) (lf 864791188308672536) (lf 1974417) (lf 1974417)) (node (lf 103367511432038939215151126) (lf 1135020369486250062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250203) (lf 7305658327697637818380) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 837765199141748782) (lf 5570453523) (lf 5570453523)) (node (lf 1405189058732695576) (lf 900822190524940316) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1876131) (lf 860268902083624972) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 7748380189865518874644) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537050976269) (lf 113263121031246) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705568800) (lf 1135017068938100782) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788193594314408036) (lf 972882535221231672) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162419) (lf 7969822193439333613606) (lf 3162419) (lf 3162419)))) (node (node (node (lf 172037) (lf 3228009) (lf 7453331383668640809016) (lf 172037)) (node (lf 12349390984) (lf 8043600150440423374864) (lf 12349390984) (lf 12349390984)) (node (lf 1062962225558880396) (lf 1135019269169315904) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130743) (lf 765686710423339016) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321394720901) (lf 1135014318145765392) (lf 8707836088069808390212) (lf 86321394720901)) (node (lf 133603213631667) (lf 963875879145439256) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882133) (lf 963883575726997582) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105067180221) (lf 6789203536828359393292) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 46730922074117) (lf 1135002774548742190) (lf 46730922074117) (lf 46730922074117)) (node (lf 94905178124558541550600218) (lf 109961632448540) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852630117) (lf 945832893937762316) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 7453313349478921994260) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 117661435977814) (lf 103914654638221) (lf 103914654638221)) (node (lf 1459221259480481796) (lf 7896071254737473241142) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211023) (lf 945863680263340100) (lf 7584211023) (lf 7584211023)) (node (lf 3473723) (lf 9002902911963730853926) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 7969903268128231079992) (lf 9597689991)) (node (lf 499755) (lf 1117002668415320080) (lf 499755) (lf 499755)) (node (lf 22549217296) (lf 9298276011418640646208) (lf 22549217296) (lf 22549217296)) (node (lf 113643749955258445950943320) (lf 9002857859474782650376) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3154239495) (lf 119857706909720) (lf 9002983996548232970314) (lf 3154239495)) (node (lf 134152768077972) (lf 119860458373144) (lf 134152768077972) (lf 134152768077972)) (node (lf 16846119123) (lf 1117024657037197396) (lf 16846119123) (lf 16846119123)) (node (lf 1056863) (lf 7305757406889440149516) (lf 1056863) (lf 1056863))) (node (node (lf 14429905047) (lf 112162669617210) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 9150512887853136592924) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 909832138022010900) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 7969876226739257507860) (lf 3375389) (lf 3375389))) (node (node (lf 188431) (lf 1135020368882270286) (lf 188431) (lf 188431)) (node (lf 118211393167559) (lf 1117004869988712502) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211049) (lf 945866978798223434) (lf 7584211049) (lf 7584211049)) (node (lf 3162439) (lf 828755796904312874) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188963496839159812) (lf 3383707) (lf 9002893916859104002108) (lf 1188963496839159812)) (node (lf 11745452175) (lf 819740897712504856) (lf 11745452175) (lf 11745452175)) (node (lf 48933972369477) (lf 136352864600148) (lf 48933972369477) (lf 48933972369477)) (node (lf 1121531563521802424) (lf 6272559594774731063308) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1140957193) (lf 112163273539612) (lf 1140957193) (lf 1140957193)) (node (lf 100617327796375) (lf 1135026961187029016) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 860290892048072712) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 8707754992490189996044) (lf 2023615) (lf 2023615))) (node (node (lf 1946378251) (lf 927848738507571264) (lf 1946378251) (lf 1946378251)) (node (lf 139101174472861) (lf 918834391219093550) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040960235) (lf 1098969576328912934) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 8707836061681529323540) (lf 3309861) (lf 3309861))) (node (node (lf 2214830105) (lf 1117024659922944112) (lf 2214830105) (lf 2214830105)) (node (lf 118760746303684) (lf 981894682412531770) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443662515) (lf 1098997064119607384) (lf 16443662515) (lf 16443662515)) (node (lf 3260753) (lf 891806191687614506) (lf 3260753) (lf 3260753)))))))
set_option maxRecDepth 524288 in
private def p39577 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42d68ec85ea9eeb3dd4240848f09163d727bacf75091212147af4f759eea124485a4479876e11e2790d1e71f6a124479051e7891e122c78e4f1fa3ce3c7c2488fb2a3cf12242428f1ca3cb080c1ae91e38302069285bc491091242da8f0c1810a02477c2348827105221fc439875f102a06940e8849e8ed31f443b4426d834a09b40d151df830a1a4423484d8a3bb1a641a851db849e0d421e9c04907a547662e485c70a65218e4328862a3af09f412b51d59eca430424190ba88f3182423c4bf797ee2cdc1ad8b26a3a719141f284b89f873c947e184871f7547467ab9097090e41fa23cc13108f1473e1da858f0a654736025914aa2a701348a94353871e0d4a1eac42b07a9472e093847aa3930b0c016824d032a0d528e3c5650ac21c0a5fbc36106ce2fda8e2c3b7024e11e28e1c69906a5456e38a915aa3831c641d351bf876e11e28dec55900b615c403d91bb90821cee418873aa37342ac22190b2a36f036413d4355871e0d528dac38f0d320d528d9c58f0152096a8d8c53b0ae146be2ea85d10a650ef61d483bca35b1c8428451ab94ae02cc59d51a9951a02cc51051a78a760f028d2c6f70dde1a028d1c7090d5d1f6e41887da8ea320c43a847538f861d4a8d0c5210a461a928cfc5190a361a928cec0e908a9466e1c68723042a0e9a8ccc5c10716036413c484d90e221cc42651978e160e6a8cac3a90a820efa3a6c79f0e9946463919190a32705ac24781428f3f21ac3cf5191842a14228c7c0e9022946362a38543218d0bc61c482f0a31711bc3ea5189806e0efa8c3c3b300d203cc1fa5185813e108a8c1c18f0316108a8c0c5b7005a06240fd517f8f8a1e4e43f8792a2fb07b40fc81148ec321cc3b040d18d2a1a4c29940cd819a004c068517b813e109289ec0f3227945de04f8426a2cb012c8a0802ca2c71a440c2833ca2bf0e3c350915b8b8e1c0a8a1c38f0d461c0a80cc491023205127a1c53d0439201e2ae805d07b91cde03c87338ef211be4368736820f41b4083823f08de1534837851f0a32098c8af91431fb911be0838e4d006a14d410e81071c9a414401a846f20be0eb429a877f0e661f6c1df47838eee0872341c6990e0519fe34186f10cfd1cae0e580ce88df11bc28e85190e560ea41d7905120ca1534837880709ba109a395c5350f0641442a6906f100e09ac76a804d043a178428e851908de109422087790e561fec23080f70195201e21791788f07201c3ed87330efe4592397c1750e4f204c43f875488df027c76a80a9078709847ee4107878641bc29a916320e2041c2a6905122b61f6c399877f22ee08721e1d15f020f458c83885350a3e147428c8783078641442a6804920de00b40838f43007e406411d8f9f0ab645943bb877d0e4e1cbc41a846f075a15e428a446fa0be10ac23750198bde17c48328131203111be2378426820f1e0c28f851d07864144024802d0a9a41bc6cf826b1daa09a40839042a2f309ac76a5175808a043c06543c380860ea48b190710a6a0f0c0238f4322de455a1e1c0430f06458c83885350a3e147401683c322df1f6c399877f04390f0e1d4915707863d0c242812720c9041e08681c52282041c06347838f0600ec76a917522de410a8bbc54d008641428bac783008641442a6826920dd45ce06381ad037207ea8b8c34703f5211e42e88468f071e0c8b2516f80c2017c0088d9f22dd04360df810d018d45be08780c70fbf06fc0d981fa8f070074029806520b21f7c828854d20de1e0c8b6c2631fb91f7e3bf87330fb61ddc39387df0ab20eac8b190710a6a147428d83dd0782126c242847920c91e0e03290590ab2018c7cf87770e4e1e0c029822904e2147c28c8258a2d71aa430d51698ab2459e2f0856ea2c7458c2a790510086459629a821ca2c71dfc39987db0a9e414402183a9100f14d41df446f88de122426e906488df201c23751618c92057c18447eb8fd621ac3e9515f84c609ac7ee809d1da94576013801307a5456e1d491571e86008c00983bf007a3b548acc1c70295455e2a2804109220f0a8aac52f0a36454e21c83d4a2a319240af84b688df135426e9065075e17bc08d846e8e9f1df4424874ea29f079441488730ed9453602683d090cf1d644198866a29702740635149876a163c0548424a28f1a841a85145813a450e13e8258a283048c09081faa27f156c8998571225f44bc3c1513d8bae1152890c5d708b10f3e1d883ce800b00140019120a2771e1c3f3c8310fcd44e643587eaa26f0ec41ea51358e4e1f7a899c0012263156c114512f90d620ea88ec3b122391e264358788a25b1f843f6512b8e5e201a894c0050002449e2ac83daa24b10dc1ea51238ae220f6395883c8f471cbc3d147e18e561f82890c579081d1e861d883d28f0b1e1443687a0a23f21b43c2511d8a9e0f523f9c7330fe5446e4358782a233156c2b8474990a61d222dbc15902ba00b22d9c5b70a3216ca88bc15b02ae00b288ac41508a9078e0f181d90d1a0cfc35891138f7221fc437439d870a0e72888c0a104fe0972887c081010e00b2886c0b30209442e10b828904a944260c5818f084d441e0d881bd03f5441610b8523057e08da881c65d02e22b8a880c469137d43fe37a86ef031a0d4a87ed0450bc2411a87dc06700d607ea87bc04d21ed43e601a803f0076383287bc42f07a9) (ReplayFast.packedGroup 6 0x4b060aa863703ca1eb417852bf808a031a95ec05904554aee2c6825aa5731a2c358523ba47606aa95bd2ab03494ad6023808ca567055c18252b182be12e2954c7af0dd9078e12181e2a333090c8cc92a9067d4abe31b82f0a55b48d40d352ab8ece1f02954c7bb0f2948de0c0868d246e069a953c7570eb94a9629d87d0a54748d435752a18096031a94fc83d0a294a762b8929b907a1f52923d247073d4a660269124a52f011c8a2802ca52b0f7c2285293a13a3d442489078a52301241e7528f8eae4a363e4839ea517163c22a528987c6114a943c761034d4a162d585eaa50706641a95281853e16ca93fc3e308ad49f62658474a4f71be42f541a3827a068a93cc39d24ef069c93ac7670f99492e92583c0a4e701cc20146038c06192a8c0c0bf230149760c0925c831706240c5802ca4bb0d9492e527182a205e2937c18d236949b63208702a4d7180c38152698b8a09e2933c57124cb20f43bc52638d420d52930c18106ba069a910c36b2441497e0c0925d8d1a0cfa92dc58504ad49662a787a0a4af1c2c92ac39d24a71ac4928c8590f8d493e121833ea49b01341e7524b8f021f72924c39b248f476c0bc5245a22e0c2a921c6a309d1490609e8174a47f18dc91ec15509410b0634e819105820d5a91dc7630eae05d291cc7610ed948de35892358ed221ea919c1850d220cfa918ceb704d6403a917c2bd060948b63b387aca45709641ab52298b9a17aa913c54d07994896901839ca447054c0bc52218e160e7290fc56707e548760f88114a437060c34584daa4331f0c43c5217883202aa90ac4152279475e42587930f72475c13c41e38d1a1ac40f1886f0f2609e2909c13d034948461ef8457241f1bf425c520d82e61d6c417520b84064826388839ca40f16e413c5205848609e2901c74b0f9948060c181a6a3ff027c06751df8db20e7242ac7cf10a9476e3ac87cca3af076419f51d583061a2c8e4c46909b146de2e2827aa34f44ac3ec51978d1613628c9c8590d6146260a98174a2e70fd4201515b814202a422a514580be01840fd512783ca20da886c5cb08ad40662e585ea910f0f7c25c43bf8a6e0efa442c21b23911e0e2a287829107012c8b948819eea475243fc033232521f6100910c90e713fc8ef48718726476a436c037234d1a5634a915a90d7085c8eb43d5876a0f52432c38b236d21761c2919690a70ea48c448338756449a086c045021920c60209018905b08648a2439f870a0e7a13cc38b04f1104e1d6841287b30eac1ec43dd87560f72179c38905e509ee1c5827a84eb0e2c13a440f875a103a17ac38905e909de1c5827687370e141cd4399870a0e621cbc385072d1f461d483be87770ea41dd446d875e11b21edc3ab07b511ae1d7846a88e30ebc23844db89fe136a3b5c7d10ed51f3e3e887ce8f5f1f443d7479d8fa21e723c8c7d10f211d6e3e8875a83cb20cc0f2476790661d9a3fbc8330fed1f0e419882c8e9720cc3a5475990661d623c0c7c30f011d063e187408e7b1f0c39e47a78f861e9a007c831001d20064188800901320c4404485190a621423ccc8530f311e3e429878e901f2194407481790ca205a42cc87310e120a64398828901b21cc40647bb90e61eea3c6c8730f191dd643f87748e6321fc398482790fe209a409c87f10251ee643f87b88f5321fc3d4484990922162411c84910451ed642487b4830f21740c347fd90ba1ff23f7c85d0fdd1cfe42e873e904321b441047fb90da1fea3d9c86d0f651dce43587728e4b21ac392480590d62012376c8870dd920e644086ec906f2214376483591061bb23bac87d0dd9145641b85148ee720d428a4771907214520f2c77303c91dbe3b881e48ed71dd40f2475d8ede0792398c76b03c9061e3ae8186801f1cc4007472d8e5a003a394c729001d1c96392800ea3fb013c89b433b870e0cea19ec38706790cfe1c3833e89b313fc26c449f8a02127a250c501094111262818448881b0eb42064411875a1042205c3ad081547be10c91eea24b0ec489251dd871e47721e9c3b107a547061c691c0a2a70ec48a951cf8432473a8e1c38f2385472e1db91caa3070ed48c15185876a46128bbc3b522ed455e1d49156a2c70e1c8b1517b876a45ea403c3ab100d45560269154a29b0ec48a65147871e451a147c393051d095610c825484b3086412c42578432095a87bc3b521ed0f461d883d0879b0ec41e64429876a10a2211c3b5084510861da8420860f0e44183430b87220c2a186c391061911d61db847486af0e3c1ab4351871e0d421a7c38f069d08de10b823684b7086412d510b8142442a888c219222111f61db847c88ef0edc23b43f387660fca182c39106090c261c883088587086c161425d843209721fac3b307e90fc61d983f087db0ecc1f643ef87660fba212c3b50849109e1da842688f70edc23d43a7871a0e9a88ac5cb222944261da9108a3d30ecc8f451b3843246ca8b0c39122c147ee027911ca3f310dc2da475790ca1d5a8fbc201016644340ec81a0a3eb13840fd476d8eda0792790cf211e4a3f1c2468fbaa3e71eb440dc83310351eae43287aaa3e3019c0fd4fc38782216e3ed885a9e3f3c7c7e151ef84fe028412c51ed8aca19ea892c54d224947ae2d085a70a6547a6037856707e9479e10d86990d260b0a077c0ef01d600b21e0c3a90781)) (q (ReplayFast.packedGroup 6 0x4dee62d8dfd1a2236dc2ac937b0ef220f42b793ab8bb616ca9bdc3910726087401a8d030b6a018c9bd4dcb98b634446cc93ab10861e0410e8043007e372c6ad933705ae4eb66c4825f1b514eae62d8d111bfa4e3c6db85590ade316c6888d991b96152c2ed93a70da236a42d885852753097c6c453a78a9618ac29485aca74b00d49c453a38a2e14842d853a1824a0b0a9cfc15325ca219e4338174a73b160c8bd539b8a961b3c31593998a5216d29cbc54b0d9e18aa993c043264e08729cac05b00f533f668d865719f94e4e01f8169260d367632b82391b394c9e3bc883d264d4e462429358a71f010c9c6d355043945be02d816900f536666cc8dc304763454021916f10a54e2e04e825ca6eb1f6c4294d99a6ea36629c4c23b1a0536666cc93658476345a6ccd3891b3208ec6854d999b3208ec9b2538988124e129c3cdfd07220e4c2a98559046e018c68353858df60e3c380839107264e142908591046e006c12a5385871e0e4c1318257270708ec67d53759bfa4dd46db938180861f449bfc7dd26fb1e047a1537b8a4208da9bac55900b600d47a187770efe1de489a873b107a4dce419807908b615ba9b3c0790ade03dc2ed82a29b330e3c1c98d8f8b1e02a412e4d81903620da688cc5b1bfa0e3c1c883931a22145c29a85190a36153c2a6823700a6006c00e806304ba4d9c6c08e0904c636526c0c38f07220b0c1c9825d1b1e36041318d989b1f0e3c1c9825d0e0207e49ba8d8f1c02364401a857b08ae087421287771bc644e42218097081d363e1d585f1071e0e4c12e855926f244d43b993731066364c2208579084a363a9bcc77726ef00d47a153738ab20eac9b95375871e0e4c12e8dd904c636329b9d1350ee620cc2be857b088210946f353679a2e4d961318cfaa53f4a7c2b85265a4ca15ba6cfc57b0ee5344662d8d9f1a221bfc6fe81f7097a12e41c88393226e004400a804f009208dc67c8d070a4646fc687849d09063282688cd9f18b634441e683fd1a2a37f468381f90e02115c1c78391072644dc0088013005e013411b8f4319ea14843bb842504ba44e46858cfb088602446fbc57d081d344611d8d109ba72b8c6e8d37317bd367e62d8dfd0e0207e41c8839308ae367c89b8011002608dc29084249b3f316c6fe81f90e02115c6cf849b00e61bec1c781f307220e4c89b801100260054017804f009a08dc8be85210a46097416191bf26ca13a49b38df71ba203fc532846914d1367e6cf807318b637f41c7870103f20e441c99137079a00440098015005e013c026823708ae45f42908523084a097416193651ba6133c11c82df05b21b4c315537386220c5461e4df781fe110c5314dd381fe299a6cfcc5b1bfa367c6fb8dd30ab2016c1ee87e926e31e0489b802f1e85367e37f8c5b1bfa07dc25c8add02d605c46cf8ca1098a0cc46574d9f8dea1bfc3408d57195e47ec6cf536b8a724daa933c53d24ce3d0a9b7c54704394db628180e103c9283e507831314254cce08c9332a6d717c49a653698a8e38129b3c2611b1d4d966a28d1f1a6a34a469c8cf51a4a0eac08c805b012e3d0c007877e9bfb0e441c98da58ace01bc11b4d9f9b3e36946fe86571bed369632e86591c09367e6cf8da10caa36929b1c521003608da9b0c58322ed4d7e2a69136a6bb0fe41e9535b808615249acd16f07814d5e3c0821ca6ab1dfc3ed87d0a63b49d40d243d98ab20f626bdc4dd22ed35de2518d7380ca0fca691c35d06d6306a62dc38f071a316c98e8d771ae6098c1308d7b1a461b549a9c1cb07054d460e5838f071a4d3e3698382a69b19542478618a68706749a1534b8a9e454a5becb7d062a2a4a98ed33b266e4c729a4c5fd0c554d1e1c78391268b04c430482c287a301241e853438d4e0e0a9a0c04d226d4cfe18a8ac6a67310ec1e84c5b84d2097c99c4bc398b60c545e1533d8f3a1bb299dc38f07264cd299ccd7b1ae64cde1c7839324b54cd604e8254a667050c3a78f42a663153421b83cca65f156402d83dca65b153c1e9532b807e050c994c74f04394c9e2ac91b0a64b0e4c1c682a2a647128c8e2446d8bee047c23653218a9e4c7e1fe83d2a63b35ec1358d22a63747cc25053198bfa472a97cc4c325f14c5e1c3868d0ee94c563d487c4a4d7010c01f8f2a8c0f181c93553138d1a1ac2988c21323594c3e0f784e8a61b18cc0a984a0a617028c04c843ea61300d42a3930780f61ccc10e530587ae100a981c71d0cf94c0607180e500594bfe43e9203a4060e7a97ec1810d1a0cf297dc2130a11497e1b6824324bd4be60a98633093d4bde3d587bca5eb1eec41c52f3854a4bc630682e0a46f0d9491b52efa22e00b415a8308a2cb027410c9164a5db0c540a8863505e54bae97590730cb243d2975c6550cba41d2974c59b0d694b9e0af84baa5cb18cc331418983120732971c12f025607ea970d14125bf011c0a552dd82a2054c5ed52db831a0dd40e652d98d16468a96bc38f031a07ea93fc0f10b9649fa96ac18d06a94b4e52f8c8f08b631d2968c22d051d4a2e12c85cf25154b3e2eb80f308ad485e0769216a55f055495752cd86b6090c91952cb867e0e74964c7bb0f8d4b1e04e926ea53b4a743e8526f8b0a09623c7d17f04f11e2e1bc926e8dbb090c1ad826f0f161e3c3c987cb04f21b741ce52c5831a470a961c6912331) (q (ReplayFast.packedGroup 6 0x44009802f1c0a122428c853504d6046c017801304ce0984851901504b60cd41a090391a7b17dc69e82b0a65343d4973c26b1e293816702911f9f0609ac7484e059c0a3cd6717826b1c19381628c85350a2e381479a826b1f0e3dc42f79377084e10943bb877f09aa110489a88050e7636b47b483f3093611c407f800900f13cd61d7809104d63e1c2f793770eee1e7c88f850f0afa3cc49738f35023e0ac4392833500b2097413e8f22a5cf4ddc3bc883d1f0e15c432b8f47058a099c7aa52798e2e1b5a88fd3770eee44e42f78091075e1dcc2ac8f6907e211042074e0984fa0962702c5191d263d0c3bb911b04c639fc12c827104fa39f46d8c55b00b208a26c9c0911b2536b62ac805b07b5364e2bc840e99fb156467e4d6f8d321b5a6b4c55b2579358e2ac85709abf126c32684d29aaf1d4c0a14d558c521b5a6a9c64925cd353e1f683f500ca101a6a0c03b006a386269ecd03043934be88f877890632124158883106ca186a695c5491a53010c10e43bf87364e443314145877e05141134d1f8a8e17c410e82af1a071e7c3bb42279a5e4cec6c481cb071e0e341c186d504c6371a0a2c3bf1a06316c1c880430a92354c6948d1f0232089c69281451a560b9c10e877722361e7c15785110bda17dc1158d3d00a6016402e8cf51a6a353c6a0848d02da2a9a6a7c38f07260fec25183f3237e1484011825c828b05142488d4e828b05146a7c2d31a9d05166818d290232152402185f1028a0872113c22726b5092691087310f89089e08c85490086121c24684911a7a35046a785fd044e0b4c695422798b60b9c10e877722361e7c89c82af0556144c288822704560924029805900ba33d469a83fb09460fbc23a844109aa13742098d389aa70e3c1c6935b1aa635542488d931b35354e9ad8d531aae35a424893511c09355e62d855b1b62072c6d68d571abe0b4c6b74d5f8a92010c1d485f1090a08746b187770ee615dc2be8d7b1abd36b662d855b0a92010c173821d0eee446c3cf822b00120abc2f88dac9b6312440e58dad871e0e341c186d31b5936be10192789b5b0e341c783830daa098c7044d978552089a6cac2030e2249e26a9d33b071e0e346a984911b2a364e0e5934e828b0e3c1c6877f0efa1d4442481452686186a6c6c5491b2533fe9948144877f340c9d48da91a5a33fc6da80430a9208743bf87db07520efc6d84d59a6da20da67fcd59008615246cb8119043a1ddc3bf87db1b1a33fc11e82d89b1b36346c383a918b6016439280971b5a160c1e084871af636ba9d4d3a9276d4eee047825ca76f097c1348d25266e35229d4d38d04d2371c6c693a8a76305ac03d53af801a0ac29d6c5830b694e36021854927194e662a480430fa14e463e788689af710cc6bd47a785621dc63d38770a7171c3c9c4c66310d21f3c1cf53858e1e0e7a7e1cfc30c354d66025924b824e052a6f7c5191b8714a43154d9986ca2fca681cd991b86492c6818d69268e37bc243804326b14e0e00a802301954e06022808d26cf006c0655365802a008c0675361862a0c5c5de4dc39a06370a8b5c4890bde45aa925cd031b86010c167934722b234f49c88d4ea2b304946fe4a9186260c5c548512d8a364e626fec04b22b1376662d821f047d340e9c08d029b77195c30c4db7843e01cc11f4d938086492c7a14d5b886a4d82681cd2f1a063d0c01f8d5b26760b2c9d64d039a5e1de441e8d931a06316c2ad856f0bb60e4c1c6810f0545364e3bc883d0efe1cec62d855b07260e3402c803526cd36361c783930b0a4e2a67ec05b276d316e6db8cfd18b6372c6c68dbb04c209ac21b8d929b7736ec0398c5b1b9644b467e8dfd1a6a34949d882631a9210b469c8443012e4eba6c6d12d1b6e36ec62d8dcb271214f467e8dfd0e021bd41c9838d087610bc2f582a301ee37641318d8d0ab2016c2f08de780f246ec2b74dd9a25a316c6fe8dd926f2379c2ac805b088644d41ed4dbb99fa316c9c193bd087610bc9c293649b6f316c6db8dbb27764e0e62d8dcb04c24e0a6ddcdb718b6372c9df912d0a7a36ec42953bf9a5e09846c453b98ed6207497c53b38cba15c26dbd3891b6e44b429e87d11b771f743c093891e8644b26dbcc5b1b9644b467e8dfd1b6e36241318dc7086a36ec7a180970afa110c9d98776a713316c021803b006a4ef49dc9388a77b316c9ddc23b19e94ee667e8c5b087608ec01a803b008644b467e8c5b1bfa340c67a8d071a2e10bc0028d0aa76f110c1ed512d99fa4edc896843d1c0144b662d826322594ede6a28c5b04c244b66e58d90800b110c002912d22514ed62ac856ea76744e420753b199ea016c69a53af8afa20cc9d5d12d081d4dce02d855926e533e601f803519f14e962fe91bea72b0714067538f976e0c5461753878a5209729bdc0370782462c03c53638a4216d26e5c38f07220e4c6cec25726c60952688c73b272933f66888cfd1b3314f42a48dc299fb344467e938f1b851d763d5875c99fb316c6888d990dea1bfc67e864d066219ec2a5862526f6010c10e8779107a4eac2ba4cfd98b634446e58d9d008608743bf87db10a63664021821d0ef220f41c88393270e33f403182370a2e14842b785db0b6133f63068dfd1a0e4c9c11c8cfc9b3b316c6888d9d274a08726cec779107a316c6fe8d111b6e15642b88d9d18b5) (ReplayFast.packedGroup 6 0x1762a9cc4d125f554de2bf85aeaa6b06341ba82b306a554ce10b821b060d54c62c49404a92b52540ba552f898a4be424b880d102954b643786aeaa5714048ea868b2a5320a441c55278e0206c40a4930103f5549697e836503024adaa91c57f0b6150962e99424aa430aec1a9551f8e0e185c331551d9ef211fc7b1551b8e0254668a0814aaa2f0cc430f9302aa2b06641c154eda9da1b5aa88c323045a5442a89c04b0295544615b8306aa1f1bcc37e83310c3e19ea0aec4b7096605741f8550d876e0ecc259550b84360edc3048532aa1306d40675507856e0c22a82c691030a1362334c5b70971199633486db0cc9540e0088236aa03063c23d54ff86be1a34a7ec6170d5d53ee07a81faa98f12e4a6384b2a9f3028412c54f7a37e13a2a7ac68b03061abc91ad235034953ce0a99248a9e31eec3b6530580e64c12a77c11b19fd53b63ab83590f920e6aa75c13d035151c61989470a9d30c8ca6d54e78f72497aa72c8670cc5538e1a08256a9c3008c00e80f4a9bf21bc98954dd899646b2a6dc2b322c153660af830ca9af055424f54d18de61bf4a684329865219ea997c05b265e5006a008078a9ab11a424f54d3991e131463e4bed862e0c445f654d189a219e2a67c72702f1533631b84a0a9970c8c17154c989964ac2a63c15908f5531615993d2a98707bc18654c182a20bc2a5fc0790e5311bc39454bd8c661282a5dd1e908050bce3d582f2a973156493351bb80b646ec9da54b785be0ae41c154b5a2820582a59c34b03f54a9e9538174a96304b40fd54af81d2026c04f942d0956114aa56c83b22364f1aa55d3c7295334bc10e54a782be0c2aa52c4cd0d01528e00e808ca94300d401d8e22a78f15749e3549f83d212e2a4ec1e90a11526e101836b10b9526641487c6a92f4b8c23d4d5583064ab495c4d038be2340a0d5c34105bd06a60d481cf035505ee37c86f31aa905de0bd81d102ed52560eb81a490ff046443f54939592308c18b8c6aa9230d041c14bd3985a2f4c1888ad2a91f0644887548d8e1e49261039248a8ef026ca3b548b80920232a44cca50b3632a2a43c59b187d52162cd8c6ca90706641ab5481a7220e6aa3fc05928c951f62ad8db1225f44bc2b754738e1e081ca3944ab80da12ac1f9547b8e6a01e2a3cc63502a2449a9f1c01127c551de0d980c6a8eb130c911545f8026517aa39d2ed262a0e6aa38c6f30dfa189c33d546f839603328ddd1bb00f151b632b90f2a8d7008c063523b83fe48eaa34c22d0615519e16381cca8cb00dc03c918ba316214aa31c18d06a545ee219917aa8c31f6ca21544f813a032a3d4c7a9289d517e00d808ca8bb0d5496a8195019d501e02c8db1280e01e2a2dc0450195516610581cca8af01941f854558be204641585453a79e1f42a28c775289f217c331544d814a096294ec53b25394bfe10492fea73f130c9cf52c18a024b026ddc5391b7550be104942ea66700fc99953278a764c9a974c70925d1512e08792bea817152ca054683871e1a0a9e6c55b279945a629b9168a6db0e2c9b6543182b650c2a24c367241535060218d40a5fb0d9497e522184064882438c6a110e121b61d4886ca88f511ca24897106ba245aa24c35f06d623c2a23c95913260d944795445831a0d5aa21c53b10a55106026842f23fd50fe26e8426a87b106407684529a5314ec69452b18c924ac2178c63505e150ee03683eea873161c214543789e611eaa1ac55f07e150ce03481faa86308cc185444981c21714224542f872e45fc432542d81d207eaa15c20702e950a610b83b30ace034246ec8db11ba14caa13c2030412081c50554258b9e14caa11c5ff0c55139605384e5084d508604e825aa83f1c4c33c541d841a0e9a930c20324c1506e2218c9aa83317c41574cff807e33faa0bc1c52399505639e8078a8270d0418454118a961614a05540f8fce1dfa8b7c03322dd5036932821ca8171b442d75409807e08729e4c79f0ee60ac42bb93c8a80f446c39a5405813a0962a01c5851059500639e87e8a60f00d402c9306a67315340269338a7ff01343d053fd907615b26cfc5371b3d4fee14f85aea7f3008c009814aa7ef0a8c11c828ea7eb047c15853f388864fb28b3c53722cd4fc62ad856ea247161412d47398e7202da42bd12310ad4fbe2c285ae8e731ce403c53ed80ba15741ed4d938e5a1fbc6c953638a2e4d8a9f5c43727d315348fe53e787420e0a6abcd570fb94f96054858f08514f8e00d80c6a7c3494435653df86120c2c15b82350a65208607092688f1f20843ea473f81c217143c747398e7e1ce29eec71107314f6e92886ae9063049c23b47538be204641e087d30fba1f643cf875310614f662c18420a7af01941f753d58d4606641aa52558e161a2c92a521f80de487a9e9c37723851d3638d86808d071c543414143823217c40a1874d05614f461dd93cfa53615ba9e6c53b27654f2e97191bea43b079c90e534d8a724d329e4c33504b54f1e02e8228a78b0984720480990121e929e1c71b0cf24f0637e85eaa77b13448d653b78caa131a9d4c5850b694d462c285b0a69f09f493753438b061092702c7210bd534f62c7842687970134024804f0a9e15341e583c918c60044009802f1c0a12249a18f17091214d428c811b04c609a475e8eeb04b60cd41a08d3d1d91340e68182b0a687)))) (q (q (ReplayFast.packedGroup 6 0x4bd2ac7d4972ade1be437986d702f618849a594252b42100aaacc3172b61525e00b8025019d0bc6178923aa61b090c410523b84260452642d5932b2a31fc2608c8497ef329c5718b5517be303c5d4813d0622090c79342f1852654c408880ad053e0a6c0d186f30dfa13e497d84d3097a13b4ab795590da618a4310949705e250d425d8d53029a07bc8da8bf7185e309c5f78ab716562edc1b0813d24752fdeae395e10e2256fcae38bf7261a0e7c189836716214c363e287b906ce4c32178c5cf05e2563aaacc4f92ade1bcc27692fb097a134c05686f90dfa1b5c1ac83772b1e5524a1a94970976354c0a695e3176e30bc55b8b2b2ab248ee18a923aabc71be437986d706ee0d64ae395bfa92656faa4bc701292d57866478c7d168a2f7456955bf872e1f343e287672b7e1ee4387930d1b5e49840c18bfeab1f1c042e785d322ee52bc22980cf09560054ac755cd827a05caaa9c54928fd4c6e37c86fd2aa548b6388839e978b0c4c18b8aa2977f081c0b94a8b824a052a53fc24304ed1eb637986fd066257523acc217047d068e27a81a285e30ddcaa082f104365092178c377057655020d1c4f9034615fc14f85b10c520a4cac682130eb2463c36a8a8a834715fc14f85b1052656340d182f10eb3044c149829f2b1a03a431486d52b990bc611f95890022006c06781d18426463a0d1c2f1053e0a4c14d857f06620c8c11e81a314fe13ec2d841a389ea0c3c2bf85b12b1a03a4314851b0de6084c97d918f097a1b5427680ad280a45dcab6845305c20f5c15295ad236a05f491684cb03462b145e28c5502a218dc0e841a383462a7c55f863502aa074698d92ae8347068c0e881ff161e2cc431a931b2981068e3ac8b0f177a2efc0d1863302a6128440b87628eb318d40a894c10f5a206c3ac84a102ea312409e8b30a45b30bc55b8bb7165648b461355df83fe068a916d4c103fe48b40d14a7f870218a4149829f2b1a03a428d820b064608f48c79405038e1e2c53f55dd90a21792aedc43d0229576638885e4abaf1bcc37e95d58c4a19eaae9c55b24cd5746312867cab9f1c442f288552411572e925860aab9302ec0609116a7bf0c8ca9993deaa834774aa091c2ab0b07a40fa8114a61b2d0c58f92cd16092c662458d8c95170c8ca65823f05b6012c17f9585019d29fead682e085e30a7c149857f0df21bcc10984f50b62146cac694710c5203a497d84f9097a1b5427695cd231e02b4a0291772ada572422982e105c6532c26583d7054a56b4187835502fa0bc4ae18a8b19720e5c38887c91b5e1eac53f4a8bab86572c388839f0f921eac1b38a7f96324abc5b742f18e1e0bc41cf95cf0f9236bc98642f183a2081c1018a7f151618d498d82f0ab9f1c3c1cf87c906ce4c363d5930d14fe2a2c0aa82f0a61b1eac40b94c1261a2c5aae6c23d010e546c17155c985260a7c2bf85b12b1a03a4a3885170e0202b48bb956d08a60b8417194cb09560a94187942d02fa5724ae195cd072e1f343b381a7168d57361b38b46ab970d9c5bb55c98e1e571c1cf87c90f56572c6d795c8ab971c3c1cf87c90f560d9cae4ca8329822c42ae3c20704062a0a91ac68d030248d435855c596320c4454655adab5a0b0aae1c20704062a32ae0c2c305c156fe3b38b55183e069aadec05d04555586ab0925cab77474c29955b987be12ea513c20703fe289aadbc8590d55566ead6802ca3e31c04acd91f1046d55c6098847aa93f0accab8835294f7527c2844a41808a0232507ca41141e0c5c18a8a349483294c5108311148128be5298a21145e29ecaa38a76ab6b083c28453f58be24fd2ad9c36b1aa956c6540831314fd56be01d8e8ea8cf0634a338352ab5b1c04ad5c1292961523e0ca948eab531c441cd4f5f808600fc7af55a78a4e14b42ec55a58e1e0e6aacfc3b32b3d568e1af8b1eab43157c1fa559f876a54ec5f6c0e908a52b0e81f941b207901c60728070955b2ab41898ac297872fb45e1559d8a864e4aacdc06b2b1156666168c8f062e2b4aacbd43125dd565626284c318f1564e5668acf097e2b52ac6c5172b19564600f801b002208cc88b807097eb317459a836517e9563e0cd942c979f054c0a88bce8cd35434334558d8a32176260fc1830302307aac5c54128c954ee292953aab131c0437c86f32af1561e2c38424ab0b1c04ac1c09b013207eaac0c04d018d55fe38094ed29f245c2034c06907e155f62c48258aaf702940fd5579a38e08daabbc1ad019d478631991e0aaeb14c423d557385664f4cab8c1ef061155be008801b019d55b6025956b819e008c0a555698576520aaabc3152aad559e10c821b130e520c4ac55658e1e558e18b955aaabf0c5caaf554baa961d52ab0d1132625557e2629546a9db162412b4bdd862e04f4a768bdcaabb206c3e6555b86ce525609e949490cf219c3335559984e04f459555578e0e07fc262813d0c2e5512aaac1ff2481518e1ba82bb28c5554e310860aaaa3353c1ff554fa722547aaa6c17d06ad552e0c18730aa93148c29485d8a92b07fca4a839aa9db081c38786f90de60544aa2942b0c1a53b2aa3c13d040e0dac42e94958f921f343ab8767292955160a8863529c9550e0f484b6a5070aec941544d86a251341a95541832a0962a9fc1510c6a3562a9ec7010df21bcc37e953306164bbc8e3953b8a56) (q (ReplayFast.packedGroup 6 0x595634586aaaca70824b28c3690739593e0a3814901dd46de07091b68e4f04f426081750e4e127ab26c1a50ec21f1c1cb564b8c7618e429956498b822192a10c5852841591e38f832f2c75187638d91eb0c72187433d5065a0ca41c42429050ac8b18cc2618666ac8718f4b20c3df110e58fe0fa8456ac7b054c319870f073e1f243ab881710c650ac97c84890cc552f60a984c3297958a615180f30bae58a2b1dc37b2839476e8ed922cac730f7c96756378daa5162b1ac025084d507e30e941e80ff18f425c407d80fe000403e563386ea4b520aec5170a360574a63847b003a0fc2b18c5630e0558be2df85c1172958b62a687a0ac57085c1475629a27a589e8d9828eac4b166c5ee562384120e72b10d3db07394cf6281838b0b8a4cf413d474f807e08743a78140a44b082491281049b87152c6e185aeac3f17f423a561d8b821dd2af7d5ef2189586e34681d2ac33145c29085aeac2f08041b680b31aa9585602783ceac27162c210561186fa4b2e196919a83a70d6c12187110b82584413c81d303b24b2ab08c7950f261eec3e2833f039e4822b05c71d0a1155a61d9960aa2d70d7c5bc453f8a7e45aa9acc1c726b1546e34c951a944f081451355078c86541aa88c6432a21530618a94c0aa731a74ab452838d464a0aa53c71d2a71518e34e9462a58b1924a53437986f24b12b07c2d90da20b7ab06c6d50d9e0b8ab05c55f0a655826af585e12c09581e0e3956ca5eb580497a51ff886647fa758c26b04c63ac2b00c2692c01581613582631d71580e9e28f12ac0309ac1318eaeabff4e3483c543580ca50d2afec8811eea123423f8f7aabf73b9c1308feeabf3012489255f78a9a0f4a0bcc17923b60e5aafac55f0896515a75ad5e904ce097c75a84851d7957ce2448eeeabe330d41b38b4cabdf43ac2438f84abd3097c1338eb0a40b4814af455ed8a7a016c39b55eb9db209847f0552784d6549aaf4d00f04c23c3aaf3c14b05bd578e07381149bef025c6fb55e184ce097c74b55c59dca09847f64e1184be3842ad8c54d2a453d0679d8f49090a3d02ad6c2e315160b6a17bc2e305ee0b82ad3c53d21e933fe2438cfeab3f14f42a185492185566e92582de9ceb39d4248848720d539d682b8489209d38b673a8e2b1c5a12147184e75ab3612442438e74ab3739a42448e60ab131fac20755878c52561a0bdc6f90de61b5c0bd95878c424762178c35d05e155c66318c6b1676308c564870f2ab554f62e7917717d9549e1318e10954b0c4c55253c584c240429bfd3c51c4548c602c8736a40b098c91851e180b243f2145c28b2af943f62a18737806a1cdc10e4f2d9ff2097c83e4cb384be426a5eecbdd217e431c24090b897bb2f7423f848b21d92f76879848521c92eee10d959a976b016c02c8fbc974b1824ab841a389ea068a5c2c03f1c552e062a1821c96ff0b6436982de96ef397484f907d006e4dfca214b5184c638e2593c2631fb12c5e6318ac9098a31aa561c6290aa11eb65618b2b06c22fba0d1c7ad03452b0e1b3835b163d0bc60c08dae83470a7c149959f053e0a4c17881f103d607d407481092b4e068c1c081cd028e549a0d1c2f103e207d407180e501d2042c08490fd0df20a4cabe951b053e561c069829b03461bcc97d84cb09da12f45618c3d165a30d455c8bf1187230dc09e836123c12c2e18a8bba958712f4aa484752b4256342dc86fd080647f4585823f043e562418482a515860d6458b8b510f8a482c5934b518f261ee413d8b8522c62e92593cca5196630345708ba7195a04f412184691e592b0e58b836725ea563c2f08ae119720c5c5614b17870a2d2c5908b51150a2d3caf18503030a081c0a994f0961b04f49cf4b0b861e0c8c5858359162e1c441cc87cd0f8a1ee4af182030ece2c340c091e5164e328c09e8ade964f0e1427f92cd03ca2a5c0a88b7e961b301caad8ab496171be437985b90dae183458b871116160d9c90587c90f8a218c3dc8b0d2b892c2e585835b16412c5e6528b5315c22f7465c4b0d8cc64b9431a8beb17024b345da4b0b96161c441cc87c90f8a218c3c98b17161a48145934b178cc64b9431a8b1696172c2c5bb551b86ee0d5287ed43505260a7caa4829b03461bcc37e92fb09da12f426984bb2ae211ec9e980151846571c87e953d2b625784af39208a1fb571c18783232bc2579c9164bf7a13609ac77242f185e2044c0458087047608f4149829b03461bcc37e84f925f6546c26984ed294e43f4ad68359184653b45fb870f178a0e64af3c7c50f722fec5c992cd18cd57961359072abc72c845a892cd160d56fe0c1818117fd56b637c86f30dae0b6431095aca1fb1bf4178823d0476068c04586f325f6134ca5384bd09f20a7c14d86f906ee1b5c30690fd187a30d45968ab918762ee4386813d03fe0c54aa250fdab6256fcae28bc521fa5782ae2ccb915c6329c5ef87110622556aadfd55921fa2d4aad8c36716755566aac95c4ab2b1efc3cc8820ab271784ac7c26b1dcd4bd677482611fe147d6380815f23ea354a178c2f1053e0a4c0d186f304264bec26584f9022a55bc276949716e64bd298dc36117e14bd6ac786d325ea5634ad0915308054bd62e7917708a60fdc2a8942526360b1415b9589047d2dce3808b6da5c611da585c70f070a2dcc5858b6d164a13fc34892cd0c66) (ReplayFast.packedGroup 6 0x1172209c81f0992140c27f85012d5e15dc290857f0b0616146de8d8b012e104c3f687e10ff60f646dc8463041e13e427785b31bba53749de8ce90c2e339a231c503019a55bc07b919d08c60fd42ed84cb2d6716ccb58c71725f55abe28184ff0a0216c42da872109f2033497d84cb09da331c6ad96ab8b9646725ffcdc9103e5aac6988bff0b6216d4b56c4f9053e03325ffc50309fe15dc29085810afe160c2c28dbd1b16025c20987ed0fc20f646dc96ad09de58cc6398bff227a090c5cc56ad819a55bc8ce83f0ad57207c28184ff2d5615fc2c18c6118ce467427791aaad5713fc2da8d7989da319a679c10f270104ae0328cf31aee128c29193d708ea46fc0c9801502560234109942c9a8f14e4b4d4b5f807e3d0a40fcd790992351c40f8b5ead53072ca20481f9baa207ab53c5032d125a9622e96438ff61fb26eac5e10a0611746bec80319371e049bb4b5f9a8e13246bc8d7d087235e42a684c91a8e375464d8655097a35f440f80ad0a06077436f872123224c442f595b50dfa1be42e5946f0cf21b5c6688b5f188e1aa46d754d18e3617aa656c63d0cf1326e6a384c91af235f421c8d470992195425e8d79103e17842a685030a0236ac6568c9b19725344b214dd58a9a35f440f85e12d4a344cb53850308ba36ac3fc83f9226a0f646ea56a78a0610bc22e8de10ff244e4b4456a5903e35f421c804d2d4a0ff41e756a58bc20134b5283d91a120fdc1e756a58a065a8e3f196a18ffa1172b4fc801108215d2b4ec03504395a6621c924cad2f00740a5481f8a9a35f440f8dfb009a10e41e783fd07ee34646ed9681ad2e4dda40fd681103e209489a878107b2376c21c924d07f24ddc68c5681a76e12042478df32beb4d646b653fd8a020ff41fb8d191bb600d499753b78a024eda6d5c5032d0135f62a6851b0a6a145c6be8d4b0bc236ac00a8049079633dc69f91bf26ee1ddc3bc9135107a0f642ba8d370caa128c6a14dab9a96178428184ff1b560f3c22e87f9100644d489c878107b25a249bb8d371a7633dca2b95f5082a38146444dab9b5633dc01a8b810eee1de489a883d07b215d469b865507ee350a6d5c3f907fa34dc6a1855907b2195489a93fc9afb153429a826b0a0636ac3bf8779100220f422f80ff1a3208f411d8da31afa195c88c4e03889a01a26d5c03b1e85351e6bc8dab1a8d36ce1fc83ce9a8f15346a3826b1c0536ae6bc84391af2153470184c91b5613fc0e584f91b661aa42778cb69b5735e4026854d1c06140c27f80cf011e027c6f2857908261fb43fd969908bd35ee1fd92b49af34e3426485190a6a15446bd8dab2d3e34c421e969d09f2097c0668d8b01ee043c4168d05246235e2b4fcd7b04ce36aab4ecdc50a3214d421e825f0b66362c2ed809d258e20b48ba82711af251f46824d7b8daa140cb4e8dbd086216cc2ed845d0ff220146bd8d3104c2362c8a4829522b535ee28c8d7aad3b1b5428c85350a0613fcb4e8e0708161034698857d011e10f46c5825928de0a642d9569d8daa140c3fa87ed0f021fec22e85db0b6610f4698969b807608726bfc5e11b8935ee6bd8d7f1b7d5a6607b80ccad2f503c1ec5695ad1a132c631569387b236e2b48c4352d1f027c065568b8a065a2ab46c50119415a0e3f191350fde1f4c20680030fa11e3e280848b0caa0eec3c784c6acef12146ff566fa6b235828d3c4cb232134066808d0d0daa382e21885b29c0f140c27f96769bff34fc6908d372646350a6fec5f1055937ae2488ddd8a0613fc2808c7b1982334c1ef84cb07fd373624283c1234e11aa6d3cd4b1bd235ec6f9446b89fe14042f7846a8a7f071c0e58d5d0a7e36aa6bfc5ef09fe14042388117023637f46ae4d71813e00b26a8c09d0059347614f80ca8fcb03fcb3744c99c0e354468e8d7f1b4e4e346e68deb1ae2140470583fd07f237fc6ee816d0cba0f6426488230fc9382e9c68dcd1aa234740248deb1ae2140cb168e0b0bc214dc22e88030f0250226a8ce071afe369c6f58d7102d24e346e6968310061cf43c0807d01fe354494c8e0b0a6e5022b42c099013e11526bfcd7f2d095a2628184ff0af2102ab42ce07047a3474b41d38d1b9a140c22e845f0bc203fcb414d7fad0a08e46bf56859c0e1fe489a83d91bba200442088030e7a37ac6b8823d1a3a00cc9c68dcd00b2156c03c807b22ce03fc0b58e0b1aa237fc1fb933887b3140c28083d898f3128c63c5677812210326f5ce07271a3734b3b8deb2d0a1fe428196891c165a2e2f0845cad134e346e696771bd65a143fc850309fe14042a692991aa2117c04880ff081a34743f6935d0fc20f646ee568788760332b42c50309fe44e4205840d0af20244b41ce0b25323542b3bd38d1b9a013c9f58e0b04d659dc6a855bb87620f14add568198d259fe630967d8e424062b3dc7fd107d59e63eb845eacbf140cb2f5677838e47fab3ac5f7055d59ce32e8574ace315e4208566f806201e28adc5cb22b649ba6c7d4ed1b1e1152b36c3910c7e1c0a69ec0a91a7959960379664acd718f433d5669802e00940655667a1f608dab32c56707e1598e32284b8a5770d2495d52b783024adc92e46018c0a180438156618c821c0c30284baacbf4e643eb845cacbb07fc1008a16a227444c19f565b88ca1f5e3fe87d6acb317ec2fc8702acaf08041b680b3034d))) (q (ReplayFast.packedGroup 6 0x140427f8d3f1a8f13246a1871d19ce185c6694d43a322140427f8c532b6a2dac1b58d430ec21f1c9104d4389fe140457b81dd03aa484c6694d3f881a34fc8c8812b0992140c27f81dd03aa01fc1ef84af188a33046a18d3b199e582c981820f15d60c3c5ae813d06d659326a1c4ff0a0634fc264812b081a01fc1ef8bff89ea326203fd1910a0613fc6a181e903d6083c25c807f0dfa115c6608c45199a2bac5ae813d098a2ffa6a1d60b0a121bc43798717097258fc69d4d3f89fe319c6ae840d1a8634fc40f850903da0edc28184ff0a02320c63989a50c7a351ca8b94249abb13d426484ff0a7d351e1db860108ae115423a847b07d2105c01485329a8713d426484ff0e3a14fa69fc40d099213fc0f5960b0a121c5c29f4d3b8a0613fc1ec8cc09a6f13fc6334d3189163712690c4170a65208e6f884850912208a68cc45108a61bf4686c1f5097534160cc9242881b10342688d0d09d63414689c50118c9343620684d11a0a1e3a206cd05097a04ac26484ff0a023434673840d15ee185c67484f90e2e2dac09e8867061e0c5c629821506fa0e9a686cd051a13132428084ed09d632bc65886171941341626484cb099a341427a84ff09d614fa1ecc50309fe0f62682c4cb1a0a13fc6bc4d058996341426684c918d6185c6364d05899633de27f8c7b0d3f13ac631469b8d361a7c2994c798b9611525ffc31710cf1ba40ea81e10dbe219a412c0e908ad208e6e28d6b0fff013c3d047f58c0211d23f8c4ff0a0232aa3f0d1412a251e3e27f8501190514fe63d8c8d08e3185c645446b802e00a40a5446381fe1cda205cc9f0c2e32721eccccd0c2e333a095c78f07b2118c264812b082613fc28087e11a621fb46de968b0ff21ffc4028849081636fc2f7846b08e214fc24481172a2635723f6c5e12d4d1f86135812a8f1f0f64095881f26ba454c1358dd519ed13c638b85ea87b304ac20985e10a060f643c78db887b304ac2f08463103e140c98f845d0ff244d41ec8dd51a11118e09584130bc2207c28184632d4e13c43c7d6a307b113c66dc8dcf08560f541e684c780921012231c4c90256178429c850308c61954b4f845c88c704ac2098dc1103e4d746ea8d1288271784b2f440b894613fc280843309ba32aa095c4c90a72104c231812b1b921e3c6fd84c7092212146b68df309e2128c6ed83d9226a102c3e98de90fa200f46c544f1824e11dc26e9359087d131e29c8dc90f1e37ec1dd87d3226a20141ec846b1bb637cc25184eb081b13fc2808cd28257104c21e812a8817140c27f96828257208c2318413099214e428184ff1a3204ac20584c71a6e0f643f191350fde1f4c3e88003007a103469d44c7899214e424284c7092212f428183d7094613c42ed845d0ff61f543e88853007a35da278c4c90a7212142638491103e1f843f58d211bfe049c294847709e216ba3f0c4c90922207c5ff8d610b5e049c2788476898f34fc3f58dde881734c46de8e071a1a1fd2095c4631a32208c264840b1a6236f470387f10fda44ac3f087fb08d6131c6df8d0502565a4a205c4631a32208c2648539103e140c27f83bb0fa61f5489a9139100a1fec1ec846b08ba176c69b88251a76102c2bb8ddd09da16ba412c3bb0faa1fec3e991390a021fac4128ddf07f631e269bcd370fd6373a68cc431082534363c08d46998f4d5c3f4412b87f604aa411c4630826132421e84310a72331c3c78d311b7a381c3f887ed10461fec9db84c7091e12046828d5d1b7e011c27b924a998f37046a187eb1bc120962638e071a19131e28184c68ffb331c2658c7288c7104c40f8503086e10e42158d4b1bd2381c3f687e10ff60f6422f8ddb01fe4d7468c44138826118c40f8049226d118e20984630ffa209491384c90dca13fc0ea85011b4e32ac8c88c3709de13b45a78cb106d6495a6d3c50309fe0f7c64a8c9909da327c30b8c9d0e3a32b2680c5830a6520963fe881f080a0f323fec81f244e4a6498f83f70ffa33dcb408d368ffb207c98f85030ffa0f64412937701fe1dfc400845e8ffb140c3f487e30f021ff43f7826726ee117470385db1a0120961e683f71a11131e07f845e88c7104c40f84c90a0247f46b684631bf6195424784c726e22092231c3cd22a64c7c9fe8d4b01fe3462209c4c90a7213fc280841308c6369c01e878f0fd637343e88dfb1bd237cc3e9913507b213746ed84a31955369e2098463099214e46d380431b99369e6a585391be61e3c6fd9695092257d26c5c4091be6369c26e8529239637ac6b647eb807a381c3f587d097ff122c248848517fd34762f3870288c7207c26485030a02118c68e845f08ba03dc2ed85b12a4615dc294858309f203346c580b323562d2c94a8b4e9b1714e43c7850309fe34ec20587ed22721f843e983d922ae59dc1dd4d1d8a721e3c28184ff0ff21fec89a91390faa0f643e8885322ae0eec0178003007a12142068bff0b62362c68e8d779aee34fa68ec09f1a3935de6ff8d3719ee148c6a183fb1aed362e69d966f1bbd2ffe29485831bbe373c6f093231ac1118e26485390f1e207c28184ff0b6a16cc2bb85290b06176c22e87f90ff644d489c87d507b2102c8ab83bb1b9e37846b084852646377a209cdc917fe104c698846310061e04b574463903e118c1308d8a88c7140c23156af9a8e1322231d3510bb6) (q (ReplayFast.packedGroup 6 0x17f437986f1110e0f7c8a8807f0c1a1ba437284ff0dbe31ec6458c89191a2f445688315098a198c6fc88610bc256da4d2c3f70a7d207e4d28b4e8fe313ac095807f0d8a1c8c3f884ef2d1a14046b38cb08fe304ac03f86c50bfa1bcc37786f1110e0f7c3f88455082a14148a8871d09de207c63148879a1a115a2d6c54b0b5904ae4438be10a1207a40f59211025633da5f0c4cb025613fc63d84eb2d29221e09584ff0a02334c0958d5c881713fc2808c53062e2bda095c40b025613fc28084ed1ac1102e09584ff0a02102c27b84ef1955102e095888717c213ac205812b0a0232c428089a500fe183437486e503ba07540f086df0a02464425e8add10cf04f443394e506b20c3c8cd4be180fe102c095860d0dca13fc0ee81d50dbe14046748be118a62bdcaab886717d60d64190919a97c3557c57b49a5986e32c4aaf8adc910f13fc2808b6b09d62d3a411c1990d460d4a3c7c87b0f9e0e72205c12b00fe183437284ff03ba075436f850108161e3c8c895b51046221c6a1862519d1221e095850109d613b469f8add025601fc37281dd03aa1b7c2808b4f0c1a0db4433482399ce2be462a8b6f09da113c676478f89fe14042688d7719cd102e095840b09d6344a227c36b10cd102e3c7812b89fe04ac0f5844f0816142426584cd1915131e26383fe881704ac0f58509097a132c227807f0c1a1ba427f81d503c21b7c568840b29ca04f45a184f71a6d113e09581eb00fe183437281dd03aa1b7c22784eb0a1213bc26584cd09da208c22884a92286221a411c44d09ba354c40fcc6d17922b2459d955718d51fae1cf93910cc1113e09581f50dfa113c25c84cd09d61bf409581f5089e01fc25c84bd03d6183437486e503ba07540f086df09de132c2768ac918d62cec636813d2abe219ca728c2306b20c3c1d344138a3e14c4315412b825601fc40f84cb082613bc275860d0dca07740ea86df0fd6114c2518d05110d1fb614d8a2a8fd704ac03f881f0fda104c27584cb09de12f430686e503ba075436f882308ae1fac443cc6d16762b245fd836510cf4a8c909482380fe13ac30686e903aa078436f844b18da2cec564813d2abe53946118315042a47d45e4481f89da104a3f6c12b082613ac26584cd18d51fae254844b228514fe2a783cc882704ac265807f025612f427f84cd19162b44209840b861e102c18b8c2b042a0b341d3441389fe322c03f860d0dd207540f086df0825132611e81d08827539409e8b4309ee319a205c30f062a45845e8412b80fe04ac20586fd082617f4a4e84b688271bf4a8685cf00fe531c1ef844b0826153c3d080172ad1104e2e5807f09fe1faca12854b08e6104c6bf8c88881704ac03f84ff08aa115c20583df07d214fc26485930bd656d463384f5232213fc5688c2b16863224646813d0bc2557c6b58c8b2396219a3f5c4ff134914fe1da854f0f420f3400b8d2089930ed403f84730a96160c2188be088e737246fd848d08fe35b48e58df2881b0ed42a58d00881759642fe840c825704ac22a841508ae0f7c205845707d20f7c22a841d082a0ed403f84dd132e14cc6bc840d8bf207dc25b440b80fe153c2a585eb081610346e08dc50bc21374569886729a5103603f854f0a96102c6d585e11bf2137423f8df0881737246fd847f09ba37ca095c40b02561374206412b80fe102c2fe86fd2a1a173c2e9812b0a65103603f854f081a104c6de87ed1b89104e239968908263792239d1390fa64e62206c07f0a96153c29a8de91b9237ec24687eb1ada4d646a5440b8dfa208c29f412ba93a1bf444384eb132d01fe264881f0256103403f84eb0816351c698440b8816103469d850903da07ac0f4807f09d6342440f89bd137233346bc86fd284a11cc25b4d798d361c0c22a8641083a14ca205c07f09d6140c64a840d1a7601fc27684eb1a1213242818cad081534ee03f8d3b0a0613ac64a807f09d634ec38b871d0992140c2054d3b881a342469d8d658de61bc4b204ccd8a46149c1f48ccc9a77207c03f84eb099204ac2068d090de6318c69d845107be0f346984d0980fe14046848d650e3a35de2758cae9acb01fc27585011942103403f84eb2b6a46446b28d6783ba07542808c37169e2b741b5922124ea484a6a3d1fd1a8d359603f84ed09d634fe2808cb09a7734fc69d4d5d89d65a32684c64d1a1201fa6a3cdf9091e35aa69fc415226e013c26e8d3f091e12246f64d3f9ace12046b244c7898e44da0c9c193005934ee69d848b090213746df4d3b9b82121426e8dec9a6334c46fc4ccda84a114422b841d03ea598c29948238df2112c98784b68fe307c422684e88a7f12d425981f50dfa115a1ecc20b231d01fe20684ff0a021fc403f8d4719d101fe3f88d3f081a04ac40f84c90a7e01fc43383d907be208a433d60b0c7a550a29fc7f1081a34fc2648867096e12cc0f4960b0a7d0e6e929839a8a7f13fc69d83df0a7d219e206850309fe1bc437e850903d6219c22a8cc090cf103469f86f10a1207a425a83b32b6a191431e86410fe2207c43384c897c358d4299486789fe34ec27e89e31a411fc620691911a7e04ac26484ff09f21c5c28484f503d21fc48a8807f096e18f443383df18cd219e28184ff188a33045ae8aeb17c2333409e8311098a219a69fc4ff0a0234fc6ae8ce91ac313d46554d5d881a) (ReplayFast.packedGroup 6 0x894a0c4d478c0e0b0a19dc1810675350e1a182c29a7f084c04f919d0de61c042e994af25f534ee5e18b009a6f0e240a8876a9a6307bc1a94d218e16344e0c18dae95df13448c8412b82562bcc8c884d1159904ae09584f515b504ae57a87071a260a6c50c812b1512166c56d84eb2c2e2bba68fc69d2a41344e14e8af09a1b0954684c0a12af53406312867e99ef18fc3404ce989be11d2673cf47090e4152672ce751e81333e2e98d72999b2e946a94ccb87fa4a424bcc97b12f200b2469c8d311a200b2664c23d197f08ec962417782ee081c9474cab8c92134a641c11f2ce931c608f8d1e983b160c2134bd1a96a07ea5e0c52d0a3e16d23a0c25f1d75049e611836918d902de107850909de1bc437a80870e822f440d8812702be13bc5e8820f09f2582c988919109ee142438280870de21d045e081c9038e1bd40d88127029a32ac8e5823d0b6601cc07b819d190631c431580b7197e3324a448c1d20dd33261348bdc997f2f141b48cbc98e3083c27c960b0a124c448c884f7010e1bc43a084ef17822f440e481c70dea06c40938705029a32ac8e58c830b661bbc0ce8c7106a60b3c2a84c83847a16cc65f82cf0c5643fc28c8c83020e30f461a84c5157132fe2d98c35187e589461d4cab80e603dc0ce946318e202dc64fcc3f06c62fc2641c08b0526095cb0092052c0619746174c7180e603dc05b8c5386d20d6c6084c43974a4c6416d4bd189de13dc10785090de2021c3a08bc10dea1c148c893112c1613e45e8815f021e07bc0a6807301ee06740e68359016f16cc05b9489186a2b6c6518ca9040e495205bcc43187a30fc61d8ab90b36131478790bf0a9202da621cc43197232d45718cbd040e31162cd925498872f141cc87c710b2310c5708ae50c2e4ba2621c4c5249130762d9948925d6329a5e8d50d096e12e40328bd1025e55d40c54127896e049c29891ca824f543425b81fb024e4c025e0d291226e0fe428d94c68e83022c5e0442388fe122c78540b7807a1f443ee87d50e821fec05b845f011e0244220842321b92ffe5ff84bf098a2bea5ffccd709862bd25f5cbeb17fe32bc2608ae297ff12fc2628adc97d72b6c65084c3194d2f86841844321152f4608581fa97834c4427b84f9041e142437a84ef2c162f0423b810b25c52f062d98c6518d6318c6348c67097e521423490e496d7166c4054b5d843258aa5adc3930e4217343814aeb8722055ca588ae98c7e0c22555c2b50609221e0c581cc90cf3ac47fc82611de9089e4338887044e36a2443c0ad04d64efc99b8dc690cf09a412f8dc7266e362240fc10f1481202e4058f7f217e121c872480baa3a123424190b88ffb156c17385711076446c3cf822b00120aba374d58927311b96217804d01911b6e10791ac889f1ab437185e483c3209c40541dd8db61b64234849f09b220a440a41d5aa9605d2095c37b259501fe40f850109fe04ac28187fd09d601fa0cbc2cd22c101fe40f812b00fe183437486e50a0607740ea81e10dbe140427784ed089e065c2668c70832f01fc28086df03c207540ee85030dca1ba4306812b103e13bc276844f167a13b40cb881f00fe1b7c0f081d503ba140c37286e90c1a04ac25e8ad9192a327c4338c9c889f12f426584d119962d6c65f8ae91992219c2278c42903f4644095807f0c1a1b9428184ff03ba075436f881f188a221c6678cc1155613dc5ae844f15d52aae095850309fe3262443c12b0a0613fc5ff4197825601fc30686e50a0607740ea86df09d6065a40fc07f09da4644095860d0dca140c0ee81d50dbe13bc2758b4b032f30cc64f8ad9089e32520c9c19703251fc60228d708fd704f426294e488e71b442da440b8f1e1ab21dfd2ad0d5d04ae1df850502550efe1df84eb02561c8c38b8501081611cc277881f194111ce20583bf09d604ac38e8501195d102e0958717077e13ac6b2872300fe183437281dd03aa1b7c2778b3b184631b4564844f18c50efe0958723077e221c27f87eb0816132c23947eb82561c8c1df888709fe102c3918d6508e72b4418b8c2a877f13fc28084731906221c280812b0e4213fc2398ce50e46314c3f587170c9a1fc403f860d155612f41df862b0592152c6d14aab910e1404095872109fe11cc672872318a61fac03f8aab0a9e152c6d18af7847a101a239c12b0e4213fc2398c8909963592239c12b0e46221c03f860d0dd213fc36f8473097a132c33188690f9e30ac0ea86df073d11ce0958723110e1fc403f84ff1aca30ac555854f0a961fac2398c7a8fd701fc30686e903aa1b7c2f087ea955704ac38b88870c9a1fc4315807e910f04ac44384ff0a021c746734887825613fc38e88871aca322a443c12b0e3a13fc2658c8a8fe304ac37986f100fe183427f85ff0bfa1fc438e87170e462bdc25e83bf110e0f7c6458af700fe183409585ff0fe21c7438b8723097a0efc27f8b6b061e45845e0831706262aaa5e0cac1062a2f025b5c12b0e2e1c7403f8af70c1a17fc3f88723097a0efc37886f30bfa221c1ef84ff17c230aa1dfc6e909fe075436f850119d2314c6738b6b08160efa57bc12b0e461c743f88bd115ed2dae27f850106b20dac1af8b6b21fe307257bc50109fe339c6298af70816140427f8beb098a334a5f5c07f17c3183437481d50dbe4e225e8c12b0e2e1c8438e87f100fe))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc47289cb137a1c1c1b286170d5e21bc43d87b90f9e4884470925f12550cfe276833e8e531ca403d49f98c6627c6a94887293b7081c91649c78e1e0c5ca4a433f89f213d44e381850d2223944ed89c511fe50644db89f112560d841219595067d27c627c84f511fe238414c870f06ba536445449db89ea276c4de494f91ca0ecc1db894e93b713d427c88ff138e23944ed88e10e1a13d40c2869109fe0e1c0158021004e00641d983b5076e265449589e90f8621cc4df8d531a32234c4a589b703fe54fa4f4c70d07660edc4ca88370c6618d49db89be93b70d7427a802b0042009c00c920b0f9a1d9c8f2813d11a5271e27a89c0935f11a4a6b494f8c6618d44a749838b7e17044569311112d24ee2df85c512752456221891491cb14bc28e89c709ea13ac31589f9130623944f84983938e13dc4f494fb005600640a58983099626ba48ac3b107663dac2428f5891cb28044e384f7122a27a4a0c89db08d228247b3813d11c93d9e1d983b5076e3db42218f669413271c27b94ce9403271c27a951d14120db427a8a0909d627e4ab4951d1402147429583b1076a16bc2cd843f015a35540ff88e4ab13164c92b552b87660ed4a954921870e0e2c490489383fe0814449491187660edc3198910aaf70dc4a575575843e46daab4c7090e0e28024f7c50109fe27baaa5c317293523261da83b711910b761b7832105660b724a9c36f061e0c549b88952aa8b0d948f149d187660edc4a68d5313a1550e31a94c11b7e198a4adc3b3076e054c0a8895a922318d44ad48ed922a23b4486891127660e2c345961ca7670ecc1db86330c6a4eca6acc5c51ab14e7ea7d83b3076e4e7caa289ef1aa6254a8e0c37d238154b610187112b6541ae1b58d209bd337a4245847f20d554ae0748458a9f753eca9588cf09822682a95c4bd272153eea7d84bd2722268aa90d09708fe41faa8ec91509ee271a98ed31d2c4554360158021004e006446184f711a553ee25e950d0de20ecc1db84b5a93a12d24ebc5c113ad3f8e7f182611db50696101818303495396345870b0d5d0a8615094faa5934b2497e54d9816636baa67c02b0032052aa5acde11de152c631f8306a95f06341a7411b82361d3aa36cd0509f950d622884530de64ff60f58508a7230ec41d983fe9a630acc18383050dee34c29c4c335277d4a6e29d944325364ed298cc36f233547568c882a2a31712149ad49958b8216fc4959311136d26468c5807a93131c4cae849858aba56f24c1c3b1076e3dd4860897f9f02121c873497b8cf625de37b86d692b7255c6a989f2928f0a74450492587660ed45f648a19142265427a897a91eb12f4afe48cd86c6078a450c8a111ea13dc4bd48a1a3aa2384492838b12f625dc4c893890e0e25fc45088cd10721eec92f48cd89fe13ac4c448a1914207fc46648a1a3aa0edc1da895b1a0a26240c1897713221c1c9c488e1124a0e2c4bf84ff0dda22843b58947130a54ac4c1494787660edc6a9894702a223328eac3b5076e1a3498c497f91c224941d983b50b721714228897e9143238449283b3076a036407093fd114125de4bd9359130a260c275898923aa25dc45051d5830608048ea836d272125dea538976a8330ecc1da92a2a7fb2fb44bf498d8116100a470c293131923264708d0511914efe1da83b712ba34144d353b79aa6252a989c59b26250dfe2cd95ea841b08341bf91c0931b0a444c653b391de354c484539d865e466a708ce111c2d4e464178769242623329c4c3b3076e18d431989471aa626129b8c2b305b5263614a88a1262225fc22d898ca6b318f4266950ca623175c988531992b61a2c6828988a6230ecc1da80f308b14c3e0f5828ea6070ecc1da85cb08b14ab61d983b50b7216fc22c89cea547172c228529587660edc0a88153129d4486079912093c30acc574494f929e354c4f05293852a0962947c68b23aa1c1c30b88272a5949c630b84c52a8906ae0d582e2a4870c94a6d523d8d921af43815211886211523ebc7d708c1419e7a29053090e419a8fac6270cfd45ae1af9312a257158c31e8d72a1cb137c35250dd8b9650d2845c2132c153d061888f409ff315fc2c087029bdb560ca7d4c2185fe52ca5fac6270aa12c965fa8ded164a0dac6104ded86ba45aa0acc15925c637b42844f418c6e054ca67923c9d63368c703c13122a137fe38e95b49bf712349ad4df98bfa11ea6f9c6fd0de61a0220fc0ed083d37c6a3690ee9bdb1bc425b4deba52637ac7a5848b1ead37ae246848f20fd35be38c8d6e9bd3413c24090569bcb37947bf848b1f0d3796246849121e537862118f05090a3c426efc25904aa37762c683529bb70eec2ad93ce9bab158c31e83f49b9f00f43e84d51843201941d980451aa137367b0848f2189372621a939c9b8f508c16c4dc580821f426e0c0e901c610926dfc5f1056136f601e8db98a76156ca294abd82562af220fc41f08a936ae2e595a087970f3c1e583cc9b531c7426692fa9b4f1aac426c84d0bc91ff62f887fc9b471924a6c4d8f89ba2e926c5c55b276536262b3823922c208da6bfc58b09c6109a6bcc0a90b1e09626bbc60108f535c627196129a2334443bf4d6d89ba11ea3aec1510eba53026b5c35d2415359e0c08365034d358612a80ed1b1d357618892709a974d2c0e642258f3e17c408c87730e4a) (q (ReplayFast.packedGroup 6 0xa640138941117e03844f082b313be07bca58952b0df20a2c1ab489387660ed448e80d901c2226c5f6894c8dbf18fc18546878e621d7c0d0451581b248e4b2b437186e25072281c30f2632228225ac63f0cf5075627f81d4806f00dc4c842a1853e26b214cc3b3076e0a6415087170a06132c25a41d5827a0752281c2a109b313d44cd4299854213d427c84d9053226dc47f89bd00560084013801911a6052c09e8f6685330a8427a829909f223fc0c184d9137e13b44f788e500560084013801907660ed49888bed08a624ac45480d3071608044698153277113664de91010531111634486870a290a6614c83b5076e258468289c085bb11a424f81d7232d0a8615089ed137a01fc27b890713420edc1da829912ca34144f281830d162394383894f137a53ec1d883b311b24a540ff82dd139e111449988e106d60c5c939948c888b0e2c6ac42dd83fe4a541d983b52622114c49980d30716279a150c52f0a3a18ac47286df0a06111447688c309b2121c27588e90886235c16e870d0e0e0a8216ec52f0a3a18ac14c88e507660ed416e89d512d624344fe88c917da557c449939f12a6228216ec02b0032052c297851d0c560a64472852b0a4a11a44f9896712122374aaf955711420b744a848e9890e00ac00c83b302963daa26cc8e511d2140c1d988ed0a5e147431583b7219a1b7c22184451186235c26c48c385320ed41db891489b30edc015801902963dec02088e50e0e0ecc86684431bea0a6429583b1076a13ac477868b11861364413886f2caa164c8ca843f0fa644d489c93ed1bee3c7c416900a91df243409e88c891871c1c03f83b3076a060c345890311864ecc484845125f216e46c048e9876623b4297851d0c560edc86686df0886111414c88e5076a25cc48c8d0513fa060c47448ed888a239430b8919076e0ed414c89731a0a27f40c1850309221214015801911d2052c7b348e9923201fc1d983b511ae277c4f9931117da114c4a088bf01a60e2c10088e912b64ee2222c19d11da13dc36f807f0a5e147431588e529f60ecc1da83b71396270438386170d1623bc23489bf1aa634644a589b72a1a0e2431a8315088a5142477c07f11ca0ecc1da83b7219a37d422189b7283234644e289bf2a1a27a440d92f891db0a641da83b711dd140e14c83b5076e23b447788ed11ca140c476852f0a3a18ac1d883b3076a0edc8dc90bb127611a44a389b71a3226fa4a3c4f711d924ee27b89c091db0a641da83b711da2456a36896091db14bc28e862b11ca00ac1d88019076e23b485d86171232052c474813d1eb923b61d8852f0a3a18ac47683b5076646e414c88e50056006427588d7127611a4486814b122a232249dc3b10a5e00ac28e852b0a4a0064484814b11ba245609e8f6491af0ecc1da83b7093634644e889df1206555c46b48ed8dbe14bc28e862b05322394015801907660ed41db8617091225cc68289fd08d227cc68c89df0296245236fc52f0a3a18ac472802b076200641da83b70dbe42b485986170912272c7ad84f702951b7e14c83b5076e1b7c47688ef89e634144b048ed8a5e147431583b7076a23b486d94fb21be1b7c27b89c1133611a426589be91db1b7c47285038c2e140a36fc02b00320ed41db86df090a12440a58f6c8dbf14bc28e862b005600641da83b70dbd20de4d18469277d1b7e86d848702963dca19fc6350626198a14cc8e50dbe1c1c346852f0a3a0cfc315838729f60ecc1db88ed09de23bc4de89c10c2e13fc14c8d53137e18cc234887321ce209c3e1850510de27a441b86ab138a16e4488c5930bd50a6647789bd0dbe23b414c88e529f613bc4e0894b0c6a13fc383868d070e543418a951f10be21843ba8859132a53fc4a389c491df13dc476c8e50dbe1c1c14c94fb11fe241c9d988ed11420d7c4618317040e5204a8f48ed805600640a58299120e14bc28e833f0c5623941d883b7118623b44778315065a3392476c299120e0e5447086df11ca185c383868d07660edc6a983211212466c280835909d60a7435788ed10dd22c60e7911290f724ec4eb892e8dbf0a6419f89190a0713dc4e542a193be5064502429991ca0e1c19f887b116227b40c0819d066a53ec015802707660edc28182990dbe1c343878a0511c22284a0c8941042a277c27580e1033627f415089f31aa6255c474831512b607fc09e92a685430e34a7d8021004e07740a682a08a071a4427589fc853323941c3833f10f622c44f6891107660ed41db829913be4c44a0c84eb1282281468c89ef13fa17044f889f28533239419f887b116227b448881811402281427589fd0a062504470829906ba536445f45038a0606041c383b3076e171407086ed106e1f0c43989f31aa6255c47481ff1a6d280628188e5070e0cfc43d88b113da2444a7d83b3076e16fc37688370eb61f0c27589fd10e627cc6a9895711d20c544ad95549163280445888d893cf0ecc1da83b709d6346422889ef0b72449a458ca01129e0d9447287070d1a06041c38a0912664c4447089cf2a96536428187c511621dd407392ad0532279a504d29503fe060492f87c10ece4db4b2b89cf124a22c2500c36511ca21ec0ce852f0a3a0cfc315833500560ec400c83b70c2e052c8e883830a3a009c29583b100320ed414e85af0536031c21f487b867e21ec34689ca90f7) (ReplayFast.packedGroup 6 0x22d4150889c91030d7cb114837848e0a4c4538247106e0a544e14837848e0dfc22d89b486ff03cc2eb8b5c848f24a427a84f7127e091c1bf88eb07060a841bf8923110224dc4458837117f09ac92a489b8e2a406244ac16b2665222e1bf8923040e2312123c8c3048e233ca4b424786fe248c46188eb0406226c44088d3054622542ed80b3048e16ac49f92210f9a1d2c45f4247918623ac44088d3112a02cc44d837f05463b9c29e82171d36156c10d8ec104323abc2ed888b0a5a2f04aa0856f123e20ec123911b1b2e1dca469c89b0a3e14b446488cf86fe248c46188eb0406226c2c9888109ea24fc92a84eb126d232614f85b0918713e444d84f7178122fe10b8e9b1dce156c29e856f28fa20ec082911b01ae08a244dc88104324bd445f889b117e220410c92f5018624a245fc21911024bd405688eb292e20dc27a893e91730a7c063483791020dfc491870b1a4224dc1508837123d226e27b966891030dfc491835b06d2247c43d893e8dd3025c2be86e886ff0dfc440889a915b530497b92fc9137226c48d88c506fe24f418a88b91143086c28f852d04320cb416c829d1fae22b413185af208d0dfe44d891b1172086c0128217002e1c7c199829b112a0dfca0e88eb018e02cc74d8ecb05ce3b021bfc29b112a085c14e89391136246c10d851f004a14b400b837f06fa591c49f85af11d6031c2cd80b31d4e0b9c763437f853a24e414d83330a3e00942968219002e0df4b23893f0b5e031c1bf4881927a226c48d88c506fa0dec49f888111d5226e193821b042e368c49a94b1060e0c1431686f10dfa07a40fa83a711360df449f489b927a22e4450889b123e1a34383829d1272468c46285011136247c1c3887510de205c3ba94bd0b7e0f5c22b892c91730cb41ac889b123e086c16d82d9115a24fc1b288eb2c8e104a456c20d08d5228645088eb0c1a086c1bd88ac9143183410d88a1127e0df4456c32d05b522860ce88a10c1a086c235832f05bd22963849312914324f430b89309137086c10c957b11d60dbc1a781e706a21bbc1d388c5042e07bc37b830d123621ec49f832f127a2206aab893085430664150487b843608641bb91dc906f080c1ae839d0f8a1ee40c084f5127e1a3492e8daf04ca495a35ac5d1051d1ace35a86d90d650c86190963a8f0b090c2e091d70bc9198e31a81510eae1eac43181752982198c09a92f28457016401a822b0eee0874286850b055a1e1495e422ba2361e7c1158511055914ae1a9834f0a4b1634a02451d80321c6c85a44d98cd619c438143b78c7615a21d9cf75110223d44bf43b18e164f6c1cc42a18436086435183568533080c100889e8517509c1cb4027a43a0732010c20723b650aa00cc3b305321344013852b0516238412c88a109b21474010829900320edc45289272c8e031c47c80b326b23b4c75689a1048620da145c51d1136008414582a1040e48b43e487c70eae216444d871100420a64a7d83b1076e4d644d189a102a650ac73a813d0c1a189447c89b309de166cb2a89a68a3b0cc414c44d985320cc428e852505260a6c45084d91136176c492887b0e22233c49389b3040e166c1b481e324aa4efa28ec0270a560a4c12c889b0bb6008428e808b021e58244cd84f50b5d22a68b6906e91370a2c4d689a1053a2284467889b13350ecea7d8021053219341d883b30662414482c932720d9226e01094fb09ea13dc4d9954711f1225ea898ce491272d44728482f8c6e26ba010c0210543233c145c28b0531092636785b4804300841248299294e0a82124c02105320a6c4508311124a529c38e82490bb625744a482932a76249cb36868503a51d5638d867a804300841d883b307fe008426882988a4b0ecc1d8840280571c4caea402180424c44452899f052a116c4d64021a9f609241d983b7124200ac6a9802112ba229449389a30a4a081406c850102a61cc43b58755105e05cc4d0813d11f213bc43989a68f67549c9bf452f8f661de2010c9270042087c0b3816f07660edc0158d53049224844ae88a513460364280852503ca1e6c12182748a4b06140c089a709de23e2010c02100320234281c30f047d0ed638f871b054500ae452892704920ed44508949053200842928237005614bc16180270a56097400c895d2c8e23e4063824301663aac1738e96876b0c444a4424985320924145c4d127210926281831112920acc18782990c7e55cc4f081ef0a060a2ca58822d07660edc6a9882b0492009c2958259069e0d5c1ba868512321c2c14c863f0e3a0acca58822d13c207bc10380270a56096433d834f0c1a0d64b104249876e0ed468289ef271226cc103814d049120ae38e84d10d0109261c2818304910a2e281820706220c3c14c828b2622224c06d882b1299224e2818311040e0a2c44982931135224e2818311040e0a2c187829910570acc11694b085170c3c14c88930c7e20acab9828a9057034c14c80270a560ecc1da80d901b624bc4f082b3117d0a2e44980d3061e0a2c4159303053e225c07088ac9057224c069830f0532009c29583b3076a22a444b88b913062784159882b117f07bc22c86f9245522a614c8893124a21ec41594a7124d20ae385829903b20edc1da8d0501c227544e889e1056607bca5889cf043e11a48cb882b105e1e643e78277073a09041ac834e8517))) (q (ReplayFast.packedGroup 6 0x5e61038178925309cc1bd837d0a62086c014851f002e18acaf349278c7a133c3a6492583e61c0a491c209073d22063858880924303a4908491f80de3622469c28111a5247619289e0923718146744919825a350a372c09f0dc924560ab8aaa920b10f4a3748f98c72507a20fc5cf083d03be00c8271048e03ba477d4932ae123b61c4947891d70d9491a478380861e0a474d53d1049236e1ca955891b307fc90948d786ea519a469c5892afd23062fe93ca917f0e2496048b98ac247c226dc6392a2d0c9e188947285df0614961427385de13e413942ef84e60bbc27a88b90a3e14b410c949711810bbe45c824704e20bbc26d832d05450bbe1778025002e031c19348b98436086413991dd05de4b2c46b88f285df22e410d821904e647741238271004a005c17788bf11b6031c97a82a30b56229a45fc27309ea525c177821b0432477428f852d117e256446b88c191924bd245fc2192c02091c28f852d04860d844648ff085df0e5414d88b90436086413991dd048e009400b82ef113922e696588b901ee086c10c827323ba009400b88c1018e22fc97a85ab12bd22fe45f80f7004a005c0638201048e036410c80b32c021b72460c24701ee228245fc0f70436086413991dd12b2091c012801705df031c12182ee91730d8410d821904e6477496588d712b122c64ac818111e5229612388a184e20a8a26dc21b11d10c9e139821925ea16ac47d42ef8436085c10c83611f1a3f3c75780b3113e0c9c44c82e7114109ce13982ef09b613dc4af44db85de234c48a82470a3e14b410c824311de136c7f885af178210dc2ed8fe50a923fbc2ad93cf2731136e10c88d3048e090c10d8fcf033a245429880292c0216740e38f290232136cb348439286e3f9467f8fea89b7086448a96010b36030c178c29f13850bbe13988d3122a4b2c12380250432005c17788f311e2090c34681d3121e0bc445c960085e31a34385916b1162495a177c2ef04e6234c48a92cb048e136c4ac82430302497c3e087bf0f721d9c3cc886f2cae229444f898b05e222fa26dc2ef0432136cb0084eb292d136e123891524421f143e387b924be21643e6876704e6234c26d88ed1209136e469851f0a5a086414f85af25ea525c087843916ed0bc64698219002e03a4b55911523fe23aa177d2cb122a234c13982ef048e23cc48588f10d16090c966818503a61f043df87b9121e1f0c3cc87c509b6208448384092d562402177c27311a62454965824705de261c4b4870b0486558413582f085df09cc46989152596091c345818305de2564121925f0f821efc3dc87670f861e64437965709b6229444f840913165aac45fc82112f90bbe0c188d3122a1c2c10188bf1b5d09ce10d8219069e063447c80ad05de09cc48a870b02fa0d4434282a111a636bc460829f11b1230692b8207118123e648c82ef84e62454385821b04320d3c1a88685031a234c0128017018e241cb00925284e7086c10c834f02fa063447c82a111a6245496582470716009410b8017130e251447984ff04e6227c06382990166145474d82ed1d8109ce965821b04320a844c384ff11f225141a8868511a6085c48c891b11ea234c48a92cb043209cc7f8859b053e262a139d2cb048e234c48a838b043609cc14f898b0e12166c358901f05de21ba48dc21b04320d3c0c6843d292d2466469851f0a5a08649fd92f491a72454965821b04320da41b688d3295e23ca48ad2cb043608644c9891506b60d9c4b894af122d24569658993122a0c3c191833112aa239c50382070e1e56943e48663098a27aa48ac21b0432091c48a824312e20d3c0c688e8922b4b2c4c9821b042e08647c68fcf1fae0b9c4aa8903140e0c5c473490d9286240c4b749098d0a1a2c3469566920f1c2cb11922111210bbe1778774920b086c0d486b3026a4bc2481c21b042e0caca5847ef8fde37da426c709109923fe467842491f3086c10b821906a20d3c37b94c291eb3e341318fac91df091c10b821904860d8c7c643278436085c1938307060a1bc40f483a6909b213495c48ed91e202cc44e48eb97824bd2474c46b05b123961918304911745ac92a888a91c71c2cb2948e18e2a4a1246dc89f113a0d744484855abb221549ee441384360864a224247848e0a4c20948d991b2243c5018d2113e92366388859b122e344c4fd48d786b60d9c4784837841248b2209c83709ee104a469c99306c62562209c413004a005c063441391a6086c20986ef0432085c12386f3051e07c41ab87230e2e20dc14a84f7288e147c29682190b5e4bd2469c83709ee086c20986ef0432085c12386f3051e07c41ab87230e2e0e0a462c8b7113e224445e88af11762274905925129fd104e1238837052a13dc462829109ea235c15088d906b2234c209889f112222f4457888f2abe22ea469c2170432134419885091be64c3a209c4f70522237414a837f08d6086c20982df047a234c25e84cb11b523764f18905130227ac0598d2091b7237447188c111b6239c94788de91bb237422d898b121e271c4ff48dd92fa24044e389d891b3086c10c834f06a207c437c8b5c91af147c29685af002e00940638219288e0e0c97a48d386fe14c4014801f0a4e142420284eb03d207ac1fa847b16ba1bf425b48cf89d610a2462c37f052a2674451845b1351230e059906a9117) (q (ReplayFast.packedGroup 6 0x7c45e8381112221ec44e818106fa1e9c1238243113e080c1c5821b042e08640c2889903c63e246c18fcd05d607920f1c2470716085c10c81e303ca0bb41748f8a83c7085c10c8d7505ce36120c2c02904e6007c45e8381112221ec44e818106fa1e9c44f8203048e0e2c10d82171b460c14459814d0a020792014c24704e60d640128017030a0df443d8381018e0a840f188f10052588c3e287b9259a0912014c2730702086c01480170e1e244c19886252bcd078e139818506fa21ec1c08025002e031c15081e30a06209c3e68745030613b44b4482784e60d64b1183970e1e243418888c68e8b02cc12380d904e60d641c587670e96068443e807f03ca058c4634503816609cc0c2837d10f60e040128017018e0a840f1824701b208ac13886dd0b26226c15142a183c6091c06c838b0436085c10c88b111e6256405982430f4e349c7558e9703ca0bb40a688e51289078e104820111e5061600f8273030a0824100899306f6245a0c2c01f04e606144b882a106ea0dbc4fd8917030602cc4c9824701b209cc1ac81e310fa01cc93b827306b2085c281839683c727ec48b8183016609cc1ac92870e89061600f81e30302061448b84ef13f5078e12380d90f4e01fc123838b0436085c0f2814d03c623944aa47a7848e090c13983590f361f041dfc2790dc6493a0f1c15111cd007e00f83bf048e09c415183bf116e166c38482470b8209cc1ac836f03c622721dfc6a70456223414e889f0e1608ac139835909ee13ac3908907116a1f1c34588591145007e139801f06f60a743d38273048e0dbc1df8709121e25b410080b324be4aac6b343bf904e13ac1df4827848e209cb0b81830b36595c4b694e70ebd209e1398359048e243c17788f0877f09cc1ac824713ea25a42e0859b03c5007e45287a7045613ac27b85cb04e60d6400f8527115624244798987040202cc0c196570ebe209c90d84090532263c38383bf0c2e2602455c2730d4e0e0c390835904360864104870b073a1f1c42c88ab12165364451817d0d0a0d5a451c8a30d6122ae104827306b21c8492a88a38b264062446cbc12cf91e9e1398359048e1e9c14e836f06f6270c4af88fb0d1a222e0c091988f4f1a9c5e0822b048e09c4b3e82a28cfb18f433e45318d160ec2209c4c329e50a6638e845508a207ac28484d1099a0fca115c41304e608ac43d8381053213d44da4299853209cc1ac82470f4e090c410879b0ece14c445888f3040202cc49781a08a630a6410485308f4f13d44af453184e60d6412388af04861b6441087950f76493c9668181048b13b4485422b882609cc1158375048a13dc4e44245848e0a64122897d12c622043e287b9259a13bc4e94245853200a400f8025002e13dc4bc895f04121c2c457422b882609cc1ac82470456240447989170e16241c3e287c707061e4c42c82a11042242c13192b88457104c14c8273048e14c410d8029004a085c10c8017045622341c180c711ce27ac0a58335054202cc09e847b1cfe3a3473e8e811d22091408f85f70ab614f43d3422b8532104c445827306b2228c19a82a111561e6c3e68907004a005c06382990402104c12380d900fe0e2c10d8029130e02cc0c191b72cae1454465892f02961d940a88e810e9208ac43e48ab840209cc1ac87670e9622ac4c380b3240122ae12380d904e60d6410b80b310fa41ac039823f11be0cc446e955f13ed228e1c1827291170a641398383054224044ee897d1186274a209c8a3065a464414e89a909a224a214cc29911460a7445b42998532227c46288bd1156228c45b8413040e223a209c89f0e1622bc44e84130dde1be444f870b04e60d641ce87c710b224444454299913e231445e88ab04e60d64123889105320e0c1508907116a1f1483589a124a9231627a88a6915f09cc1ac824704861cfc1ce48a391aa229c45188af09ea22f2457c27306b2267444f88af118a22ec2688dff111e224448384eb027a1f3445a876703492316326899d0c2e231427b8890918b227c2ed87090d4e09cc1ac819d244223143e382a110b24b6445a499d84e60d648c884f709d6134426588af112222d445d928f11652356139835908b626d44ce84f513ba1c244d3897d232213dc27584d1139a24044e989d911aa04f430b820129e9269e13983592c461f343b388d504e60d6427b89cd120213ac09e81a513a5268e121959524bd26863c982651041267e0369432933707448ce899b17da1bcc1fd92fa933703a40e8919d199e114a4cac6ef24f52646078802c931702fca2c4983813655da4bfd17b1a0915d637e86f30cf515ce05d81148a1715d4285857292e700cc9d8496f8abe58c23f8d11b22621c9413893ba803300643f8469b80321a6a0c9c0190325221e00c888692d700648c0418b8032062a30ec0190c39259e00c964a92cb0064b274961803249124aec0191775256e00c958682f700640bd4957803257224a9c01927bd254600c948e929f0064ac8494d8032565a4a5c0192849252600c9300928f00649774943803245924a0c019235d24fe00c9296927b00648f5493b80324762442c0191109034600c80d09273006488b45b7803216da49bc019221d00b600c802c8a670064299493586d6526c499d2510d6524c621893d8925f232c479813d130124b6131826b1d2d24ae7c882611d4d) (ReplayFast.packedGroup 6 0x436e25787029f9f3f3c1c150cd8e1a199a85dc3570d3a333a4c1c04b130542d61598382a15b0b14168813291bf166c46f501f8c9222ba703ce0722c1405e1c787031a77457c69d500b8dfe07dc25c4809a02e415c9fa880908d93e2637b8f88a00345c46864ff192ce19e27e9c7151d661c0a7e7c2c506ad3f3632b8ff69f871b442a58fa59ff216ba7c5d1ed0cf618fc11b496b817225aa74bc58d1d2d3e262c88b5c9edb1a8ca41452d9ff21a920c8d583019d04a60c881fb02520d5a28fc52d0a3e16ba7b3d14b013a3d761ba825493ff006c4ff4ec1933e0fd2759c96f07e6190449e4eab9b4a458490f4e978692095a740c601237d37d61ab83829be3106422a4de79e1a195c78843298e3e0ca26e5c99f07e536ee28b864a9b47471cb334bdf8d822f7a6cfcdcb03d653e429096669b2f168438a85a70d7e36265ae87029b0b1bdc1a283089b070c946bac1e30cf5228e28b88a29acf267c1f74d598c7e0c94015493fa28224fa6a1c5811a771a742994d27a4da19142994d218e0e585a68ec4911e21346616b95ca93ab275462f4cff87ca15a2674d42106ea452a667c6a10a6532b616083570d4611d2503c521140d326e9758df0988f3bdc32b8ef297db121c2488f0a97c73a1c74a84851d192f7e366870297873b5432a8ed6920f241c18a8bb897834b3c9f24bbb868e06cc1c14b8392de0fc25aec6470c8614ca556ce7904c638fa555c4a923d12aa631a8aa8953b14a4161458b8b161c0a53fc4c52a3d28264248dba940f14a43254a058cda19cc3814a038c961c0a500c5850a6527fe0118160917f060c45f49fd895a0582365c6bf0d961c0a33bc66f0cee1c0a4fdc95f03f527de1b68ac693eb068ca9b49f3814203d24f8c937129202aa4f3c9e713e2428432c909893e3195c32e909c93df2e0c1888a9c93db195c83f46938b6a1a4c29948bd917a411a4f5c9670cf527a60598b2a93cf4124822865520851ff632b85390ff927967fc923d0b69278e252864a93c3192c91e49df9e5605a47ec49dd811e4f224ecc09d0a5609524ebc09b018d275699f8bc693a7369481e498193023b9a4e8c21f18b6181c1808ff90a65273e04d9508917b22f484f49cd843e316c0fd89392ccd272e31287130dad272637b86ef0cf526764e2899d165527161b483671691270e0e081b503f52706256830302c126fe4df836906ce2da24dfcc5106da2cba4ded1352272144c3b9497f813a163c8d9897f085126de5368a650c2e29ba4dac16103f509262a582489367156c7d249af89224d6a4d6c559132526a63619658934f4ed44d0cc9b108526761b68c30932714eca29498f80b2156c6f349879dc2110c76f49818cae3baa4becb87152a0c5c5ce4979ab06032a4b9c74d0cfe152c4b34971824a00b24b6c111021207ea4b4c53d0a863c4a4b1d49105bd257e094816092b32f0c5568d3a92ab311c1888be2929b151ca0449458b0a538a497c0bb005924a618b8aca922f309422d8c2c9227244c77f82612001244e131826b1d6524462c58428921f09a4486c2671e1d242e0ca8191005924260538426920f0c4418b8bde9203252408a48f38b8229fa478d3d51749239e07f8e5e91cb473c2c2843e91bf060c384836d11bb4ae490c919691ab185c35948cb9282231e077828e918b09f46bc48c383e2460c88485cf08ad22f67aa8e5d210a45bc237877916bd220e29c911881070184041805f110522ee08981fa916f4b1423c48b5835a07ea459c4c524810ca631f83289163521463448af86462532455c19906aa0d4c8a4950b1a09133e31e84cf0d01229e38394fc914b44f494548a3933e0fc242bc53910ae186244fc71d099a32b244ec50f081d144e2898511081e001c1ed41858bde061244dc5f70561226601a9266912317bc6cf488f8046096a446c79f1905222624e880685d70bac5a4487b80b225ca413d4f1249d206e294851b0b611e9e39d89728e8b00449b346ebab1217aa286c3cf079a004428b83f08a07036c93442edabc23e341308e9a85d7568c595419785a6065a16ec8790f8621d440b82dc85d318dca6b42a78bd23472150cf17048b098480a422b8b4616a429941e38c4e187c29941858a92010c2428fc281bb0b0c16693d480530b0c16293d4804b10cca37401f84e60d64123801f005222f41be887b0702227c44e88910406060401287c10f9a477c9274025848e061406e80df005209cc00f88bd0702224443d889d0302090c1be889f0406009400b80c711120d6410d821704321d9c40d81e304560a8412282a7023e22646d189031166223c97c88ba854300a400f88bd04e6229c1be824710f62274121827104360864151826b0b563f4a122c029003e22f413983811122086410d83591112009400b80c706fa227c101824710f622741218181030a037c06e81e3045602d400787a50e4a1ddc453821704d6087428682af048a57ac1738f90848b00a4139801f117a0df412382710b560a8a115ceab034204d401f81192c1e1c9475d87771701078e014801f117a21ec44e827306b20e04448824706fa227c101830f072e1f143dc92cd116a0614069822b04e2229c88a82a2830b00a4139801f117a0df41c0889110f622740c082470486227c101835907161e9c0c2830f06460e5c44788990f8a05443c981e50dd609e20c2c02904e6)))) (q (q (ReplayFast.packedGroup 6 0x14a49ed490f9a464f7c6cc8c50921b2434135890ea1cf439c21f5485a136178484c485d8c2e2172691cd2327bd29c65388a19098629daa41c53d2903156ca065479949a116c619546da8da30daa39d47328f212fc2618abca8f32b142608c4ea8e7315455f84c5189151b655c84c31879519e2cd8c50a8a7151c87a4741ac021d02a28cdab0bd5511e2408eeea0ef122c2409076910b56ac4425445992a299422d8ca4a87f34f489e52f1a5e210fa6aac7071aa9105e1f084170a654eee0f793baa87344f48f441b7838606dc0fd5437832613a2a19c273038a11aaa15c21b031550961c895ab25653e2637e8f88a79f4f3c2d95387853e4e1c2d9542199fe0342a0fc22b283b17242b4472788ce1c9a67bc71d19ed50662a58ff90d6e16ba6b6d43f0a5235b29fdc7130cf5162eaa496588b0f161c2c553f588564472502c58d0b122812928c3910c7e3fe2907d20f24a14f969f28d78a25f1bf4379912e9d0f010c74349eb8e2627aa6c4c3911b114e1e0d1923c9aff35fc381434b86964e1c16148e58a42146429488e4a7cb4b3c8a450b585c642d416f50f1a17a3df424890f09d0f00ec01f8e8684bb063412e46798dee1bbc33c4a07940e1c0a9f0c36b17dd34665458d18a7bf2c8c5b4835f165d19ce01596188cdb19cc33653db8a3616ba259c62b269212ca475c1ff027a23aa9e7c54b0d863fe42d851a189d614148d08622a79330d46538adb1942104e3878412a7830c1c321862aa77f4fe489153bb83d207324e0c06b1381020e00d808288270c5c20952718e0e49c2443c273110d4ec610393b08e4f07fc3934d9f8512367a4fac29f13e90cfe387833e81bb17fc06e457381c615ca47fc58f11fd4e3e34e938ea45f055c917422b84560a7c00f53b989ba10ac28c84270046146c23d53b781120214045801f00594ece2d385a1053e007c2994623843e188a28ac2010a294c76100931c83ab07fc0ea4da78e12369a3f5c1ff0fd549c618a92708ebb0e243ae53b1897e58f2393c1530e4d4eb61b394d8938f13144e34c218722308295bc365256d251ea99894682f709cc0bd53abaa2a48aa9cfc93b0ad14e6661e8c3f0c2e30d29cad33503824b5a6abc0411aae0ef2467c8cf087d23fe05488fe92330b7c48c82e2a7230c24a99893892c354cc4b0464199262b5c18b8c3089671904259538f85760d424a4c27312914e262ff8352a6ff080c1cdc70b07354d9e93a81a8a6b3426472c95ed21054cfe4a8825c90bb1c2c9f0885ca67b16dc25b435d86ba301212ec0a504b924f62d38715127a034493651198e2a087c62d82172231349e6938702a667012c9ca452d817202fc016418f831e14b2989c203073d445e34c9116916707fc4595311828e0524016524782a6491a296c1f3124a0634296530f8f2646da981c5b90dd54c06248848920ed4bf638783989cc3013421c89ce990739846418e42a5ef2d742b451eb831647aa8e3c5c70b92078c2ba462398b6471a28ed3c30c46147297ac1b312d94bce4b78dcaa5e317ac80c9438a5df01340c852cd885a4eb2961c539131d38ee1308e3aa583410c1338ed4a5733b741308fe4a55b07bc05589389a5b4cdc69652ab8046029c4da52a783162f421adc35b06ce2c821a7c2b3069d49de23c83b28cdb19b493b503da07a3924af690449faf3b2c1308fd6a52f152c31552958d4653da0c2cedd1dd606147714eb7ab8a099c12f8eb69b0f152c9294d2d9a5a09846c3528581c24cf293dc2e125b60b0a0bcc15102f149de7fc81e29d8348748be918f1d8127ee48c89fa936b45144da52739862324c56b8c812aca2d224abc9572b0949a68ad926f24bb006c1fa5253acb218aa928d6612cc614ca927c04313251916322856899ff191467f52459fb2098476643d18a9a0f42897c67905a637ca7f7c26904c63fba6fac1c51be935a62ad912f1ad13e3613182691f19403e29e898e9c83403c72052419fae098c82352398de24f028f0d1e11f5148d629083f4a4570e0c1598356a433596c6e75213808636e2908c67b26421a028f8c53d23e1482e13182691c7548060d98343070547c601a91baa3db00d44c74df5859637d23a0d2f504ce1d02487c90f1dc947ae4858382a3cb145c291862a8853029c0c98428a3bb14643d0500f84be39723ebc7d7232932ce659900ea3b7110c23096431bed475e7d0905d20c615f62be91d6a3b30e0c1628f6ca3af025c22193ab27e5473e7f0825f208d3e467c8825f1f59050e0b58142a35f4b142695199963a4bd2594c58d04ad2c765fc8b29163a0d8c59c5183a0aa3b341328fd8921b243484d51819c2a09ac728517b84ce3b628bcc26904d63b2a8b8c26b20a945be12a89ff1a1945b67838261200d45961c89164a2d709ac70f50cf9cee43bcaf690cea2cb057ca5991609d5b57ac13582631d59457e8bc906ea263538c16f430d82be1924159830c993f148412c4b2986b60da45944c5398a6327a5fcc36706da0d845fc5119846a374a88ad11518620d8c5f751178e2a1b5a88ac36906b63012889cbd515aa2a841898ab6a21f596430382e09ba716842d380d11b11374635f85810b692f569c78311062e2f525e2cad7156e2a0c8358ad0920f374c4838bc51571241e4838dd0864f292c52f8327146d4426027962ca203160435250e789d64f9286fc02304a9) (q (ReplayFast.packedGroup 6 0x2bdcad656df808e101a60ed2cb09964e8cb6f85b309da33bc27c93f9183a54349f496b92dc20fd4b71c23d08055b8689e82a2ad7356b402396b8adbf16cc67784f906465b76ad680472da95b6e9568308ad735ad4a1c823e93db27b483d54458b0a550492d527b847a56b20c4c18924f533be2d98717288a0b8c191881b2db615349a8913719de5ae4a8d56dba88a2bdc171544585c60c8c9d1881b0b661c5c265864b288a153489b85b119de0e3c7fc488f911e1c0aa22c81b05c64e8c26585b309da11d419682a3047a08e4b20840309f20334a1f83f500a65114b6cce2d08c62f8aa1fd43f2a4d5b5e36486bd2bea48f2661ccdf14ee116c66156d5847e5b4e11682a2ada34d6c766428d851a53e2b67c2870545565e484959718395b36290864aad9713e42d956c9845a4b12a5dc23b29755b1e853865711054c6e378931aad8b153420356c39a860d52b60cb5d12a5540ea81823ead7f004489256bd8dfa231ab5dd50d07e95ae60f38508ad6f08d418556b588065abe6d2823ead573a3c78884891e095a9e2688dfe90ab1b9c42a4e579cae03fc77155c1a30e47a41475479a8f230ea677c015009e5702675ccef08d233aab4fc1f90e021152b4bc3e10ba61142473c8e71dd55a5622a84530ba60fcab49c4d12cbe1152b46d1370c46540ab45cc9d14da116c65c568994522d1422d8b3ca12f120c24790968377116c64e41af837606bc8a254a3802a528aa63c6f1298d5a0e4c88456ad03064c34d5677ac7a309ab3ad3f924964cf26f8c02d132237c2301c5630c0550b615c93b68abf157c6b94d67a85a359ab37c99f07dd3346678845b19a112fe25f8a1aaa4305242db9106a54f05249535077a0ee548286dc60121b50c9e1938a14ab4b509cad25669858e208ab31c71d1fe1597e0f5960a9aff14146bf5439a872100a6c4c5850432159c6d28d431b114f86883950c9983487c8a88da494e707c40f581cc86bb3304539845b19b10bae175835d27c20cd41b282ea932303b44c8565b88ae03b460e52f3ab56351a305c2c70c154a561f486449237246c94a92f309c22db2872c6bd0c0a439286dd1cb09be436cb18565783620524b2981fa921f243c27e4a2d949e29e41b58a2c917f2d345d18a6519462f64650965d01b222fa487d3d5121d594e05585b6ac9f0d7c1d8564d81fe48c2b25c4eb17493dde5648c6b18da295c7bb8bc896b32d94516845b16b1590e25187f4ac8315242a3853d218958fe5308c9108b631dab1ecab7165630bcaab8bb6998b3384662845b14f158d659c8b7b151e4ec45b854218df250821f7c4d1099a0fbab18c601238957ceaae94bc86bb0d7461848cb8572232aaf7c4752a921fd25b0cb6116cd44ee89d8984a6371bdc37e86ff1a4d24262c1890891e323c49a250b792de14ca7bbc20524e137b60dc8978838307040da8dec97db57bc85b8f77090a3d82447c58d069a223c6a3469b8d3613a25f1cbe317da57cc77b529583e207e4979435b86b64c6c5965283a7aa4a0c8a49294ac57095c6bc82550a52008ca7b52958332208c15c9294ac4f03fc4c756259cb638cc6de8e54ac431964b0ec65d1e29584e1c182cb1ed958269c68226a8d70054a3555c9a9f24002a52cf6d1af2341231ec63d294927de4fb95c9150127de1b389f6ac03134420355fd81fe38b2af5c0151d01372e1f995eb1b9557d62549514abd7006c0cd55e7a9620acc5fd525d883e4972af2c6850735578e10795e189a614225f3cbe70622313aaead1bf19c957468e385ea93d327a452549b38ab226caae5cc3115ae0c445eb440b8e16102aae4c369151d55861a69560ab8b0a7c00f91c729a156f656b8369156d56de9058e409a3b347474743bd8fa60ef2ad9ca5f062e2852ad1c0b311b7236c5878a81062a2cda827cc7f159a0c5c61348099012413aad0c0a3084d4ab60fa92acab2f028c0fd559587ca350c693559193521adc4b793b2ab130a546bc55878ad2405aa59c95f2965217e42f865e99cf339c8345241964e41528e7d1cf04d24902abfd38d207555ee0e49178a0cb560c0644de99bd2419283cd09d20f2121484853a185b64e84171557780220fcaab9c0f522810c7e18f852f8a5e0872ab8cae12ad3285c22d8ad8aacf2d340598a64aacb12e464255618b1a1a92aacd5e51dad555610995e296c3130c5b052298e4248a2aa5c1c701990fb6b3283ecaa7f10f4066425184a20a3aa84c5d7224203ccb13492f818224ba82bd5091e76123c82b553d8bc2142aa1dcb5d06150fb696283ed2876158c185553ba4de3adaa95cdb128c351843c34d2f9a5e36c2a94c26b1de1549e2eb95269fdb04641554cb3996609a41318fecaa4f03cc147551da6ee156c93255178ffe10faa8ac70312de192aa86c0112d2d150629d854120e55426245848d1e91530e570859b15c922de45b9344a2f707249fc4121aa264fe4091812112da4a828bcd17922f6530aa7fcad30b362b5aa43d487187536761d283a31d2e3674a76910b0e060c0c80054fdab560b0aa7dc09d019d53ce2cd94f18e12585a5e1cbc31db5539e140957ca9b3252c8ce54d78c7a1d32a67c0e729f1530e765826b208d52564a58450a92313f40cc8b1ca91f44fcae9548d84ce3c4a46fc46911bd4f7e786826b21dd4f6eac7909e922310fc27189109b333bcc13590c29a47) (ReplayFast.packedGroup 6 0x2af45de91f30e5e2cbc28086ab01b2289c1528135103a0b8469b837703022fca1cdd601073613dc20384cb08060f5c25e85e90bce0a5411c829d0bb60c3c19186650c0a0b5416893f924de4a841dd868909d620c2344c9932c6a59041b38185830a589407f921925710eeeb2094270bb60eec1b482ed1a5a57ec4f9855b0ade20ec420880108ca239c72b86130dd60ebc3448772877726fcafd82ed0ab615bc42087db10020eec23296dd1db9181619184f70b520f5c2f485e7052a08e414e85db061e1c9c4c98a530a4649a43024a538c56335c275847493272fa46718c4b06b25574ad2472789ee509c1eb85e90bce0a5411c829d0bb6164c393852324d21814187870b073e1f2440b83232d7226fc88791d924aa334c91f8be48e4f0c8c2d485db0b2608ac315856326460c3ca1396b9137e5794a8a46aba47e52f4553466586460e6c27b84070996100c1eb84bd0bd2179c14a8239053a176c1878727026a0b5416893f90e5e49bc355866518ae2f1c52a8ac717222ce42758153071203640ea8c588d574fe4950964107ae04d4397950d0a460fd422084eb10620bb475a845d2bf620042ad88410add199627b84070996100c25e85db0b2608ac2a983e10a0e58249fc950d01ea0f5c09a872f2a2a1a143388bd1005e05f43328c55158a294c5c78b370a02595a332c6170d5621d440788630932264c3324727873613dc20384cb0b52100c14a8239053a176c18794af0c5634846288c5f18ae2b1c59c8cd70c661c9aa57c5e90bce176c2c9852324d252bc302c6052c12361a302ccd70c12180430282e103e63f3aa57d6b912f247648874d218b52100c1eb85e90bce0a5411c829d0bb608ac31583e10ac63484991ccd708f211d4170914327cd34866278c4918822e2c55e96b90e0e140431994bd0b8a0e2c15388170d0a20d266bce2d006a52021cdd6010735312e6718af5297a335a1cdc40708060a5411c829d061e0c8c1cd82d1058e132c9b19269225a192c94b84bd2a96348462585932d7254845f482a706d25792690d54b26c644b43258135252e0f5c25e872f189744b4991964126c6176c75a82ed2bf634b42ad856f1082200462584ef295e55ca625d50d07ea110422e472f9892313c5278abd02a652f4102872e873744b494b8323080e100c14a8239053a132c1cd4979989e31445278c4b1a422cba1cdd36324d244b432583d7097a17a42f385db0b260c3c283839b015a03349c18745039605144f9816105c20a9c4bc82a50d0a00bca4091f32a425b945f4d52119c629e457a8be90e1e198c3e48922aa43081c1048a18a9035904a4051f3989e31245de8abd23e652f21cdc5072c824d8c896864b0bb60e6c48784ef25b611d4ab982272d720514afe9218921f476427e439ba1f2141cb209363225a192c2f485e70bb60c3c1708189054a11e427e91432a42509c1cd8c532c4a0bb4b1395fa8737164c0a28be3054e243c342839b03095486b209521189e31445de8abd165e22b45f956e586d20e6a8f9d1f329815b7607f8e54ad770da492b56b9a6b6089ab4ed1b710ca298a6f6c0cd009637b285bcff9216d595e0a9851493e718044f99642aca3026407a55738bd2179c153919f13c9544ea359512a9032fb4a408f1ea14b0ea41d590a49577509c5404aa5954a2aeaab1c623046d550e1fb84529f371a343458c0a8d571c1c3554dbda08a40ec7658dbd1f35480e1049203020927ce26f951485130a244f9509192ce1d527a8d09d212212247a84dc79b8e0b8a9dfcf2904c23a129d3c73b001201ea1b2c3651811374e11d840695cf2b9c578845b143119c69fc9573029516b69d385ad0ce219ac7fc4d83809e56b2585c3911ba5240e4818d8292ab2c2c4aa4cd18e1e33421a5c0a5069532b623c8caca763151cb4e5295862e4ec2944c0f1251143962e992949b3f1604872463d8e3a18f2128c70b2ca103ae07582509adf0dcc6b7458983e2367a146c589051925c610d89709403086450042f185e2007a7f9c3152a853ace3788eb28cc70c5433149f1810e27c228ac38b0a29374e38a8dd29b0718fc6c149cd842e27324e8c21b13a122ae35188aa99a31314ab14179862205e264dc30f193532b60978cac8b7716ec2de8772945b28b47754a2f8bae0f8e1f18df0945b09847f9496592ca28b48c84965945a307421b8af7054628bc044896509f656b24b2c2db05c63074218913d072610f421b8a2d003e5864691955112ca56b2517ca2d183a10dc2034a2d945a13d460e4a2da596132c60e82a32c32348c27b8a2d27de09f41e28a2f0c960a041c984cb0862141489e96b9111e5b8cb5d82e0945f0c8c85a8d31277d28b660e84cb25960a8c27b83931a46586425e8593086214142758437087a44f423a94bb2dba192c7d285352d720c3cb71823d07ea54345178cd1145a53c678f92311c5928b6516965699a357f466287072dc928be51795fd19a22d9c66d94f119bd5ae6b5c82e2adbb0c8cb6e90b4adcb0d74b0b8b5896170c5c58549ef93de2e3a1f1c3e32d0527b6abf938d13d9594e0f781f52ca5232e15d88caacaf4d6c95c552197c638b4b268f1e92cb06f40a396c912ca0b0cb2b824d2a4157f6afe8be2adc308c414756df8472549c15156cba9ce1c0a2d2c5a52a8133be1078886983b33bc60e93e92dbe33bcb658c1d27d2))) (q (ReplayFast.packedGroup 6 0x574c7cb489584d61cbc870903521ea3f247c18777075a02442a38224828743e40a18b6d0bc23a4c7638e23175222525b6c46526fa200a0a1ce911d8a388478a8b6d02852ea6749848f1e2d2db6748848f1e2901a60349564921f43e407b93df0a7a243c1e392231202045c7a1877704d61e7c8188dbf21e5243e03492348d470b841ac830f015a030c21c840709d62f1436689e3098a243c64044a7828a0a4c170832d06620c8c3518b6d00a213dc91d80e501c60744109921d2b0a12f41ac830f053e0e0c2758505094e0d5c488851f005a42b465684cb13c52db627b84eb05c2141421b8213097a0d6418780f713c60f1c1fb84a72385278e939890f2c7a571c1cb87c90f8e218c42c89e3114e1b84a8f49e395aa551c5a3490f853e2b3463e8b3f184e31ec0ff8c448d4705142758331065a08e40a284392c820b840618111021212f41ac830f01ee1a8cb7184cb07ae2db421e94f111a703dc469829f1cae243c3e4839725fa570a487c29f102e312c2cd8af119aa337c10386dc8d4712f4b2080c3015a0a7c07b843d0d4649cc2cd938d2541234e9ad92a08d9b2d1c6178c8b20d6324a351cc2d168a32248358c90828b08e43518145080e5ac4302d641053e03dc2d988b11bca4a820a2c6a305260b840a286d50aa218140d18bdf070212f41968331042623bcb7184cb0ac63b02302c6c103462f7c1bb83810d9a1b54a4b956f266a068c198832309da1814412919d0952545429491768c0b0cc48c285911a4e134c30296e2828b1a8c14982e1065a0cc4191814500a20a7c2d982130a0a129c39fd38d10cd129e90e958504323a5cae488d312021484294870313c642b20a2c1cb0a0a0e0c088890f09fa132ca528199094e0512351c23905260cb419883230d465ac41708dbb2b0a0a7c2d982e104264bec0e886ef0e7e4b6c68692050f6620c414f80f723c2479c65e8c0f175230f4b0d8cb88e7f487414f85b306b20c3c7e78241228e16fe8f085bf16aa32f45d48c3d193a1cfc91045bf8b7e131455c8a8515ca486630b89348b7f0a7c6548ca5192a2b6c5a68c35126a16fc10386552b9d478614f91e1291213148f9514781ee4f7c29e92f7053e478493b85e1290e32944e38cb8a19f143425c8c85053e16cc07b88b1219d36ee0848111009a273c0e594972ade4d949828161228e1bbc97d46a385260b841968331064648641fb86a30daa0ddc0d18dbb17bd4c1602689cf12d936ee1fb80f70426132c8b791c3140f45546dd91528d470a7c2d982e101ee084c2658505121e561491d86a301c64b6c12a91c28d470e0c27e8f6d294a1a8cae488d30c025b34381490f8212072c503890ea4330cc407b9699079e489c1e684d321f2004c0e885190936143412c9218a5ef39dc9188fc480db01b40b052a19f7248c4733417580fe0a7c8f0948725ba081c1c283990f921f343ab81e502ea49dc0c1813d194549de5ab859b16a537966f2935aa3cf14f432a92311f951b5e38b91e70dad48d6867854304d6488e75192311c3d48664898831265e1eca8f9ccbd0b3632e28f0c29f2985281e74b900113fe539c5038258a387244c418918dabda1eca8a3c96b0b6e02747e74071817225ac2db80709b83039407492351b81444625393caa16f046482050498c0e558438150418756016ca5f4bcf9d4e156c7894aa1979e2b3c0aa8aa09fcb161c6e049498392252488349e190364e8c4f04e57a8ce31326eec6e10cc1359e93b82de9a6f0a7c07b88b1133a3122690d4f91bba3432669c5e11e1924966f0944689cf25bc1f940a7814e139c4924ccd8e2e1b5c2c6869922210516056924d028a25b2662c47905bd315697982de989f33348b04c499cba427caf6908497e701bc11f45498a9246325f4d0412092121481d4be5842e01bc0164bd1806a4ddc3974bbda882550a4a5d50f28e2252a5c8c54f0ffd2e3e13996c28ffb409486390c31f721ff482a4b599d3a1ff476144e789ce109a585c2cd21752b1698d84ba917f451c45f4aa98f5a470c4ce4a9da88a4fba52ac8b11179294e90e917d1acd294637b86ef283128d690f823e93e70da41b38b7a93270d0454e94e292f339648f0909a917f4e3c2994831ac0a580a397c21d1702514a393c1fb2b560d2a36ec757102e488c98294bc8d5728d491f8a508d1307d409989908ccb35e43a0460b84c63af2302c56307e9077e0ef81048777098c7f2439ba41639721aec6331551061611e8184844f169c2d092f7161506160c2801f065a0c8c198822706ba152c36186b70c420a8c57b96e307262504afa90b686bb089c0c283310daa2592113c1850662348c94b8af7030a0cc44b282d1065a132c15196e32c8258648c3839306b216cc6918593061e10f4218850709d613dc89e93cb07ea014cb6c8b5906ba3314345937f12f106161cd85a70806101c2f382390bb6007c0c283e5127a128c25494212766089c02196b90c42182ca404185873616842d586a7052a08e414e85db09f203341dd86652c82181416882c709da5504a22883106b60612332c5a10b560922302ccd708f21b5417043bb873616ac203833109f20c8c2d0840307ae12f42f485e7052a0a742c9830f2d7256441dd94270c0a0b44163954114ca2e8c60380d92ace1b72302c4032b2216ac36a84f909da0b8415288be8777313c6248b8b149e) (q (ReplayFast.packedGroup 6 0xa8a8dad0370a7a46d28e4d03726ee1de441e877f0fb6451c764853d0bb659cc81980ff2bda40ac8dacdcf123e487c1fb9026a333451c764836f04d6098481c925b1fa9451e8a3823905b5465e31f93faa30b00fc29e93770e9e45c69d3877ea28f08e486782dea22308ec72350cf838a366c09050bb864a2ba2482c905087a1b5494050ad8daa40c621b85b29177042c45d500384be099c1348ffb1dee4b1c8634fdb9a4e139a2bdc57b0af2400a7cbc02d04660b0a4bbc6f112ed3e3e7ed826320b93c461e683cf0a2e55da73fc62509a508be11782a29cc73e3c1318fb89caf0a8c141c283047d38ee88881fa9aa70fb46a9420d85460ccc1064e118e3620d26f2c1d901f6069a211c4232969336e5b38ce329e6336a6ddc36f0335363e1308fde93bf277c71e4149829201426b2c1ab22452ea65e1961d1e2122463678d86875f0ebc44844c7898e0f32414cba9105134de268882b23ea259a66ac183239133363d691b5133917362e69536922f245c52547e1838e1f8264fc21f04e9312e19194689893081c2618633062e4e2a622c4d10cfd20d633d85eb0c7218ec115482989960f7c6b293fd08ad1a6e34d84fc83b718cc345846925f2205440b8829106a076c8cb4ba987be29ee37986fd099629ea5b6d17d028d294e13495928d471a8c3814a07aa7624324f9d1711d99278e95d96ca93c3504435a940a937f10fc6bc8eac931739fc1318e9292f34b24910495fa68e566a4a4c70b0d61209e1c380d9104d24f6228845703ea565a492ca5f01662d1a487c2d12cd123d66348a5708b63182478c05f01e9191625186448d1307c434448d3a1ca24f2451c389070a2eda382cc7d0daf31bc22d8a588847108c4928ef68b7f38441338e3a8b4b3eb4a95907c828f0cc4038c0690dae0b4413980710416051c0a4890080e301a4149823905361b5c38285bf2a1a01c49f58af708060a7c27a81d12c320512038c2c705a203dc88485a500e11c9e06181208b4b26742d287ac8e0b1b5c03482d1058e0a4c90e9585042648ec69087408daf16fc061812100d11a8e2c682588b7f16fc034832d2b0a1814351928127d2543414f93a303a25ac40a284bd080623ba351c5bf0526487403482c705a21d049fc8dde8c0b051c0a489488b7f581c0344071ac8201c2258c9d9031a4cd20a1d4a72d3101c69c6817480db0274945406980da5ac403684f500d201b403884b10472068c1988323053e03dc27689e1174a132c9989641028512c6162923b199a1d02038c06d09ea01b403896b08737309c1b38b3e80e301c403681a300d20b14198832301ee13b438b9299174a443cb2096d7080608e40a1d4f118c501c60368069058a0c8c10986d7021256aa036c069058a01b403880cf8186009a038c06d00d20b1419683310646033c10d830f04264bec27586f1174a01c41499585247612dc0718143137e12c41d984371219050e1cd8405080e3b0421b852102850e6eac280f714a632149ac40718176030421c933d080e321403841759f4648c472a40cf852601b403482c5065a0cc4191829f0426033c265817507365864760843708050e6e91d80e503a2084c2b9839b07ee051429088ce8737561410d8403078e240415c8d0d233105d6034832306620cb40368239019e0c3c084843d0182084c2b9821b2b5600b402984cb08f212f407b817507ae0fdcb20839b137e5904469439b8e6e38b20bac4390805033e18780ce828709643a040cf897a13ac038c99d13c5009e105802680db0c8c03482c500e2084c97d86f1019e13bc5d2823902861014013821b021202fc05c89c32b564cf403641438c0a0f3c926921d1315033e03892fb0dde1bc4187832306620cb403482c505260a7c2d9823909fa033cac2921d247607440a1840502ea13a44788241073626fc48684b193ee1314253c9f318be0db459b439b853e16cc07b85bf12f105d66e08d8f096d050e8678604819f4bec377821b2ade033c2028407009a510498294370962257a067d2fb0de6084c0a1860528824534730919d114501c6034832d06620c8c1498239058a084c0678027058a033c109821b021256ac2968071036a267a038c21b042656ac2968053017e13bc14f85b301ee23a4038850509a6100c89b8a070a6a563444787372b6d033e162830f019e48ec0e880e301ca05d40a2852104b20b1414f85b30e8105d60e881750286132c58e928309f905d691d80e301a6074414f85b3097a03dc69b84cb0e820954abe825905764a0c290864b111e1c140ba8c48819f55bc067899d0996257ca48896c82870a7c2d98d36819f55bc0848213058a050c25380cf09960fdc4af87272c820a7c2d982c501ee23d4918839a819f0a7c2d980f71a7e033c026964111623eb495095531cb9129eab781450a425014ab781450a464d9401484fc828b0fc426583f4828755bc109829f0b6634dc265840312be4bba034c14509ea051411c8293065a0cc419184a70d4613dc17080f70706050cb208407121e4874ac292fb03a248ec37886ef01c601a464f8356921f4e347da92311cc5050e0a182e0912b58642a6851f27de42ea0a1c383066a4874ac290f901ee084c97d81d1247610dc21586f10dde0d5c10c95c90aee14844878069078e240408b8143112a14f47a1826b0eee1e7c5b68fcb246239ea5b6c6551b7e) (ReplayFast.packedGroup 6 0x3c9474a85db276a20ec89a8dad0882110c6e44f259f0a26f471885db0f5203fc8f88f6b0ace409a4dec29f1e4a26f47b24f258bb63c947c24097812e0f6a815c4f90199409e056826104ce3ccc7ab827d1f0a08ec4a28e31123e49a402a501ba03608f414982611e6606ac92d50138a7a404a810c10f1379406e4de8f7ba71a3d92792d21304763c924decf7b1f0a14f480d84611ed60eac2ac90211d2a4ce42178f871ee615e48b48443137a20ea810c04904d658b47c3501b80920f3c7bdd38d1eca0ff41fc8f811ed6406c41d9135223608f411d8f491e4a201c44489850936400c7bd501b9f0a4e347b283f91ed615641fe8f810a7a15c432e823d1e91404e66393f2a00711e417380689fe30114b474fe18bc24a647c347a9806a3c942ad853d00b23f8474a80ff131e01e42ed82670e6a446c11482710f513f86792855b1fc23e1c4d091669fc34e3494c8f649fab4dd43c34dc99b923dca7ccd023218a51547b04f9383da1422469c29f003e234a79bc0ff25853c0680982611e293b260e484fc9d7b121c9ad489da2c2274496243dba27244d402d8443113a0f6a723c5a9273e08aa6efd4db243e0c1a6cdd1e9060d35568eb8fe082b7056c1824d4d8e363e2a62ad609038e10e4ab64ba9838e54fa54ed1131d5927fe14f94fe93f311441468452927f09f411f4719839610fa1d3d0b9218e12247b142118e3208441d3490b8346443a478d2a72a311e163c2826b04d23a6a473c27322de230c48594b31bbd1e167d682671d4d0fc62c183f0871b1c7c1c68575065231521b1c07f0b361c342e083630d1a239c3288784919b17042cd88cc91cf1a343869317109621bc2f286570d5913fe1c384fe918727fc68446918cde134a27fc69109fe27e244ac82917d51ebe0a981ff19aa04f49064791838e0482399c43d04931b3c124912d26c615fc0fe93968d270b8c8ac82da83fb152c19c84d8803b1c8414f801f03fa00742d386cf0b423fc200ec1fd0d261c8428481ed2b6a0a7c27e84df066233dc6f9863d052a3a0400e94a32af208fa349c7212b6a14240f386930d370cc433f4693a6c644b414f801f0a96103434d41fd990a1c8428481ed053e007c0fe85a70b421af42f38d268d1f30c46158d55165507f68c887212b6a267414f91ab0a1207f43478c9315aa31fc6178b4704a204f49b3468f933a2cec5648c63138e308a2fad5b509f917ceb2d93d88bc757ac89b43398b021a4a19bc00900ea1d3a156c0230026093446342a9923e487a038cb5f02d21ccc03e4055a6ee1ddc89a877f0e7614f401a8779107a4dcc3be87b50f3e01fc0398069112a1ea446180550aa614442aa8557055201e403d80f701fe040c07e82a300e208e46a68f01072a3b6c6d2816705ca0c6c15682af0cb60cd408e925b224e0ce475e42a98012014c15782b105ca0cd411b925b1f2609847544055912a1ea446193770eee1dfc39d853d0ef220f43ed879f00fe164c03488990ade178c2ef88e70e6e01f4005800900aa015c4788387066a496c15482af0be617d4376833704c2373c8568ffa866f1e441c38ea904de08e419b8fe302de1daa154c38705524bb431a87730f5e1a3c37648f185560ac41c492ed0c6a17d4954489586b2099c12f8ebd24b649bca2280a5112a4e3480148e7a6ee1ddc89a877f0e7614f401a8779107a4dcc03980f701fe01c411c8ba91e024e3448f8ef707ee487a461ca2d153a15349c6907e8f5314f403987a911ce48c23d4c21f0a7a01cc03880f7246101c615183a1047d01a68888f99206e14f40388e47006a01a476480ff236a263c813826704d6176c81090ad207101a63d48f37219e4084025806904be3f548e684f7289d1ea681b91111f3201c472386e580b214f49c9855b26ee4c1c44c87770ef205ac88d883d257a15bca6086350bc61ea2230c04908c101c603880430076409c764918500e200ec764803f1e6e010c8138001005e01a400f91111f3240dc2ad853d1b3617842b7883b226a446c899827108c240ac9f983db205e110404f842f0dca23c446181b9127d118603283f9011901c68888f99206e156c29e807120721784a06407180e23b2494c938d204d01c681b91111f32156c29e940d206e1784038903887e3153421685b080e308f480d91111f3240dc2ad853d1e86499c3bf865d0fb640cc6e790270a9a4c7a034d1111f3240dc2ad853d00d240ac02e807107e23d0c3bb877f0ef2043c89a87db107a3b241ed93f31b9e45a4220902f204e40e4216826122923f521f8c0710076043c7644071a06e44447cc80f70a7a0fc2034d38d204e01c4024804f00d10fc69188e4680d33cdc8888f99206e14f46cd8e4700b24e4c034901a80e303dc81b853d22223e641f88e4700e200d4819898f07ee1784b16903887e344447cc90370ab614f4032935d07f2145c2a683f1207211042f0856f2cf61182038c0f722223e6481b855b0a7a366c723803500b201e439e88430ae2362c3268071203546d607f9552a33309c46bc5185a53240e2888d037222209f47ea918504c23b228c2d11104fa08ec723823920360a4c8c28f37219e0b6a8c2cfd502d22d7c8c2877f033a1f6ca2190272d0e098c81c514784720b7a888d111228e3b2481b93770efe1cec3ed823920360b6c8e4919901ee57b481591b5206605c403e5199a332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48ec1878c55266a454c9a582e10a6a4d1c1d741f38dea58240f6850907fa376437a960903da142438085eb09960ff437d81f903e60c3c16882d3264a03dc91d933b2d52072c8a9843922aa4d9429a94f708fa0ebe62d8cf92462087468a8d171a3633ec68787770ab60eba513c4c119d9097612e8a271575264621589909b9f019495a4da181ee1cda68acd15047a36826dac53b1b9d050608c814096df099c6968db496c32d8426084c516dd37b62a58973127613626eec3f1221a4d0a3ecc71126251d4e134825f1e610eee1dd8f2c8c3312442a28752877b1c941de43c187821f5441e87d91092186428891b0833f2f8c0cf8ddba60247425e0c53b1bb521b67428f531e6e3c6a42dd1b31af2208c5e0461b8c36216c4364dbb9b7e0ac42fb90ea9adb13e459d43bb84d20eea179c2f30f2d342612093d499d32a545658ad71506268c5594cd5817206b449c896c98af170413d46df864a1b7a1c8c3910c921a5236cc6d91bb9303602d8f489757195465c4ba7887251ba4c8d3b9226e004c00a8d6c884b028c4c8842496372314418472b813a1caa587c03f129a45c49954afb89de49f2355c6d10d551e4662a879082530e3c0944af583f23f92560cc551bd9250e05b8ce881073154041434b98aa250a144c067051104b6096834a8ae7022c2b94abf8b0a47ba558c3ad214903ae2e880ea816f0a7c05b40c78096031c45ac1b918aa22d254fc38f2b2922161c9888495271bfc75948cb8436232a51cd5332db511ae235967494072ca4b15496b841625aa4d4d00b241d086610c933e82433154090492189ea468248dd13b27d9233620a919c91171c74b36487987da4ac23d7c331238d1bae68482588d5f1c343848c9284bb07fc1008203142505767738e9b1dba54ac70b40b78b0a084c05b94cf2bb61baa05bc08b04ba1bac27a908b23221abc9f792fb016e57e437886f309d624840ae8c85133a57fa375c25d2d651abe2c294cf266e084c12e86af09ea464405b823d25c2258a12ec29304b913eeab7814484bb1614a7c92c704ba1abc91d858504b24fe492d823d035509762c2821904161bac99b8293258e097412c925b29f258dc0fd8013003613ec1bc9387056612b447846eb89ee16ca357c54b0d9e4fba355d337135217fc14094448ccb1b548cd45d38e2e132c501457fa05616ca293c709119914062bf85d887d7199421f43e986f636ea106c04907fa02320e6c54d25990556b4b851707a614042e984510ac65a7c290851702aa0732010c3110041073691e85ae82ab174cb4f9697233a11441eb856707d2115406980ed1c6214040e685db0bd244f48ad8563054e1a1411e85210a2e07d4293943b212225cc25e9591041a0a741f582cd0d56164c03f84eb13ee0552355d2bf0c1a164c0398a2729460374355899d0d5d1aae4ce8a270b2636f435583110dd50fae71885d308a20fa41f5913d2d3e5a5c8ce856708aa07ac28081cd0ac60a9c342823d0a42145c0fa8527287642444b984bd0bd2564448d92b5053a18342c9807301a60f5c16c83590706529403f8155144e1abc35581790dd7495c5eb46ab8d561acc62b8c590f5e3142355c87510f2205c3a5887d0d551abe3578b0f165e2ce45988b330d6618dc16e46af82f2495c58d415582aa2a3c54094270dd505560aa8a13157e2a7c5608ac71eae2a4a0aac385284e495c57f8afb15622bd40c18cd502aa453a106d69f0a02174c71884510bd2149c28b8521047a4244ac885b4839b174c22883eb2d2e46742808e3108aa03b40f581f10ac65a7c89e8517041a0a9c27b91751ba20732106c5210a2e08342d745018ba611441f5919d2d2e2904b4b85170ba6467422883eb08aa07ac11e8f6b0ace14840fa8527287638c403980d307d2158cb4f913d07ae582c38e8e95097a1c0c33d86850c1a1ae4280919b06de58ec1ac86af18c628e46088bab16ae29bc4458cba94731c245358ba716a62b846068205048604f495b46af8d5e205c7a092dd14723284a668bd89e832b8454b8ae50e8f233455a46af8e8e21d43578b5710fa29ba51cd2dd0eae205c51c8b4f299a2c4a51cd65d2b9914066c085011592308c5e48c65040a3d02280ca4d1462299c51c8a6b070a14026c0cd810e221c2c65d4d8198761c2461f45018a0218dc2e08d81247d3dae28b83d3087d073695a81cc9eaf060c0aa85149e674ad41714e958e425142718c5d3233a115489e81eb1c6246b48ea4e318ba611441f4969709a537262a585ae960346946f98590937b011408796908f530b7c0d5934480ab3dec3d48e9500aa408471847a980aa38c4135901b1f0d01567c287a91b923e1c5808e95137a09841338f331eae161413e94e300a93d26048803101fe0f6ca3d4dc9960209ac74a4b0196023f847c24b019f0a2c047a48073047e372421d8f8704c63ccc49f81ab2669372629e804d1b920fdc7b591f1276a03dc41d80cb226a027c6d684431ee52c067c28b011e9308e43d44b019f023e144de8f490cfe19740b88b009b934ce47c3914d0a3220b41318f32937b3dec6e48e95137a09ac7c34dc99b923ccc14f8f65809a3c9604e944f09ee031a6e4c9bd04c63e1a4dec9bd1c623e143d482951f0a26f471885e90bce08e429e8dc91ed6159c6d293770efe1f6c4de8e3105be27442a688531ec937267c289bd1c62) (ReplayFast.packedGroup 6 0x174e5158b4b08b62d4a0f6c1ed0ba533560f68cd49b2307b46f64d8783da53f2473c1ed11cd23c60f688f09aff07b4a8c48c383da230a6bbc1ed2555242e0f6890a91a707b446947e183da1f820d7c1ed035d178e0f685e29abb07b47ed4d4983da59ba45dc1ed11751cce0f68732912307b4448424983da09226a3c1ed1b391c9e0f6872693c707b44f1460583da181249ec1ed1279139e0f684e69a4307b46904d4583da57ba69dc1ed209134e60f68d869a6b07b46cb45ad83da16b2338c1ed0ce1223e0f6888e9a5b07b48324d2783da58c2692c1ed27c1346e0f68d7e9a2f07b4b214d1583da436a687c1ed220d34360f692f28feb07b43fa4d0b83da372a0e0c1ed0381270e0f689c29a0f07b4a8a4cfb83da3a0267cc1ed2b5506de0f681b699eb07b47d2496b83da25aa528c1ed14a128160f68a048fbf07b43ef458783da161a2c5c1ed0b1533b60f68fc2999f07b49e746cb83da1b2a62dc1ed1a4d31560f6900097cf07b492949fb83da27ea336c1ed0cd926d60f689b497bf07b48874bd583da4bd25cbc1ed17bd06460f68190970707b47e94b6f83da2e0a594c1ed1b4519de0f68676961707b487d49e583da27924b6c1ed12d925be0f6896e854f07b415344d983da13620acc1ed02b12bb60f68ff8957707b46bb4aa783da48f2552c1ed1a1928060f68d4693f307b4936499f83da59824afc1ed2b0518060f6860092ab07b4b2c491d83da599a460c1ed1181181e0f68606913b07b4971470383da451234ac1ed0d29187e0f691408a5707b438141fb83da07ea292ca5901662cfa010caa118d2308c5e4802115910ed60f68e3a868f07b40d693110372267a096c09d113a24fc11f8255068e187c1da94050a4204844a4812d05b10ed644e893f013a0954a028521047e0d1c30f823700d616249ca4347a80a148404e82550a4a539c1a3836f06ea2524b36891d076a07a40fa852a929307b411b966702224f8a44ec09d1bde24fc12c486d99b23384626906b16c921ae0f695490c011d960598b1e8ec3296463e8bfd18f60bbc5cb4755840e3572380c6f71a751bfe8b58e7683fb07b43a681fd0ea91bd61018ab8828f07b40458146857b005415e93908917122c24680548dd736948a891e88d572c2c1c1442da59e35e44fc40cf885e5a3a052c42d014a3d549c68f4b019e09ac1318e851e520134a27442da71a3d2c0528f55087210b2067c6ab019e0424088808b1c5200d407b80a51eaa3d4c2f0900f23e23c6c7a682631e520274462827d0472229412a8da522ca47a2355c0a5085a3d52067c0a51eaa033c087842d84d63a12067ce29053e03dc0528f551ea617846348ad3019e0a6c2168c2d0dd63ce2216c0a51eaa14dc11c91ed1e35029637a80a51c521c0437f86ab1d0a00ec7a983f9085a3d347a7823b20263c6a380c0a51c5257dc37a46ff8dfe0294714808926be1bd237fc0a51c520f4437a40a5814a3a14355d2990de9029605693bf014a015437a854d0d563d3c6068f4d0dfe4d4427a93ee8dff2afc01880ad0bb617a42f38c7910da47a413e856704721b0e44e8da48d5756241f840a581fe3d4c37a854d0a7a00c405693bf014a3d348dd8c0d0bb60fc47a740a583da3d4c0528f1b131e176c52893ef0d561b0c4b78a00814b1614139934f0ace21ac05285331a864e2237dc1ed028d187e139863f1a624dc4a4f82350c4e187c66746eb861e0c5c3758e85040e0e5417182d9054a1bec5ea8b470566300c0c081a10ebe1d843dc87c723be0cf237dc62727fe1bd69c68f4a8dd707b4139826b04c23d5479480b70b0a249417182d90c4a187c31385af1bda0a541a68b288a5707b487d823b047207ec08a9335069620b42929531013a148428c8529139a599c05f82ff060614ac38186eb0e2e258a375c6c70e3a18aa36cc6d904ce09ac85146d99e2e09a477546ad83da1baa351c68b0f8e21642cd894888fb0a94aa641df840206a43b187650eae1d240ef8172871f2b7c5708a85142e53cc57243138db21ab2146c28d26c22a9c1898abc851b2f9c57941f99c0e2f920fbc1ed051a1a8a0f6cc5b043e0e3c11f81ed2c120f4c28b81f90e024a44215845528ae4cb41c786ff0dea4844024847d03ee3e4c269895f097511f61c781ed2c12316c10f84f7252208fa1c9c65700a90e3eb04847d0a9e07b41c783930f424ffc00986fb04aa25546a48d2505a6097c696495585a62dba23ec47d12aa38041c7839304d6098c6a293351b2125560f69609266e4ce4552447d847a11f455d895519ea07b4b04826b2c5a345a4aac03518b601644aa821d0e6e1de407b883d27e2176c9924abb83da5a64b04447d88fa176c37a87010bd64cdc4aa802f18b608743bc883d27e258240268aa59a8a09846c849558a7a4da237dd609009a004c1c7839304d6098c12a8d2488fb5824024804d22fa4c92231c547161d0ebe1d680911b2507ce4aa8aa515d907b6b048c5b03f21bd40f6850907ee0ff40f99337086e44940098ddd075e341c67d857d1a150ebe37a81ed0a1258241fe81f3253245f499285db086e07e41fb9125002637749f590f9266e0ebc29e8dd71a8a378c6c880ff23b50ebe62d8059075e118c6a243af98b6156c2b7898f107603fc89a8d3527e634e20f9d6090dea07b428483fd071e1c040fc83930bd607cc9928dd901ee)) (q (ReplayFast.packedGroup 6 0x47f428c859907fa4dc416d829f052a08fc12b82ff15821d022ccc4f72c2916568b083f50ac6366a26bc29f003e4fec1748976899f1e2c1bc82b9049a113e9db893e8893054ca6a417b8bce05ea1dfc1b5017e02e449c896c873f1ae4362852a82b708cc0ad438f97aa055c29642bf93de2a445be41878302090c1df40dd8d4e176c2d9859b015e2ae491087c70f1a0db40c38a17019a0e3c059845b04de3ba456c82a304820e0c07985d723b254e47b68ead2a4e4b4415c80dd045e241c31e867f0a0e27ea14cc23d0df5061e2cd80af15720db491087c710b21acc1098adb0c2e2b8cb0584d1159102c6943876c815f02c45968a85053202bc5a79295169902c63f680b1065a0a640578b4f0c661c348cd829106de2c1c59085c101b2090c13c879d06fa0e2c376868d16ad02c614e8b52815f2cec8d3844f05322cb4a13870f150a0c5c1cf87c90eae165405794c916261d542628b4c815f113c51588291696036c5968299150a0c5c3878595240602b426794dd03d6079ca13839f0f8a1e4c3e687f70f9e0e1426588fd07ae0afc14a8b070b8a21942818449015e02c410f82410486102405593b7022e3ac4589863502a2088437687310e5a135c0c342bf8996133ca6e81e923a6079c3908b2d089e509c14c870f150a0c5c1cf87c50f261f243d58829169628ac47d82be8b2b132c26794dd03d2474c0f38721165a113ca1382990e1e2a1418b839f0f8a1e4c3e487ab10522d2c51588fb00e60afe14a8407160e17144328503043e09041218b21057e26542a68700857f0a641ab8355054a530458991511d6248ac15f84ed08f5133e267844f85320a7c5a98a850c9a132c70396b10e462d5c2278b2c85d318742d085a70a461ccc4f5429996aa0ba42ca8b3a81e3115407882988b2b23ec26885950a3a16842d385e712ce2a9a2cac29f14560a5458380d9277a085459684d1150a081438e8b5704a20da43e284fd0f26165413c86e326051656120824316424f547b682cd0d35133e41485d285d32d541988b5516a62cec2688a851e9e2cb438e88fd0cfe133c67b8b4f16260c444ed87c9102e1eac957862516ae16cc17484c116990ba683682e9247e41bc2ac85f70b32165494f46618b365aea227cb3b040e2d5418b922d0f92218c3538b4d0c2e131494a833f169e2c4c265832322a241c4083934886271c2422788630626198443b86e72bb9113e384884f10ea113a7a7caef16752bce33f8af2961f14e45874f4d8caa00fc4a692670efa1444424934c9e97017c0308d24857b031405e82bc9e9359b433b9563047d3d060339650857b0af40164f2da65a19fa795ce2304d2385a22cc05f08b13ca6a2f8425256a017c0634df1853e007c6f84b85806a2e1278dc2df06ea2802759d45f008a2904a3b810d0e053a3e7fd8ff509123caa742d179239e3a0604e92be9b233e347c845d9852617626b8c4a91a0d25ae11f82952ac50a1e143896b2d9d353613f825492d7172c07a4941821225aa476c29f003e24ea123c271048e25020b3c28129d901fe03f816683b701fc0ed482780fe209a41cc07f224d145603f85148ebb01fc3ae483580fe23b23bac07f262d1db603f876c8edf01fc3b741e580fe0792398c07f0e611dae03f876a8ddb01fc37646c780fe20e235dc07f0ee917d636386bb0a5513961fe9614884b018495a42fda6b6311a0e1c2fd0b060a7c00f84e50bea35341fd93e503860a7404483832456141c1ab82b9276e10942658d768387179c17e8d4d07f6070c27788349a9b35340e191ac9a9b160c14f8473039a061433f85f505fa3fc427e84dd23220a546bc961327560ecc14695672da117d617e85830bce1bbc2718d712b42115c1fd85f485fb0a7c0e681850b0616d49b1912d08e6100c203823f00de24f427282fd054e138c8cf837509f90bf611f84a91556192c22682fd0a0e07ea49ec2951a9920d649e93d888e7152c23947338d6e3642337c331053e007c33789730b4637fc066466f853e19bc00f87328bf717ec153466f8bce19bc14a871b053e08e47c588350e8919be3378331139119be14f82a70c7218ec11580cd0cde19fc11f917509a2517a337c66f1bfd38ee00f82489c6354dc26c8dc29b5b1b3c26c92969a4f1b3c2d948b580c2017c45a4bb1838a04825d7d40f26ed15163008d272396129426f852a878315141e0467d899a1c7433e43d981d225ac1ec42fd86060bf411f42f385e62192339c5650ce52eb605290971ea12e8e5ae82a697174b3c1514b73888636b2584cb7329c211da47cc295046d147647c851c94672ebc5c58a9914662e8c27b84f516122ec4059906b09d62eb25d7cbaf15320a8a5d7ce31175d2e2e14e8b8a9c631c8c54c8a33065a58ec9658b0906fa2ec4a798bad09d62e8a54cc29315312f361888bcc95332e8c718829f175e2a6410384f51762166c1b484eb24aa2eb2718c29b05262e2a714c30f2d920a326d6cdad00b65002703c4cb25f5216e42d87409c0308f487c4ded803e0a8c4a093f69bc73e241844285850a0a8a6eecad31596116c50a4dd9ab46283a6ebc26b13151cbe7a1872e9b973dfc1358e8e9b473d0c9bb803b1c2917562ea82a29b3b3a5c95645d58baa5b8219ed163067a06045b14d11a8be08fa343d377006a34420b3c16702d21a1a6cbc1551ae64a8a6c9c6d11a71) (q (ReplayFast.packedGroup 6 0xf0a225c4351c9a043c8af4435a0da10d4837844b1b6e3e7c1358ed50c22417c1318fdd04d2027413e904304aa0d04154850d20b1184646288a8889710d4837861300e636dc7cf840722be098c0268fdd04d209f47b39042886b073421a8ed501fe00c40398db71f3e18447ee88c5127e417c5b992c120b2251475544359b6e3e7ca018fdd086a097c821443580e636dc7cf81070a7a199c99c9051006a500c7ee821728861f4c3ee87d5226a44e439e883d26e6416490f9665088237dc82f8583086a112c2da931b0d95199e94c84068c27022c202823f052601bc6d2861320de09ac76a81110212098c7ee809d00da095461085948c27022c20380b71fba4a64308c2611da91766387866710d21f3c491457b99b2060c9d6453195722b942988ade8adb1c3c3858cf08a6b375c4c582611e610bee1f895b108a1058605c89390fbd04be09795008193332c04bc161012e141c27e804d2ad6454c28c851722aa4a6488e830d019251bc474819126ca0a7c17d85d9172d0bee4e0840c8193013493c869905f60324696809905f1025e0e581c702c2454c28c91770a6a455494c804d223a493418684d115f613e404b80a504d23dc47c18e2f0af63da204bd177009a025c2b690e31cf643d486a857b975e33f22b6c269211e42848438e5f0a1b110c2f096a319f9025e0ce9177012e1224a7740978a1a513c04b856d212a097c804456d99521aa41318fea8a1b03dc14f88e90a1a15b42f08269212515b62b69089283642022b6c6a91975143686590e92bda39ca04bd44f012e436486590e91ce61a6c8044097812e20ec4228fef0af6178428685590ada185c2cf40978c22435c8648e71012e401a308c57b0a1a0eac2ac87730c26184465e450d84c63ff217dc6fb05c50586277816085f30b8c1708cf905f20b0a0b0c0cd009a273c026911d2ad64d94088924d12da143458584cb02c20bec17f82de8a1b013488e840c861b0fdc92683f70cf20c3466583cb0a1a4cc47398f0903a2118a33cc3f709463c42231c0ff14ad103637d823e861b0fdc4d2924d079a0f3c1e59615199643e428b801107e6128c186840d04d63872206c5e104d63c2c9bb8779290620f4750850b0cae08e4769430d84d63c1a0e6c6e51ba6118c0e691ad047a083c1868089081a1b3cad6440d839a118c8d6879d011208f410785e70e420c3400f840d0b52168c4b98be72b5910360e68463235a08543ce808501121b941ff823d041e07ac0f385e70e420c34ad6912d26c654fc2ed801f0a9610344f293a9171e31e46ea8b1d07ea36f4962890688c707343ce830d08c6466c04282a30dca0ffc33c84f50d9e19fc3b646798b665864218913d07ea18f433c46e5abf2073233ccdc312c9118e11e81cc861b073411e81cd2bf21b548c8830d0b6646b41078383038607ac63c85e70e424d8c1ff955109fa34142579142861b1b54482879d2322007c27b8437086213ac1c183ff061a176c2d491ad0e42179c2d181e903d625cc54f8c79112247a43fa8d4f2876154c4b7834908c637a42e6d6d1248a493c6c744639bb2108c146430d8daa1e748c884f707060cd421b83ff09d610c448281cd05465864691913d011208ec6a7830d093618f49cb84630a1207a40f585cd0dfa12bc14783410cf238a46ec84228cf337a49c688088b9b11ac25b94b708f5118e04483830de21bcc23582ad296e4eda0e6d6c5080a101c2e687210bce10dc9f589e50ac607349d986d517bd073620296c5080e173421b91ad03d6179c39089e5052a073463c878b047e10143ce91912d8a101c2e68437235a07ac2f3872113ca0a540e68c790f164ea42b186f7041e03340f393eb0bb63f3c87c8b8f163a02943d38dd507ea4e6c2578bad0cf20b8415284631f5e397c37290a08f4f5afc20344639e9a118c72d4679a13a3ea484c8ee51e6e39622e6d1910f3a0a8c33c85cd09ea56c233cc79d23220a8c3d390ad0cf11e9e3ce83f123220a8c89e86cf0b664fbcb0c8dc30e6618f4ae046798f3a0fc489e801f12ca1c74b31889f0cf225bc2c295c08f3b022cb588407086e4a023c5d1e9095e1baa3b6c5b31a4e1b5460e4733886e0612231c16b08c5033e02680ce8e5b0fb44a746378e3644bc2f5435d86ba2abc31b8af88e0324b449546e7887e02ba21dd32b0efe00243d3438f88763a0c9c68f3b253210ec741938d1e7610e49c68f3b08763a0c02683cf271a0e3c79d443b8dce389c21d826b1e8d1b9e7a280ff00e64e3479d826b1e8e153411f870123e23cf413086e71e4e0a542f385e91b12496a380c5db0dcf4e3479d826b1e8e15341308f27086e4d42362c5e10af2110cb5087e31066001cb52840e88771b147a2853d0a9a0124afb86e7226e10ecb4d8e828dcf0fe479e8f450a7a1ddc3bc9135107a4ed42ed83f11e7e08ec9f98f18871f3d1c3738e271e8a17841358e83009a1c0479e823f0eb201bc1318f2704d2513c49f94fb1e720e3c6d24701a3e2098c07b944f1e4d1b9e7a3804901161b9c1358e828dcf513c1318f268dc717a46c946c5a71a3cea34dccfd08861fbc3f1461d84564ecc0e145d3885e013404f806f0ace085ca2080cb1282062c0888dc1052627320cacb1d032a347c299825324c5166666582e323fa4fa428b85190a36265414a823f0b324e8411b92d500364a4a2ccc2e327d2) (ReplayFast.packedGroup 6 0x4a54533441f8a9a374415385e90bce0a7414a841f1a6a5a3220fc23b0aca15346e893a9083e4fa42029137002208dc7a483011b26451a20fd12d0a9a16d434d8dd1061a36943c5806f2cda0c0420f845503e248ac9889397228d1e761d091d887a315341e683d103990fc68c392d087a316cc9f4960d07a2007c2a693a306720fc4186881b292a548c33b876d11e90f462a683d11036548c2d885810f3a1e9c6d686fa8f4f0844940479dad624a021e8c08b07a11e3e04e95808e7b3cac13582671cb917d60d185f48e67043c066448d820e12341c741b9808a3a04a0b88b503711caeb0c93ef117d17f618b865f15ca185c56d456d873a48242b644b58e3a12d22b8c6f705960c2224ed057020d106e31d941c876f380487c8e87076e1cac9908575139200bc1fe83cf0f42146c266850509ee141cb36841b2b5a0b7c48c8703021627ea20dd0f91d0e0edc39593211c0227242ba83fd0a0a59b401785070f42146c04689190e050f7685a82df05c627ec15d8382876f0edc70084bd1d0e3cb487c43b79c0200fc01d84bd1d0e43e4000802f0c9a022c1fc801f1d1237cc33f8e910ab2153c29e8571107644d41ee9129093612742218e8d1d1617f4b0f911d083614cc11d83b68e5700fcad746e58a9e17fc47646c98ab24a72362c7930f72061a354cc81184e2cfc8358c7a8d37160c36a85b48cf3041c72882691126392433c8e270a2637ec7254513809a144a33cc8931ca209a47248667813a505c39393328c0718fc4b041f9a58a07e4334453790d611ea289c4390e551046385878f29c90bd627b9136837b57ec12f82671d71000e001841107fa0732001c4110116000c1e282f52a9610441fe823d0006153c33f89e7078a146417a83f901161d04216968b010748e44ca8b5b235a09640de93f88007199c17a823d08220fe433c86030d36020c76580030cba144c167885a8a273b7c8b4883b227244d42ac83ab0a6e3b844c385790a264a7a041c2f50822020c87b869b0cf201241fc808b0372098c7f386c51fd106e613991cd013a06b40dc8971005a276413f861e8d37180c33c8667047a10441fc9047210a3ba429e865d1ac643dc41d908d226a4fcc11d8fac8c0719e4333823d08220fe41359047210a00ec3014679a13e563c2088049226e0bd404584f72a25199e20883f907fa199c84c909b290a420c5fb90f717c245a4b50883e8ccf10441fe804901160f145fb944f196513567c48a3885eb08f402482f505c6153c26a911c87ab525422985fd0bfe1a2217ac41107fa37fc11e80a505b210441fc83fd047a37cc024867f0a9e0f54228911d224a53448a9808b1d0a199c0b6964b05ea120c57346679966243430dc439289d18662d591368bdf37cc1db44d589ea371a17ac2f51dc51046024932d24f6012427b83ce863b083c0fd42f584d64252001ceeb1dce14e4765860d13020b6c15280031c2e05c49d8803511324c24983877f0efa1de418f855700ae1cec3da883d00fa0c74b39820905ea4c5490440039dce3b2c58c8edd0c1a0b8c29c89810bde120477195f91322310c7748ee109aa15e42f0850b1076210c89c87810822000c10e45ef9dce3b2c58c8edd0c1a0b6c25e867f130208ec74d855b1106215c41d85ef226a3b8c23c8c7f09360fe44038ede8c274f6c308c2692919116603284588c071974a5c456182d6123c58745458cae52e21e0c657078114363b7879904f114067e68ffa89af1584280444b88961ccc26b44fb847a101226bc44b27d20612225c29f0b661c9c04582d516d90f0e1cd83c309ea1b5436486cf2c1a04d422584d72cd619fc25e919b0041112e8cd911287871b5413986bd0786169c2d08ba28787084433296d504221b5436783c312ca3ccc7a582e287871b3c8cb421189ea1b3c36484352d620e6c36a82110786444cb35829f097a35b46318ac9027a00821e1c1a3154e10d4b58829f078632aa21ac1cd01161b5436486cf1c0e084c21a85170a9a100c3498ec0886b1b2470384f5011613e436a82730d9e232429085290b06536421a840327d60b8a21ac21309f63b021cdc4f50d9e0e6c33f84f9086a112c8d5953f178631aa225c39b2d6110d60e6839b89f2112c36784350c223b6c76b860307361b543538ecd0a1a3b4c2f784850a8a134460e45458a72022c30d8e148a1b184421a8ecd0c060e6c36a86c90d9e151460e84cb0a1915167658edb0aea59ac2a28479071e3afc02086188c230334301808b2ade4a641cd93a309da356c20181a3233a0512301d331086a0e6c40d86d50d9e13b48cd8c630c063b2c05783671845180e9b2847b112d10d625e839b0daa1b2436784352cd613e4301821111de132c21ac61109a210d2308c0ad07361b5436784f90a1a180e60e91aa8a1b0e6c9d184d30116141c760840308974facb06439b89f20e6c2d085a70daa09cc35e82a726362d7436782e905c60b6c9f58603024a4b7c201439b8b42169c36a82730d7a0a9c98d85e70d9e16ac14f86c92662112c27c953f23563b6c7658ecd1da6121427c919b0735112e27687f4886b4cc436a919b0d9e13b433e84f504e61c4c33f8575232e0ba425e87f518c639d401043c38b6618fc6679196820f041c9c69050820f041c21a8e4d00921e8421a8e4d009207341e1915f1e4a22a21e1c4351c9a043c76a844b016e)))) (q (q (ReplayFast.packedGroup 6 0x2846a6468780862e12338c1ff0de9197e2c58532871b2c5c477432f865e0e32261c4c30db907b626881ec8cb7073400e4637aa1a19c229dc53b27a1181610d8f968bfb34840fd45fb86b22aa22f1c6f7152517661598dde8147028c6bb45b7840237922b2c60528b114c60328bf286ff122c68e42c186fe28ba143cabf003e0e0c14383570582114437b8e470a3b283c0f9845b12b113a69c68fd920963e742be904c89bf0acc18244cf899e0e0a1aec5e90bce180423d835d19f5133e1a282de835f06bca8644a18fb61fcc3e890b3237237dc7fd449f9b864a5c244c5f90bf50fc69328b5e876329446d6435d89be129415342979ae628d20d4c0d701aa1c920c6d22106d649d446c40dd831a0c3c14b919b017e02bc06e965d035201ec50b8ae115ca1c242cd80b3246e0dbc55a4297835201ec05f835d15c9037605f81a915ca01ec57080dd03520634187807b15c22b94384919b052e0dbc3a38a9686e71e4caba418d83522b9405f818d00f60d7606e8ae0831b2b24577807b15c206a4572870915c62b6c30b818d06ba2b745f592e510c221641b9835925d10dce965818c86bb469c564418d817e02bc0d48adb15ca2b8c30b807b15c22ae42cd8934817f2b2405f8ab915b606a457296a72322469c2778ae3097a2b7456f86330d160b740eb88a6817f2b2403d8ae103522b943848395017e285c471845b0f922b6443188292d4e2b745f58ae315b618cca8f83f10bf902fe0d48ae506d201ec1078ac915c2022ca538293152e586c55a818d017e561430292da817f2b6c571839503522b9403d8ae111a202fc05c896d127216dc1ae890717d6553c9ee41d786b24b2a0e7d255039e23720d4cac900f62b841b98ab90e2213e438b80af06ce51243e487cd102e1f0c0d496b10116381c27684bd15ba2b7c56d8183105e21cc6d78aa3156a02b490e94c483530dcc55c807b15c213e405794490f9a1d9c3e48863102e0d9c1d88ae30e22285c0599571112a20a456e8adb0c660fc432f93ad0352075c244849e86e701ec196829b142e2b848cd835906e60a4455a8a9705de13b456f43b189f2529c2508ab5015e01ec5708a170c4a10842768d6f15be2ae40c183b0894302bca538a17030201ec57082f115720ec638893ac85e30df49ce407b853a2ae41d88ae30e1e0a7c50b85db00f62b64b3e829507a22a5c06c8ac91052128405780cd0aca0d9c22e922510064e343c093771de501ee14f8a17157208241d88ae3099e062418793850f8a1e4c1e880db08821c3c2ed829509422a5c11e82f1015e03348db824110621d0405992ff00b225a49f888410e760b4487c807a899f0a7c50b80db08822ae41d88ae30e1e176c5648295152e128405780b306ce588c91287c90f8a01cc40b8793080e100c8db84bd09960f5c8f48add047e18cc91f830f030a1764acf8d6889430a7c50b820909de13e456d8adf15ca0da430b841087632b2425087211572234421096a709a2406428e93c3247217ac0578ae50c1a1d342e485c706d614c41d8823d0d1a101c31b8ab50a9e22aa250c30f1592108491c882a884313440e643f181ee2ae42ed95690bc22b2421080af28921f1c3c684c704820fc457184d105465b7ca9380111ba50fc62ed80f707e1108607b85db15925a9c57183f191422b842f08ac901ee55c44148add0c66193455c8a97259e175c07983d707c2108411683f1287e58a412084a1106e5124471830f015e133c57244a183321f243e388170f1a12840a684c703f6083c05744c786ce02cc13744a197d61282210c64d120e2ae410493850f92205c07b8aa3152e0a545649571259e58e41eb8add112a48fa178ca17152e140c56c41898e420a7414a801107a2131c06485eb247226542e3818922f21d04483949f04ad06260c4804f07a21c8426385eb0b8e004414e923901920bc44f184e927f10bc6b3e85db05e23ab448382cb115e28e49fc84ef084106261e88721098e17ac2e385b900220a7414a8ccb047e087c064967d053e062489b8013252620c43a084cd1d5a0d645718a17152e2ae432d969d22fe588a0c4c3d10e42131c2f585c7052a332c06481890a9e0b8c16f94e310621ecc26685998d0e244a263c721052a062414f801107a217ac91c85092b6a131c2e381e9019a153c25c8beb121a4814041913089d347ec0e4859883130f4491c829503123694037829d061a176c178967d0e423a54b3286eb0b2a17acada86090dca2e9449d84ed079211ac85a4189847e01246d9401183121344a53882b0e3a18f4b0596a70cfe46946f991f51a02131c27e801f12ce178c0f3911d09d2004420e8dd4899b1ecc75681690a690f2e148823683131adc29f9615019212f41dc84cd0e3a0f341e583cf0cf6146c2ba80150c5a18fc2838ac915423194631849f102a203424a813d015e3c6c0c446b78a7e19fa1e8c6b707a217a42a685db05e21e2c17485b524a2160489b8011009225aa3c5c3310d6f1e2c1e886b7052a153489b801324de00bc9a082390bb61f8e0de948305d91f7ea418e9a8d6f0f443c585e90bce1f7c4aa91fb0a9a44dc6e3804927661adc311823e8fbf1e2c9f482e28ad3179c153856906711e2e1e892270daa4d8c896854d0bb60bc420f8dd1054e44dc024823f06460cc4325869b899607322b2c0af0166559c50b8a4d14da) (q (ReplayFast.packedGroup 6 0x139a03bc71312f5003e63180770ad6003c61a822109a233dc0838bd906220372110c00f194e088406e400f801e3294965837d06de0a446548c070a4e28ca110c513001e318c5328ca508b632544148ca1186a0c5c110456b8a26003c6318a65194a116c64a882919420c3c196833101ba30d465382218fe20f5c5c540778a26003c6318a65194a116c64a882900ee0cc45f54077897a144c532800f194a116c64a8c63137201dc6ff8d011be65a4c69b841d09f901de289800f18c62994652845b112a3252007c51318c6003c0c4829d00ee12f411084070db6249c0669567048a5b4203bcc6301ba0a7461a800f00ee328449384cb107e329a110c189097a101c1ff80851b562fac21094d080ef144c5328209001e062463189b900ee329c14a87af2b8a03741748ca926c609440fe87c90c7e1d5c5ec96b500e61d5203bc077023b0c5c06e40778a262994104800f0312318c9c287c909860372007c5db0a262994187832d06620c8c06e8c35194e2f64102870f270a1f243ab87ab10c64bb40078ca128ea591403b9482801f1a8406e8331194e0c8c5ec832d186a0c3c2898a65040a4e143e487ab29820a9497687c50f721e4c43181510e1e0e144dd80d904421cc408e856b015e57c40c392ff02fe060c6038077001e328c3d2890f10460b4c7f98dbf02d601522b5cc63041e5372289c8a1053e318c289948909965ac2289c8a1053e329444b80af18c610d444f829b186a51243e588510f8e1e343e2879301ba21dc65383172be202b454c85c1011603dcaec826f0ad6090440483df192a46dc2658e0724625ac420386790dde144c720480990121012450c29f194a225c057829b186a51243e4886301ba21dc65383172be21c3407b8ca127925914af687f0913f0a7c6528897015e318c14d8c3528921f143c9808b243a2a6444f8ca9114220840e88c9491432a6412082432a36301a44fc29f194a225c0578c63053630d4a2487c50f26037443b8ca7062e022c54c85c1086a1a9cb0d8c072476034c13c84fd04824f543ce8eac912f0a7c06e829b186a081c27c8ca929120da42779255194521dea538c628e3f54c42f546818e3e1a02435c7811a5519460878e808aaf19442ab92668877150c0b5843b170121a658e800290b7071c8e647f1840e57cc9c243e3a09e022c146830f07c61fc42ed8ae708b6330c18b8c4087c708ec044808b003e24549db83e3287a1bf437983fb293a0c2a3f8ca7714320c5c52746a1852a28ca305cc2f06d62d1a2c7c4c5190115767a592b48a931464294858329290eae4b182e2848b32fc4834185886a061210cd07720f104a69d28cc4818f09ac305408d8ab615647df405d92a204a44da40438a921a2487a86a1018e15740248f170076010c86a83ab047a08ec7e5805d2026438c046801f256a517c02a802d2812045c1308777202a163c0d587f0811b0a4c6bc824480873c5c35080c70aba010c98f85170a3212ac04692b504c240541498218811b1a842ae80430d124c7c28b9457088212ac28c830d018e012402a842b21c644f4a048777227237dc80a808d0433086445d455da71a431a2a4c0c70d42207a063c0c700aa00fc0318fcb00ca435402186a10aba43d43448cc724ce357c40340c780be018400d8549021e031a2a4c1af0db1010e0218f17007643d411e878b0476574c7e54043808608f4350810f04763f2c34490f521e641d43c5867f1b1631ac41d842f226a438c9f9846121a9010e87a90f3218e010c2a487d10faa20f411d8fcb279a08f483a46a1a1ea1a8486380430a924d543508d29218d1a8611e907501160ff423090f30f16435487a86891ac620ec89a911b04763f2c4038889130a126c80190ec8d13150cad3434f869e2c7221ac435053e5864344808b086e10f4201808b0d36084c7604689853e16cc21ac43501161bec367854b053e19b616982732c32348c336862a89d3323c18b8c2c89430a7c54d8b8d062e2eca228c3751a620acca9a823521fe1a8448143158d1a593a17dc0510d1103d670582fb030a114c22880ed10d221ac2d983ff08064edc21e80f509d63a1c228857508060d6437e845303ea4b3c21682df174a56e427b94b704760c2c274836f10ee128442d8315147e28f451d8a43251e289243bc8771466337c6718527183121de5f695d31e3d1286743964110ee2fb432b821d09421dfa43bc12b05fa0c540598b1490d7114436a886885f710dc17d486990d210dcad84869830a15d44b24861852228ca340c9670d01216e50f8a231422149c50648578ab20fc629e83f0908b179c2f948418306145241fc317020d20be910949924352036026878f13ae0d5a404c0c90805144e73085131f9d1fde290925c8feb156c89f929c8fe715d470847ef9a1a2dfa3f6cdef05c11e2e9758c9b020d19be14f801f0e3619bcae84545a862251a143c29f2b1a27d207ac08b010a08ec1688047176207249fc814b0842245436a80f50b66070c14e829524de241c27440f58296048c168891527f20b2c16b84310a0e35fc55f84e9050e0a4407a84412c821e2c9c6803b043a1ddc3bf8779226a128441e854527da5b1a2a2cfb70a8a3ec23c5d38d0e8f3bdc5ac8ef28deb09a4ac740978872025a224c4c1089107de2e58df0814302840fb463b8c761a0236ec27d1a8d029e2c380a68d6f) (ReplayFast.packedGroup 6 0xc440bc92af247e00cc85b4413984603746358c490c1a10321f6cc231b5231ac00780dd040e0a7c63492090f8e21644e386e71ada13bc6368c670c2e4b620b9c455184648ec11e817318ca36a4a4983ed162e041a1f6c07301ba0a7c6348711097a05e49248bc9029a0fb46a988bb09c2313a0b9c4c9247601cc61180dd040e0a7c63492090f921d5c4cb841302a631ac38e908b097a003c0bc8173027a2f2409a86e72cda0a4c043808104761b7c6ce8cee899348ec11e80730426308c06e89970dfa1bcc11d8509097a05e45e48307061650940f789f10566059a22ac21318460374074845503a2266c26486f300e608ec9628509179212f40bc487786565ada126c24d13c521b606e813d015d218614f8bd30b36572a419c2df0356437c4c9482f98ea24a4612480b8a2e540a23fc4f925b61a92211c42304ce09ac40582d7121a41f423f909488472f741358422904f132c74a44898a9a18ac2448dc2833f0a6c0cf411f823e226a0dcc10f03711fc608c85f113ba1c923f1d4d10dca4f0a3efcdef140a04b219fd2fd0f92218c19f4349869a0d2416d47cfacca44f415447c1886a25923a9d1e5046d05be21e87a680ff05bc03f4729815a03fc3d946ed853e2de41b38c5c8d3f29442a58e308d230b8c16f836f26891a0e1498da48c8b072c0e382d88c33046439444bf897e28822e1c87715ad16863128dff2c1646440f386aa8af71ecc90281711d5914e6369812d0d5512b6722826b1c25112e5b0844a88e309a4733444b94fa208454344458ea602921d7cc2d08b6292a178d4232781099609e838e848f131400741bd86ee445a07cc0f90341067e12382f102c64e741b7819f14f229242938860833f0bc40cf8aef1901067e0cf939d06de02cc0de8aef17f906f60b1819f072a2af40ff859b0e1248da0cfcaef167d058e1238b65037a29d405981630662099463e84d11a02067a136c3310d320ddc1e189ca84cb058c5778c7c82c709940b181bd14ea091c5b280b30d4e067e0cf800e82c70994578824716ca0db40de8a7501660804965836f0522305c51981810d1a497c06c88270f821d9c3a581a102c621f2132cce119be0994b088c4c84cb3384387824716ca06f453a84ed0af505763e487cf0eae205c43187f128ea016c0ae424789ee003a0dec0b5001d053e16986fa81bf03a410987e11afe011c0e840b5853613ac27b84f519b22d940c18c4d06ce2a645788207071633844368251105e02d43e687c524aa1d9c3c9826504da208409b83af029e037c0f2419f89d621b20c2d471048d057638583852c8a52f462486330a724ed42ac860f107620f489a8773088a20cc2e186ec8053057401481bd033e1b541ac81850bd20a7414f830f0b2656d412e83310646112c275867908e21a82225c19f02ba17a40de95b5047a00a44828d41030a08e414f85db0cb646ac44141bd866200a40c284d3005205740cf82d3047a24146a082d10daa061414a82390bce0a7414f85db061e164c16281bd0d0a3a5c22583751eda1a7427e822b0c8a1a0a225c581033e1b549f384f709de44b435241bd805206140ae85e90bce08e411e819f06460b4c4828d4105a2176c15389f9095a35c4252844b2902318a0cfc15d0b420cc40de819f047a00a40c282390bb613dc277849f05c22e9430c4683a902309c64095212dc9186666b8c628b430c8c19881bd033e05740148185053e04d427b8f7718c506f627c819f847a057401481850472179c2f4829d053e007c2ed819f0b5616842d380cd1a8246ac19886770f5a1a643418c5b0d223214441419f833e057414a81bd05db4fe493741bd82ba0a740148185133a067c14f9513005208f46a0823902ba176c0de82ed1b724ae227dd4831f45112e0ae85a90b460a7c00f931b0472179c2f4899f283d067e225819f047a0574014829f2a7e35040c282390bb610c48d58676889705740148185053a26720cfc23d02ba00a414f953f1a82061414e825d052a08e42f385e90bb6164c44b87e30b0a49bc12b8023033e0d7455d8deb0d3d067e0528d050cf2067c3504029805216143ef8512805300a400a912480531f7c44b815d09f64cc422586190bce17a41918bdf05c200a444a489782ba179c2f483311a7118660ae8295112e161493780130a26153430c815c912f13ec3ef879d112b10dc27e47df82ba16ac1e846778fbe3b9a27dd33109f2057421b93630a9a0a7c00f83390bd2179c4f2912d112a13ec26586770646192a44ac15d07ee1b6a441cf0d29063a8a354d3e3148119b632a888282bb1aa40ae84f5047a19b437d4877956e25e4559466d8a9619b20aec6a9086e0cb435484f502b920fe2ad929c82bb20fc0c2833106461aa4187859310ee09740ae83590e0a5a24238c4eb112a58f449a925508e1225656b8c9319a230c20aec2a304e208e411e883f030a0cc4354830f0b2610f44ce87052d120574b1f92d3243227a243bc4f70d5120fe35482a3086244f2354c6a90b6613e42a68185065a0cc41c646a99a4e0a643544713839a13444b246a98b6613e49a893a310361c4c11e8239107e061419682a31bda09c40f886a9171e1eb241fc71304e64e8c19c9523103616cc91381cd064607b2389c6d50b651aa606691ab02b91a865958b4924aa2d0a33cc5250d5115ae9c692b88a2715348fc422180ca))) (q (ReplayFast.packedGroup 6 0x29c014829d2546318c09781b1239607245858221024e2fa2110c4ef00520a74053893d09a6313c889412f80520a7c0fe801f049208ec097890505c504be014829f09f20f44631801f049244b4277820f044204bc23d83b505065382110ce2d08c62f8a0fec29f003e092427c912d09de0f4401485db047e528c9c0855d08f6318c0fbce872901070e2ac855b1f6105ce2e5829f00520a5c11f415781b2036c5ca40a7814e055c0a482e926c608ac01483fb02e608fa0abc0a70052599411f80a728ae145c115931f05d24d8c2b18065053e35ec014829d054e070c0ab82e28387029ca2b822b05d201941f791e4831f159c0b9c06f0289029e053823b0456029c1fd85cb05d217a4076858102e60a346cb84310b6905ce0b990e500524b142f4822b0b96029c076829d053e01946bd83fb05d2160437b801f005235d40148d391e663c6c26741738456029c14f83fb294503b61fd852b09520882053c029047e08ac0b9921f0952159c25585cb05d20a7c00f8029052a17a414e85b1054e456c6d28aed0a3616a42a6854b03fa029c07684cf1b0a0bea076c2f7014f159c255806f08820a7c00f85711582029c63c81f101da4c441a791ab1dba3b843748eae814f0a7c2b384ab1582487c25485cb1c06029c687834f29263f5a0b9c5e9005208fc14e82951b4a07dc0c7829f003e0f840a483390a9600a437b858105d244b40b981c305b60acc27186a482e70a7c12e81490052172c11583e1003e07f41ef83f705d231e40fa8309054a0c7423c84fd22860e0c58e817313da04d40578cbd2a4a303a18ec149001d063e0a481f700521bdc2c0823f052a3694174912d031e31e40fa830905660bee27786a4831f172c1748149225a07dc37b818f053e007c1f083390a9600a411f82951b4a070c22682db05fe0c720fbc029045608fc14a8da50b96456c14e82e924fe14ac7a4830105f6152c0fb829f003e31e40f880ed06ae0b6c16f9311070507de1748149225a070c0fb42fb805208ac1fb823f052a36942e5852b0602456c0a482e90b6a160c63c81f107be1fdc93f8f49053a44b414f801f05f648ac0fb42fb805213bc68b864526220bea174c029068a172c174823f22320dfa174c3450b96169c115829f003e00a403283fb17060ba4a1488d309a50d16115871500520d1411f806507f61af45b743458456169c5559429054d08ae0e6822a852f5a14a2d422b805208ac90f8297047e4f5c2188d96852f00a4115828d0bd2179c14b856313c90a360148517052d08ae14a822b051a12041a285a9083d0d16146848100ca0a7c95a822b051a120414a8345083f0a7c9c0801d28be281a1a2c22b0052535c2f485e70b562f9c171428d852a17a42f3822b0b623694660854b1a2a0bda115c1cd068a08ec1a2806521ba0a34afb822a851b0a7c00f85e30d9508ae2f495b5095e0a7c066841f045600a4a6b834521ba019414f92b5051912be20f802929ae17a41a290dd053a019414f801f0b52168c6ae8be702ad107e2f4834500ca139c9eb8d730d7e365c2189362868b0a5420f8029047e487c1a28cc0883f101c014823f02920a7c00f841e845700a411f84af0b9a08ac28b83d3095e1734115829d26c6145c014874d054e4d240ab45cd80521b2c86e823e845712bc014829f047e019486e85e9053a0a9c3008aed045611cc95a95b5099d0dfe14a8da4868b12bc14a82a705520d146cf428d80520a3411f829519810a368a89227053e00a4a51828d0bd2364c78d83b32acd0a3614e802906fe454414686e307650dfe14e8029095e1b2c2e6828d225a4a5c1bf865b1de117360148cbe851b0a34b6842ed827a077a0abc6f90dde1bdc1ac81490b5616a414f801f005213dc1c184cf202e1a741a487f302ae106c11d8567043e0a7c2ed823522260bb4193441b89ee0482176cd410912491407f868882af052414f8029047e373ca0f4149805205240ab85670d85055e27b85ab086e052429184030476106c0ab81f70b5202240148dc7059e56b20fbc029252e0b6a0abc5ab053a13dc1c1843708060214044829f003e47ac2d181490a4608eca0f86f702ae0b2c9fc929306ad055e2d58437053e16a42d18295053a052429184030476106c2f38cff283e007c5ae84f7093e154c2ed802910660b7ca5b847902ae575448285cc82af0a346ec843d17c5052614e82950bd2179c2d185ab0b520a7c00f80290a66181c4aa82df05b6052411f8085011247ac27b83831a860bb41ab4149886e00a42f485e70b4616a414f801f0a66255430382db053a0a542d5823b080610f4b5a85310b620fd45ae8953202e055c1c1814903ed1b0e11f83fb03991a2676b89ad1d9d16c62b380290bce17a414a86c28a8f108424f44e1963a0e0c4c344c99cd6110c73741eda062153401484f50e2e13240e69523103616c49d183fd27d216040f6848313a208fa264c4f5244d122e48f91e8891338541308e38890700a416f93310906108424444838052583a240c029047d115616d8b9105b1104e2a3868887db06040f241798906120402a41739bb60292073d0f10916373204ad2c508f24acc8df402182e6042c22a8c6118460374103829f18d248243e2879302e6039c5c991b7043e20840fa80d30f921eac40b87cd070a03dc1f68c6502a6079404a8413211612f436f8bc90042) (q (ReplayFast.packedGroup 6 0x444c0758127045a05cc0b28d3104b604ba0b9c29328bd049e1168915052608fc212804728d2137c07786fd25a2517c12d40eba2260c3c116891505265b2400e85210ba203ac093823f084a011c6b98f29060a137c46382cb059e542489186d90c26195c9694127a22608b4187823f222608b4075830f05265b240b281271a62532c27c812f1cfe4afc6429123121904be1879113025e0a4cb64822d03160594093817309f21eb4052816d047e4afca658e7f1d6d062e1168915052608fc95a80472d7a50c2093d113045a0c3c0b2812f05265b24093817381f62ada093c01d09d2190418791131a62049c2cd80a502d205cc41785d72a4e542412d91232366148472e845907e505ce00e83af08b656ca0b2c30f222608b4097829302ca08fca4580492862056c02f86fd05664b448ee825a82cb0c3c889822d2a220a4cb64830f2226245482784d3190a46fc1d982cd060e08fc37886fd11223acc2118ef11b96121c782412fa22608b4149830f1a21049e1ac8d3122290076a4980fb024e30a455b8153053e292c102801d061e0a54b3e84f712fa3094595838b01b21714097936d0ede1e6c3a488651b6e21f2097c4f71656060c2758c2a824f03ec88994e9061e5b244be92c5043e0a7c5258ab717de08140978c25236e1e6c3b3904f184613dc59587ad0166060409e81a081f70e14889830f024e03ec18b870f15ae059450a817315660d7c34688810f8a1ee40d88a952d92062c15285c322c62a0c2778ad083631e4c889830f01b206c456985c118ae1aec10f8633258a2b3a0d8c12f261a2b2a0b9c0fb062e049c0b28a1515ae444c18794db0566062c0b9897c831708b4182830703d21bc4af0417391c61f143c98209062e0c3c0b98ad3003a04bc91c8acb2aea0c1a0b9c3690b3617040b94165862e2b5c889830f053e0a4c569897d0b82059455994db13fe0da40b995c72a6a1bbcaf141738e1e0e74ae787c70cae21643594165862e0a7c56982932c3625f207dc127192603ec52f9493053e323c56a820709ee182c2cd9255029313ac64540fb824e324c1b48ad52926049c27584f71916324c3858207073a1f141c28b470d9a060c07d931d02ca1cc2097c01d2cf9049e27a94928203152c04a86d12822586435540a783da025614f80a7003a052404a83d11c760ffa04ac01d02920f4409380290d361084007839b014e00740a4829f003e04040b9823b0ad2022404285db005244b49b185b52752192c2c180952d0233940d88ba91d6a36f2093c1730202179c00e8149014e0a7c00f802907a20a7414a8085047615a437b8421001e241c1138b5d0c864ea42a48095024e062c0974173803a052405383d10805049e0669651041e58cc3c881c1120a0be2080c101003a029c2a68403053a08ec28d81490052108409381730317100c2ed800f120e025448a93b722f607da0b9c01d014e15342018089029200a4ad6800f024e0074053854d0d36100c04282950112146c28c802909de083c23a812f23de496c47383492a6904be75a856a824f0074053854d0d36100c0428295011208ec0a4829f003e03349c18173025d040600e80a70a9a100c04282950112052414f801f0d36049c08080cd270604beb28818b041e1e4448294cb13690406080801d014e15341ff869b053a169c28d85e7029200a4007812f036213bc1108382836311d47648ce4825f0074053854d07fe05240808029001e0a7434d8403010a022411d85a70a3614642f3829f003e176c6de8c53044211d475a8ce50a0e47bc69888f082030074053854d0806022428d85170bce052401481010be5049e00e80a70a9a100c044851b0a2e052401492a3025e040630e84ef2b5900762f48101053e007c014829d2b6a54fc1e1899d003a25cc33f863b0a32168c2c285a10cb646ac772401d805204042f4829f078614240f395b52a7e0a744ce81270b4616042c2801d2356041c772922b2225049e05381010bd21424014829f03d256d4a9f801f024e041c00e85a913523212093c02902020a7c1e18513053a029c0d891130a3616a42a592b1216a471400e91ab1e1a3bc477d8de105fa4c9a080c127087a04020d8c01f2d82444a080c12709ee049c2d5829d133a06c414f8593086213ac0fe85e7054e1a141008101191a495c61541018b560a744ce8593053e07f410086a10202029c95182950e4216a400f822b030631dc5cf81a709c21d7c1b99586840308041048b2a84571a142d58029053a164c14f899d03fa040405392a3052a16a400f86a124ae1a3c0c18c25170e30bc27085150c7a350c0a68877154107f65148a4b14c2297410192548203267408080b30d4106c609385a30b520a7c00f931b12ce134a093c3d1014e00a414e829f003e049c06691ab036207f4951842d09da138c26e8249133a08acb0993ab17c62b346138bcd2da108ae76e8ee323163baa0fec29d014e049c14f80cd235606c42f381fd09da44b411084e118c1088639081992286341428384a5076a0d7455f8cac83fb0f44014829d014e049c14f80cd235606c42ed93e52686006ca2f823f04424f540fe87ad1dbd088605393e50b0600a436a961308e64d8c85a88f883fb4f543d68ee71c2e4a6c76e41b180520f0c27e412f814e172c2f992a2824f029c277884503fa0a7c00f824909f244b410784ef07a2) (ReplayFast.packedGroup 6 0x882055c08b05360384055829f09ea08acb0c8d23044e515c08392fb190a13aca63422b81160a6c0708113021e0a4c4df4227821e02ac045829f09ea147c05b829b01c2020404384f709d6134c498899d2ca622ec8f58fd6815703a4045829f053603840878293045613d4055928b044e147c756422b81160384089829f01be22c42d98221a71a415206fc08b044102ae045808101d2044c14f84f508325a5421f8cc9016e348c24f84f701be24640554227811603a4109810f05260a6c0708441022603dc49b928b0c3e3a1c22f87fb0faa07dc9529244844313e41c64219a9c648aa100c10b1afd07f627583e882270a6c08941f79dae363c05b95588227044c08781f68227022c070810f0216044c30f804901164424abd814a83ef022c07081f700060a4c024962d265a0f4c75682df0a32538a0fbc08102260d6413980490116221c4ce87ad12a21a641aa932d035502e6090872701720d1c4044161842e04240b08111059a07dc0f7830312ae17d4a7d86aa83ef31546f141ed821e1aa20e9c4390191070611e8082823f070408f909f03da074a08fc1d3023e1bd4026861b1fdd07060e9811f012a427c7f78f650c2500de0048036823f074c0fb8ee7023e10d499c411f83ee3b9c84f8111021207f40528fef023e0d2c0e0950c83fb150c0e980031cb600d45c0877f0e76074c0018e5b01ee01f491881691f5608e482241f783a602b4053861283a74e3483d411f823e427c05b885a823f06e472d80350096150c0fb827d266a0cd410e81d30eee4074258879f023e492c84941f7837208fa0e9c5430dea027402581b912e2396c0298da110b5070601481c70c2506de04a84f083631c6c14f801f012a1ebc2f5418b9d8a09ac81a413f84ae1a541c1412f812a3ab2082c0951329020e04a95c5020a020c3908095053e59f42f585c7025e13dc3548095053e517c467412f825e025439085eb2452041414e829f1846295c5c98c6b27021c3c06c89231d5a1f141208793240d04be082829d0e420a7c00f80950bd61ebc00e4105825e0414041829d0e420a7c00f8095052a08ec91c85eb105617242e38907060e0adc159853304ae1544166818a825f05cc041829d0e420a7c00f809509ee0a540428089132a17ac09785c7099604fc9db930b0362439c21f84f50852141c4da922b07d506c627b84cb053e0254a0289d709ea141c4da922b03174e341dd4105820a022427b808302e61c8404a85eb0b8e04fc9db812f09960fec4ca823b010a0a5414e829f003e176c28384f50316439c21f8429014648ac1a78dbc83170254a0284331aaa4e34593413f89ee025414f802328d6233a097c721012a17ac2e4923909ee0a7c8d684eb2aa207a423584b7174a0b7c6fc802328d64bc2082c00f01ba05cc0418721012a0a7c2ed8295011208ec91c85eb0b92171c08284cb025e13bc1078b0903160e3c833813f271a06b6a418f9c8317025414f954b2af504be00780dd012a0a7c06680af1d5a04f494993f9071d041600780dd2b6a5544057846b04c9020e039829d031213dc27a812f07f205cc04a899524521c842f5923910560ff48d681e7087210ac1e288ed04760a7c00f85c703d250ec0828a7b1d5a025491c882b053a041ca3987210bd6171c8d681e724520a7c12094ed0106347c1c7835905161f343e287670e961e4c225818b14e204f425f418b8b6e21f2082c29f04ba07cc15f8a0f01b6376408284e10e860aec3c983570482481a097c18909ee0a743908095053e522ca2f806300c24f8c91c85eb061604bca738a9c82e71c840b2c0952031056e247843a825f1c6c9084127836e0e0a091c0950b6503ee04a85ae81c303ac889830f12fa05cc2e081b1025e190427c8123024e03ec1728ab7165607fc5f7824303020384152833b0f7a1efc40b879904ee208410f891b258a52f461440e1848645840ad8c2902a60384612816501b2292c0d18825243e0fcc2b1830682cb0e2c28640e18716038498687990edd048e097864122260c3c15993d303de048c5bf412f82e603ac0d8870d12fa17041c5812f22260c3c35383630b3603ec5f794db2a6a30a44ce863302ca30ac34591930d8d05962759492825f03ac889830f0dee1a1437c897d025e536c15986990bb20c24183864103ea087c0b281b082e70074acc41658e0e03ec6148633250a115c612412f92fa0e2c342801d22260c3c097812702ca13a418b85c10e1a2fbc12183630c821a5c61592330f7e1eec3cc86c711e618cc10f92c5185105966178c8f173a074c601412f956e2b4c0e98ab2824f1eb427c91148247444c1878127025e1d640b2804b12da0444084809b130606b4091901f0a8a00b437e86470466253c39688cd09be342a0b2c165061e04bc3ac81272226541c075921d02e6413c0e8923b050e038c07293110316134c8b0864929d20b2c1678aa70f5a28b43208617036303ec617418ba2125ac497d8879238a4e5c4ce86ef245608620b9d113061e1d0416580fb22c22adc269857a82cb0c3c097812701d6444c05b8d7902ca48740b9820b031614649fc82588317545ca4941739af202dc3568aa50a32163415995350ffe545c2fd802082cb0424088806d0e5a0d2a097c127010e0204889830f0476042c45d8113060a50ac6bf412781d6007415140eba22608b4187823f061e))))) (q (q (q (ReplayFast.packedGroup 6 0x29620abc075072a0a7c04a87210bd616e4b3e81b1003a0794385836907321f143c987cd0ece0a54353815702ba2d1c49294eb18fd055e0ab8395152a2a0c674827904f64bfc0598241043e01cc1248bc482bb0254b3e829503ca06c403a8395003a0a7c2ed825111ee2cfc0ae84c504662d02128c1570e160da41cc87c50f261a9c1ca92ff2abe01cc6378a330cf246dc41089a3043e09045fe8249847e1e749ea42338e160da41cc87c50f262cf45828b3f261a185c58f833f29d22c420f2c23303ca13d403a839503620e320f2c233012a0a54b3e81b100ea0e5400e8385053e27145308c9316922e7c63b92fd041202cc0ab870f0b8a1f243e687c5240650bc3d587930d8a01cc10f8503180a265411f824106462f5c56b8151298211f40f2423389f2088e27b8c6c80eb0a746118233053a0924595829f1496090c61881b1185e02544ca8295170e094406c8075054a088c19182c5176e2adc456875d17de05f4390871f06a9088e03a829f04920254119829d0362007414a825127c626544ce8083047e088c1c182b30e42558a111c095053e473c3c7957e80eb025414a8251132a01d412c845504c901d6119829d170e02541248c31036230bc14f8a4b12ea00741c18335101a567c13282d1064608f411c82d3176e2adcb1e863500ea4e3486290c31f6e408c7b0860f28aa165c111877080eb05442ed8075178214ec2aa82f280eb054404a85db0d0e520c10e8e351cc60bcc78e8fbb1f2a1ddc03a85550fe1099612481b1053a0074041823f055209dc9c6826d04c909de9c6905284db025414f85db0a7a4ed442187811e864ddc017914b1125099604a829f1f1e1e3c825425184660a741248251070606c400e829f13d2025412c9559010626fc11f9181025e368c21583410eee3b44154913519fa3b3a12cc233053a09240d88c31064659da128c233053a092414f89e9133a06c400e80950bb63b2c11e82390e7a00d433b4249853a13dc6114243840a2ada119c29d09ea308a115c0952471088611081b103190886110818d072a007410382510f92218c6358bc90c6a29fc6314221840e09443e28793031a0a7c1108323052a020c52b8b93047e03641218c9e844306341ca8207044200744cc8bfb18d60574a748c648443063412887c50f260a541958083047e087c0c68095172646dcb3f418d98d2063427b8b44831b08846488ad300d2058c0ce813d03fe0634616919b06de300495b824305222e6a113c4c1231106361108c91031a2b4a110c4f518d101a61988c8f044e058c1108c2d00d20e045a28cd115a501a611382d3058a323c0b18c910c2e01a4168805502320c3c1ac8221185a4bf43e48863135608ac1ba8c0115a61a34a69820714fe102c19f86310c5e165c2ce8771055d08ae11382d305a2323c0b18c910c2e01545a2813d15a50886113816306fa0dec56982211921089e1158ad30662323c1138c9109f22d14668816284570cb4616422798d22b4c27b818d185a4e74113415d840e05749c24227991e058c110cb4506da07fc3838617027a53d41108c88831b2d141108c89030606340b1422189d631a210dc0ab021e0802108c26904ce3bd2100c03d047d04569fc8254821f00a401e87412b0a487414986fb0592084c2fe40ab81161a0c191808b007a043c100803d2b0a022c3419507243a1594055811507ee153cb58862a840300f404594a7021f0744b3240b792962092045c239011600f490e958504e6084c91d95551616038c05b95072d82080408794a70156084416c82db23f613d4315421184e60ad4180802d009e0b8c6e381a3073d08062fe82b31549043e01e919b2b0a48742b280f7021e038438e92510e8102de01e82130472466c90e8b0b2aaa48ecac28565053e03dc11b8589016e043c88986730e81043e666903c816f10d43a0408b8472043c28b82010a9602dc01e9585243a159407b8213233607443d39555123a0a1c27a808b069e038481e42018402146428b803d243a084c0e8923b2aaa247407188cf17ea028a100c03d2b0a48742b2854f022a153c14c410f807a561490e8565131a153c0a3810e822b360c171410f88060f241e2911d2b59042e105837515490396265840681bf012c30f8cd50295028e14d803d042604540699555231e1e9c05180ab807a084c08a80e5231e56143ac8403080e051428b85210ace50ea051c29f01ee038406e8c6918462e4c635962f040e276c3e487c50eae1e4c13d8279043e0904962918318ca1504a3f947481172724445408799ce1784833403d847a00f2040d32d087d017681185e1204900f6109803d09ee021c10080ab0426582c01e84f709ea0a6c040863d0e3a0a7c07b808b0216043c11d83b701be01743358ced059a10fcacf94b10b0e028c467844108be044e9ab880280bb02ac01e821309ee13d414d810b01160e0c31e89c9216a0eac16f821b00b9037e99083dc8117022c055803d09ee13d414d899d0006084cb05871d053e0b8c087866b0c4e0a4c67a83ea807b00f427c808b0156084c38e8087021635fcaeb826d1ab21fba01ec23b0156193404592910f4e0a7c458803d05360a4c14f8c6901ba31b46118b930622586caf38bc8807b41cc82a810f04763b647d0803d107d02ae14f80ab01be08442d940df81560a6c06f808b05360384089829f1162) (q (ReplayFast.packedGroup 6 0x19e01e829f01ee11944ac889310060e3c019941480570084109829304021c7401586f70c7e18e43359563165201ac0338d25123100ae00a81430426529c38e829b0526080408487910cf602c404580a1016218340b7821f042e00f401582d9016e19140968359070658bc7b680ab03ca028cae592e90d1621bc5cc930f18e502ae430817e8147228c01e81e52b961c243588da710de1aec3438556814305bc10b8cf900560b34050899d0a5a01ac4e140a1807a047c2f088bc81171e440b78293042e50c411a808b0182028401e829f1ab20acc166911514a902861df8791007a2ba40f786270a720b62045c10915d6085c1df816f005a47fc4af82ff05b200f431381608043005497d86f12d62084cb05829b0402085c084803d080a05bc14f80f70fc20084926959f01c222c482e8e5120aa016c246937a804300f420280c1017619a40504015853600f4149820103a248ecac2806701c6008427a808b002a4bec378810b09721014050cc8501c2041a00ac0a1007a0804010801503a248ec03381e108060f1c21a80a3007a038c03380f7128e16248c689128147038c10b88af0b1220c2050c213007a080410b8021002a074491d806703c2100c1e38901022e0f141dc84cb086a12f404584f501a64874ac2829b0526087c14f86f10dee1bf45f3956309d610ac17283011a8a13540998241221604d419a80a1007a03dc05180ab031636ec3d287a310021df422f8bd1099102ae01e85e10a7a02ac15587a303bb1df405ad4a1043902ae01e80f7095a57b481440a3853e03dc05a84a108ca09d43fc87970f3e203c1558499092a062c32b8cea814300f407b81e52ab2178423288030f02368a00ac08b040200f491d80670526005437886f709a61924ab140158a0a080401e81d12476019c0f0808b004213d4071921d2b0a084c149829f09a613ac25d8c4f0a6e247459480150a2e58643d089108117008427a8201007a48ec033921d03a20a6c1098293053e1c74a53908b1a923e2c27584f70cd6162c050808b09ae0ec2045c64d007a4874ac282170c4e022c16682d70d5642ec87c855324ce0772010c201007a48ec033829b05261e9c051871d294e422c7c5866b0a7e028457a802106b21d02051c03d040248ec071806703a20a6c14980a32d624bec37880ab02161014070410b842e47a4b328da50dd616540fc8dd3174a0f24027934909de42d2055c0a325f61bc401e87a7040248ec01e95851d5a442c2c4941322f1028e100803d03a248ec03381e10f4e0a6c05180ab007a487407b8907298a1adc8e140ab807a48ec0e880a30402019c0f087a701160ddc35b8eac8147080401e81d12476019c0f080a3040202ac100803d2476019c3d380e30526085c01e95852622042c01e81f7899a03720f0d1e92cca0f940a240a3807a48ec071921d2b0a0a6c10080a30116089c48340a381461e9c0f285e103ed028e01e87a72476038c10082331d5a38242c4851903c247f40514233807a48ec071921d2b0a0a6c100829f12b2022c113c0a30706005c1598d85216a0d5c8fe85191c11088606084f50402085c10982df05c633e40168b0b03fa48020f2c03d01ee41cc72895ed20b9021e21a80f7010e339c3eb8b2683c30e3c436800e81bf0424a1980de82ff00f40bf8b5100b63e3a0eec0b12c5e26740ee803d099a2b420eecead10c22134ae5417f807a03dc593958b1125036e5ff8b03144e338a013c38707d9005e06e854f03ca18ac11094631bde4474009817f01924c7c8fd801704b6133200bc54f03ca18ac11094631bde4d24007911d002e004c064931f061a12f48fd83b90c1a0c3c169802714e64eec56284ef041e14142138d4b17ce114c0be85b9044e08140ee8caf1962302464b8707062a3e6c06d8c37106a0c845ed41dd840a054c0f08c0b181e30440ee81da83c30e1c0f08c99196a036c3198cb71f361c1c41c41e188d221cc0f08492844f29bc5368a67148e29a438384fe8443153c0f29423001e4474009817f01924c7c29f84bd23f60ee430680af09fa132c28280dd027a07fc24c88110eb6088418782d3044e208c0528365196108862a7862b0bf247ec6e389e30999079633a801082ff02542d6415d807a011c31b4157946e116c5e5412f8b3602c600e818c812704bc0bf8093016104be2bc9671081e060c22380b0822304440978157014e3d9439e4111825e055c08f80a71cba178439e8109022208e4719840d05aa029401f94828223044404e804d052608fca0285211cc22732097c12f02af4e3472a412fa416029c72e407d84d6000c0538e5d00fa11bc3bc937680fb02b405380031cba03fc01d807d00f2016402d8785210a08e41fb904702e22fda063c0c7054101d627a96ac803b02544ca815702ba0074097874100ea083c46b412f803a08e404a823d02ba055c2ed837505a243e403a883100f7520c3804075812a059c702401d82ba055c04a829503ca06c403a8395003a04bc8bc837504ae095403d851922ba23920aec15703ca01d41b48095132a0a540d88395003a08cc08f815d010608fc72491cf26ee35e499a8777207e54d489a8cfd13a505760f2807506d208cc0ab8239038e02949c6803f00f610e40ae407b80ea176c110807a8467072c0ab415d8bb613ec08f415780ea0a7c0d881e502ae297c50a8a292abe) (ReplayFast.packedGroup 6 0x4a7040cf8002033a157c0010ed90aae00482bc854f000479442a380023aca150c0011e8106560048194853f00046ec428580020a1214dc0012ae10a6600486aa852f00043b0425d80020972149c00926210a3600088f4851700045d3428980025b4a106c00104190a1e00092b485070004ac0427b8002395a13bc00108c108be000822e84eb002469b427380021c12136c001064d0996000892484b3000436b425180025b7a124c0092d8108d6004943684670004661422780020a22110c0012945086e0009478842f0024b41421380025a22105c0012c7d080e00091aa84030004a3541ff800227a20f9c009082d07be00089b683cb00043a241e3800254fa0f0c0012acd074600093e2836b00248f541a78002275a0d2c00903c5068e000944e804b00040124019801200620c9c0092b750646004819282ff00049c14175800258a20b7c00912b50586000946e82b30004a2f414f80024b4a0a3c0012351034600480d08287002449c40cb8002032a066c001019904ce00082a2821f000450c410b8002287a016c009005904260008a4481ef002429940e9800228c2072c0011445038e0008a5881bf000452540c380022982060c001142902ee0008a5c8173000452d40b7800229da055c0011491028e0008a628143000453640878002299a036c00114bd01ae0008a1a80d300045054053800228a201ec00114d500ce0008a128057000452340218002293200fc001143900560008a688013007c000c00909ee008400a8009010e082c000803d0436071c0da86fb1a962bda00ac009002a021c27c8001007a086c06486fb052608e46f7940500550056a538020801300f40048015000100260048001007a1becb5882d309ea032416a86b90cea1c5c01084cb0806068c191890b1a0d00ae0008029007a03dcadb83bb2aa63642004c29b00110086000829f004201a2004c087053e00cc0048021006600ac036836b00a500ce019806b043610e40008029007a047c2f08b7680d700f40888001005203dc10d84392b3e11943fd82390faa028a019c06b053e0284592803d0222000410d829f00d2084c01480f70df60b549a5811f014a101cacf82390066132c4c7810902ea058c46084871f4d0286000803d0df60004164882309f901ae0298001061e0084015806d29360dac3e68767043602b403580dc80a702ac010806d00561c24a5380010052014c61e80dd001e02842cd836d098a132c84d4053807a086c21c80e506da02dc029803d02220004014959f01ee52eca328174816f0004a538147007a47948b940ab804201b401587090002529c01e821b042600a407b844101d220a422f87fb0faa02842b980c1086610e48ce9289114a567c37c895d04720d445fc81110147214c0ba40a180020c3c61e867101ba4e640078b0d186d01b6015821b00da02bca538b3715021c24000830f007a13ac21c8b2f1666185c262859b2caa21d443192e501ca2cc2036c02b0b36529c0368a8d005600041878a890c2e27dc017406d805602bc10394a700020c3c275859b06d249540178b750c2e2d8a015d4a7007a086c109827300562ce45478b7b015e10e45b4929502122dc4265815908020f9c497402ba94e00ac62f870d187e2b1c0ff94a718be000410d80ad09d6314462c84c50306577c3b1866306462f1a015c21b015a1c44015806d09d62bfc4fb8d1280db0374015c001007a086c015806d09fa0d6c41182c90df501b6000821b015a080c18795a90f9a1f143b3879324c253ac0d381d909fa2a6460d85c11a1209e2015c0ad0406000418784eb0fb21f343b3836729d6069c0c18cdc80430004187829b004200ac27b806d18622b5c5a487d90f9a1d9c2758c81191a04f40c181a52bbe0d64056821a81170c8c5eb408780020b4c14c800080db000414d8021133a00a401e80f70b361bec11c82d3023e04447d6853d246100ae010829f00da22c4015406d804231b2035d4eb001d00ae0158001061e00f41b486fb0c1a00ba033c68b0cc100be49993dc80570a6c611402189ea5ac425e800105360c3c6b680dd1846003c388955a802b053c08740098dda0db41b48b34800f41842f090628003084c100821705260a6c00a80011b4a042400480070ba6013401083f72d620efc6bf934b21690086084806f042659941548d3f12ba4672004c001007a529c6d48a34800f080400a803d04260a4c08480011b4a01bc14d8217000e599451a82a901c234fc1ec806d02be33e45f2896d01821e9c8e79201068613b40cd40078402084c14980011b4a01bc00a8dd303c2037c003800916fe068c180919d2d0a346a004c2011ba6132c10982930002369400a80df042e01bc1df800726ca04a408481e100da110414d90b509fa008417f82cd032200bc004402185b252941c14009807a0b641598b1d014a044400780dd02d2021a003c01502120804000856700de0a6c1098293042e13d42b980c117ca273467c91eb05b1000601080b100420a6c015801502de00f407b80e103ca01ac2f0800700020024727904120b5008600a8109040200ac010829b007a084c149821f042e10d44048403017213d42b980c1018608845de842f078a371c30691e5025a0d640b0823700a6019c03581f3057e236c8db87950f2621643e2944925d22752035c03d01ee07942f090fd1c9d))) (q (ReplayFast.packedGroup 6 0x53cc63940bf85222e7a040c065097a00a404084b5017e0254190815f831a0ce4000c311000102fe04a818d024613dc19c820b04b2084caa383208103025401480e11fc6053c105861704e501961c980292322048c1ab803b09ee13ac33f80e1070212748e58de8807710f40914011800e0044040815900760194143881f1d9a27cc9228267224640ec1dd81aa807702040ac823b1f3a414c05885e120aa00ec21e9174810302040e6842107f60d941ea823b0112412c7ce803b137a41342be89431fb100ee8298ecd007649148258f430eee44d488d93f3278e46648264081a0a641542f0826b1d9a49040dc838f047600fc0d640078022018c0af80070102033c040842b009244740c34081809202fc0c3911d017e061c2a7860d0c9a041c02495f901020fe48c8808305ea13ac27a825d0966036ca39859b06d2058c20884c515f9061e135834e817f041c21c8733048e02fa003c01100c6061c0ea826b1da2020cafc8007041a4d2c33f420d887232e20eac01100c6033c0ea842b002201240418cb903b74fd433f41d5abf21784aac41bb831232e40ccc1bb0141061eafc826b030e55642f0953d047620ec74c913527e63b3c1fc80b0830f09a400182630a8601240c385e10a16210c3c08bb128120e3a0c3cfdf0872068a0afc04907fa1e8428d8ccb02be4c84106822102b213ac27b85070e06066c16f82b31231018e00895f9030e418c0cc81d500c608320ead5f904ee4174afc9073199610bc76c803b03aa1934a5c41d5abf23e841fe90730a7a332c269842f09363b64403803b198d066600895f9030e418c0ea8277002257e411d8fa120ba0044024925903310756008823b002257e41fc905d030e418c0248fa127ea066600895f920e6041c29e878b1ac620ec89a8889132241a20c3c011047609dcafc8fa120e6102482e93f30fd21e047a195f9007e00ec1c78ed9037235520afc3fd061500469c68e4b00224d2c0af4011a71a392c0538e511ca6061c21c80c9031200440838e4f0bc22eaa0c3d38d1c96057e053918081b31c4498e40219846066427c80af02be30dc0ea8c3d01ba054c0c3881d0eb60364338802103b6003c459830f120e0dcc5c4834502fa0604a628bf083b7036410d4187801e057c61b80dd03aa30f40cc8633030d036606e819902be30dc0ea8c3d0c66003c06c818788920e7a06cc02102be30dc06e81731866066414a8b890b8a03640a984f9015e19c440a8819103a1eec3cc8345030e09e40be8bf10482546a0ccc1db015e0b740b98c330e420a545c481d5187a30fc383815f186e18cc11583c3020a03742e3815313462fc41928199001e4e64aab813d0fd654bc5dc830f08ce527c10c94a4864b02bc61f8021108230e20edc2dd052a2e240b98c330b8a30fc0ea8c3d02be30dc05f84ef001e076c61c42dd87120c9405780bf03aa057ca368c3b187a30fc61b800f05ba13bc61c42dd8e0e18cc22481db05ba595440985dd10bd0e260ea9398864b0754091800f2732037409e819d187e0084066948706da02cc7748f1705ae3a4a0eac1d5036204ca0eacc23052a30ec268842102be30dc0108dff01ba02bc06680b3001e13046698f0e82bf308c06e800f064a30f40ea84cb22a2119c4148c330d360e24057815f004204f426283e107ca1d8c407849508b60ee461d8391158609221f2c00f071202bc09e81d529d202bc3388bf106b6478a1f0c325187a003c2628389015e04f40ea84cb22a2119c3388c3f2732125c40887692a8a53a45f84325801e075406e84cb071202bc338815f0c9204f492190bb064a2fc415289892a4a30fa0eac1d50713083c611882929ba086a0eac389187600841f08b8901b208ac611800f01ba02bc3388bb907ca04f461e927103aa30fc1cfc4ed18710e262ed839e83ab0e2406e890702a213140ea43e5866220aa1f0c295073f308c414821a86e7175c079822d25a244f40ba80a9245e113a13dc39f10cd01de198862500ee10841b9410184f604020cfc29d033d0f7e0d1945c87bb0cac22843d980521d0207ac09501e90f5604a87c08487025467a42098412090a0dec09503790abe04a82ae87a700a42ba43d1812a4fba1e4c0952a6d0f0e04a85ea8087010c73d431580ca0c521dfc09514a10eee04a941086d70254b0c436186d61a8a0c3c361030d06561ac8194876b199c6fa41098eca04221d9c0951d29076e38381da8763016c9c943af812a27820fcc64903f10e7e29a8491018d0e76378816487373bdc1308ffa87270254818438d8052496c9228c4704c214021c3c095206252ea1c0cc7f05e60d3a1bfc57501e10dce01483c286cb1b3c18e43638e1a17921afd65f0d690d7604a881a86af02546914355927e04ca0d7c1af050d0d46a868286869f2f0cb108de6869702bc05980a085f7025417d431d812a1a7a07ac0f5063a37221a4c3fb259d0d1e1c9838e868b0e2c06c876a86871b8442e433f8142021c01084c325190cee277858d08fd055e27a84f90199000600081568673000448b410180021752004c00902010c9e000885a864300046ee431d8012152218ac0011af50c2e000855c86130024340430780021c4a181c00129150bee000857e85f3000428e42f78012197a179c0010a4903d600080f483f300240fc42e980120f5215fc0010f1d0af6004872a856f) (q (ReplayFast.packedGroup 6 0xd640828295018a095c03d82c7289901ee018801d047a02f41fb807b04720242062c35907b102f639083c30b920d640b98095080615440a288ed0036539c9c780a3963a13dc6294091801a43e4106407b8a7a0032011c49b07ee128ca408f9508da3eca009c1b1003a01ec39083c30122171c082822b012a0a540068013078e0f1427b88ed0bda1ecc39e94ed1a32538c19a90f91e6a12b408c82b10f461df47a1401380f6024404a87b30e42028c011807b0786024404a800d29ce004c9fc911d1e6a1bfc05e834b03c2131406e40bd9e9a3892011c0bd00460074265807b002644dc28d91bf0146006c0188091020a025414a87b31af208d427e40bd80f61c841e18091012a02f2051c01d00f61c841e18091020a025414a95b5041e132c05180bda9ce1eca051c7b329da54d446140918e4210e406680c92b6901ee00e8095080e100c39088270786006ca7387b300f3079403ac4f703a100c60db8075001a02542ed816f02f606f40b38031047208f416890f900f500c60db816f037a059c03a800d012a176c75680c70cae142c42180830f024ddc3d9402d8a7a3ab406387b31226195c8de400d812a00b40188f13278a00340418095005a00c47898079001a028c11f82951cf2024408a80c5017a3034279817321a6122c1fb8ba50dd50456051871502ca024401680951cf2003414a823f00623c4c03c822b020a238405e8c0d0d2a188ca7394ed078a434c07b801b220a122a062c091005a025473c800d053a0a5411f80311e2601e4051822b181a434c2b38da5017a05cc1e383c507ee122c8f486eb03f2542c0ca8253027e047a05ec00d047e0a5404a802d1cf200c47898079181a434c6d284092cca1f3c1598d60812309e4018c00d00ea02f404880310cce194411f829d105a1f7c4b14031853a02f41008095005a024403a80a3070600c47c180c5059a3db421c8df921863af487440c5805a02547c1803f014643d4397877f0fb6455c21c90c2806304140184091812a00b408f8091012a00b405e82bf011d02f627b80a2805b0034051854304d2047c13181150236067404180bd018a07140d981bf047e0a54585802d022e04b40908fde825b2c2c06280bd105a4cd42908237139a0aac1ce82a0824338fc79781690e9d046e0068083022a01d4131800d04d2047c14e811b025a3f7a08dc095001a09a408f811500ea0a7409a82630236048433382cb1fa1048604a800d04d2047c08a8075053a04d408d8383052a08fc131854302423f4479782b31b4a0ec47ff4135955a04b63338121825a258a08dc2a5022a01d40068269023e0a741c183350cde0a5411f81d104c600d45c087770f3e046c0908f2f025a0b7a08dc2a5026a3fb416f82e50ea504562ed80790af20034134811f04d6150c04a821b1dae0a7414a81151d2250243bb877b0f3e211c2cf86a70236258c1c182cd066a062c7f682e505ce3a9411d8da51c420ec477e411b8a86028c135800d1dae045474894090efe1d4401f819d010613cc7108169023605047838ba51d890456134811f039201e42bc826b001a09a408f821b012a3b5c14a8115053a0b2c0c582d71e2a17c42a183ad07060cd40c487770f3e1dcc6fe855305ca0b9c752950d046d0626135800d04d2047c16b8f152762020c074411589f20ddc08a407980f2047c1348079023e025487080952b12024612f901080f3028c04a807921c256248088091085e09847894091812a01e4047d38d218501e603c9589014610cc10d40798a860034830826b04c63c0c802829d052a01d499a86671776501419a83411ede148481694090eee1e7c7f682e505ce3f044a481bf123900c603a804b034e0ed2006c0310312028c11e843901d201e401885430312028c11c8095052a10ac21c8035043609ac1628f031d4a062c1d68579001a023c78a936f0eee08941688e90811f0b4c03c400d801a023c12a833505ba0b4c78a40798062062405184390de900c62ed80b1012a0624051842b21c208f473c84391e26303486982391f92016404883ad01fe52841e383f7006201e4877819d0e6a1c9408b814b0c26447c1628259031506269c68279012a430c1348263023e3fdc11e8295064e4cd47328f61066a0d04811811905ba0b4c86240a3803a06240518247047a079404a8218848f091c0c48af70039091e12380a3814609e604a938d1b31028e05180950436184c14a8279011e3d7216ecd03276109e60c48095047a09e4710801d02e6086c8a48f03052a184c051822b058a0b7436d801707ee3c5477e93b107b61dda16ec3790d2a095a13cc26b04f100c6018873884f3062404a823d047205cc10d9149014606748708fc91cf200d4048805901fe1ce212cc16b0c31028e14e80af0ce200840c4823d0456025414a801d02e60c3c41886130c2209046bc83970f8a1f1c3c9878d014602cc2638e211e0603f439080dd0786278c2dc801b04f22e842218efd104e4f7c168825881d309ac71040a381d22084051425984d6447c0b58e20848f033406486da843702544184189810600740c48095080e100c29888268433209c404420d812a176c10694831f7a09ac74f420da76a4d5c42141d5826a041c246816b002106e604e942d266906b60d68c770bb613d414641ad8bb606b4109955f04e506b62ed84f7051906361a1951e830f) (ReplayFast.packedGroup 6 0x32400282e3007e008c00d80e72ba608ec790401b800a0734039848f00860fe400d828b25cd008e064816d000a2bca00dc01b1e9a08ec0464019871e01541a386591ef90016044823d00820fec1fe8005015210fc27a84210032151c07a84f70a0e59049c68073002208ec0118e87021a070c9338657216642ac8098fba804708ec8bd8a8b02ba008c1488120815302a400c938d07fa00141088edd04d641f2054c005047a0ff403980a9271a004409b82d7059608ec3fe826b0e8d02a69c680a9000a0ff409b886681530ff4020800507f610b405490e701ae0352002c00508660102002c791000900661b28132800b0064020843d04760fec1fe938d038604e42f083f11eb63c747ac8005202504e68588f6321523ee401f90128033010421e83fb07fa567c00c823b0f224e34086d0af214e110c7db8f6127da503ca04401987fa02141fd8019271a027c861826304d23fdc08f8d79085a25fc086827f113904de218804081272454049412f89ee512c8738740808308f400e8073097a134406480dd001e04e426580850112010409781370e46466cb1d82910bc20d641b7837d015e13f409e8191140614d416b804303de195c1a581de827300f4038831700421c8c8cd963b06b202bc05982ec826f01042658085011204bc391919b2c760a441b7837d09fa06445018830825f134406480dd00420c5c050845b193a0d2403c40c980e6019e9c68010808308f4020816123350106066960701ba008410383fd05f608f400784cb09a202b403984f90192019c008838f067e0ea42a08dc5008204e490181a90fa5019e27784f909a203740108207062e01c465e8067196903e60cc807081af1b442a340318c4200c206ac0291ac9030e6e2886b0fb901960e68064817f03942cd8074811704bc013cad701160c3c0139319004e022c18780c3016230c432095cb07ba0acc5a494b12892087c11687c5173e1e4cb2440278116030c10280b1180a088c5a4815718621904ae582eb1ad61f243e687c50eae1e4c64080f9027a321c0a984c1004e2efa045c0bf0662324c2c7808a817f022c25e919104462d2406180b1186220dc3e687670f8a022c25e8205136202cc22d8c7700f2053405f81d901aa035c0a7816b03aa04ec09b83bd002102fe1c28731030644f463684151919022e0618205016202fc0b18c05011630c43888837248e1f2464387570eaa53a45eb408b8116058c98c8c0482c7058c045c32d017e030c0588c31106e1f243ab87550115058e05f80c3016200440ab8c310e2220dc0bb87cd0f8631b464084eb090e541464641578522058c5cf40bf817e055c6188163818602c4965835906de30141778c8d09d631b20afc3232589055e05f839502a309c403c40bf81862e7c05f8c31009e03f489e8c6d082a323406180b1106e1f141c28205029a1cc40c184f7169105360a6815102a62f5c64386491895053e5a4899d034103e606180b106564b14b64821f2c922e7a013c767030203e4013414582ae13d42768d3d0da61b3c3a0400d801a057a0a1c00d06a9040600681008283003414b413f801a0ce209ac00d064104ce0068306825b00340b14121801a0be208dc00d05ed045e006856c822b003415e410b801a47ca082c00d0509040e006829a81a3003414640c9801a3602062c00d051102f6006822e814b003413940a3801a094204bc00d046502560068212812700344ac4091801a22c2041c00d02e901ee006814e80f300340994075801a042a01ec00d007901c60068cb8809f0034105403181a2164407b402382860c1200ec421055d006e01f865d24cd004e2699190801b0a7400685db052a0414018801d02e6008c0e08013080e101439086db0a120f0c0f385c700ae006c02794e729c64fe424590f9047e0b4c0388883290639f42b08ea880e300342ed80ff1afa1192027cfcf24565aba00dc023003a070420386db00ae006c027405788720332027c0950e81006e39083c30b8e008c28481e903ce007436d81c1080a101c0098031020a08ac04a800d057e059ca73835300364fe43f186e5076612dc3048193121a013c0b580dc809f029402a8655094d008e0118083004600740b9823f009e063c201404f812e008c02780830025013e00685db0a7a269c03d800d0a7a007403980750806008c11f8173012a0a547678d331dfe02446bc82271df209a476f804f1d122d7cace80710eee015c08183372272024a027c04f00f1024604a891280f7003400e807300ea100c011823f02e602542ed80ff04d647c482e80711ed2013c04a891304ce089c84280798392141c6bf4075804608fc0b9818e8047007400685db047208f4009802300ea0b4487c9483001a14f400680950bb64ddc3bf87790fb620f42b793b500f22f3c7de8db507ee3ee203cc26b232a3a7c1fb8e9c80eb01e411e801304720074006853d0bb601d2011c079047a004c11c801d001a176c011853d00eb547400680950a7a176c7d6803526ee1dfc3bc87db107a46542b78fa307ee26ca011c01d001a14f411e80130bb654740b082d3001a14f416882c5047a08e40b985db006a26842b7855326ee4e343bb8805012e100c011807507e901e611e801d02e61c841e185c900f6025c2018079028901ee08280310e420f0c2e38359052a01ec164944d014501ee39083c30b8e)))) (q (q (ReplayFast.packedGroup 6 0x25e058845b030d014e058805308b644f459e409180f208ec01b8087004a132ca1c4031870618a40184037806e021c6e94037807608ec11c803704fa050c0199334806f08ec11c801b004a00dc58091f5034a0c240804037811a08e400d82d7232200dc070838e806f08ec00d808d0472464416b80872b3e03844499241020e12340b580371aad023611c919b011a00ee00a803a811b005403c827d239e08ec0628087004a44f4090863d2872022c00695bd16ed021e9a5801b84721a4c0e58bb1003500fe00a8064803708e416f801b00f209f41188105004a00541c184cf0576241414585910aa203da00dc23905221e441d283a305be021c0f881f505420264046801b0b9e072c14189050aa2092200dc37b04721e4416f8291074a0e8c04381f1011a0c0429586850c0e026406982a500664cd41ac821f019a080414191c1003613ac0968a3318ae1e543dd833d1836305405594f31645006e275801b220200fc9c682631d1d023601988b906f60804500408784721e4416f83a3074a00cc148808703f60bfc45c8d0c810f08e43c882df074633e4019809b0366066c27580cc804b0094218802508662314012842b0e7d01ae34d838680d30314090807080970b5c3a04025918a01a406680250476012c11c82d700d607da034c04b047608e403588c5039607240fb404b847608e403588c52b6e1d048e7809f0196012c222816901b9009611c8069013e032c025802505c501a603588c5018e01c4418865704761ecc03b8069118a01ac3a082cb010e08ec03c807104e2031c41886570a7a023400a81c9021601ac1a583831d8e3aec19a85f1016a528493387770a1e1e243cf93af04950236462806b00e2021c05e80c5011a0c3c33f966b13921344273408d8e3a241a043c8c504760e5403580c700e220c432b853d0e820df404382e506520c6c08587b503b9021e462806b04761ecc14880c700e220c432b8da500ef244c03ac559113101a611d806b118a20c4038830f0f6643e42668069005a0c34902867f220501c611c8eac80d700540914069a1f2231458d80c710ce09ec1e0403d800a07b2019c36f2595007e035807700ea00cc01e8071003e01a41b0922080ef0054072406b807a01a4038801f030601d400a80e5017e1c241b688dd021e11a403591a7018101c627580dc8083193c8d1403d89ee01049658015007a0392020c01501ca0dec01ec10f007a03044148102807b0104035803d09de007a01ec0750b3611a401e404186d200ca01ec0750e12073c019402b802e005405886af004e13dc275832d23360b7c015835906de2e942c9843d19ca2fb47438be30aae177c084877529bd00ae00a82df174a022c01f4017866618f48cd801505222bbc0cf801709d613dc0158437087200f4013808b01620104582852706de2c7a020c0b1008202e446f80ba808302c438480b32c2e3a4c09e8ad08057005c27b84eb033e2bbc199863d2336005401e802b03c60a8c1008a3508ee022c673959f271a42a47b183b11ccd00fe9c683a6805700f41db801723221c8c148864d002a00ac18e866b087e35e42c3886710624a742a981a4805700f400b819f0e460ccc148821523360054015836b08620dbc16f832f07a60dfc15b8329140100ae21f8d7904f5005e8c88aef06660a4400a803d0056005c66583cf079a0ca4405403d95de1c8c199829123360c2c01e823e80572bbc8c883330c7a00540158041012200fa020c1592256157c6b993d71a36055201fc3332336058400a812315de1934b2382031dea3bfc9938f1280570054091959f0e460ccc8cd816115de18f4326823f243e024401f820306e21b74015403f9dfe3b6471183b11d2500f6b2382d72a1a3e2a015cd41122620c43648866804732f4038870906de0dec60780af021623aa00ec159047d005627a801d002a1b3c014866500f20d74276913d01e6175c69e890925a2546c36a93a0803b005400e80d0802b13d400a81450da613e4965862500f244f4057800f01ba00841b389c701f1005627a84ed007e49e41ac837706fa13e412e80af001e008401183310cfa3114020803d010e00ac00a9209293221ca020c0b3016256fc6ca4023801e008c06e403f8d8201dc34c84f509f213b400780dd2596008e057813d00420d6c4e380710142307c06c401b974a37e416f4019819200140e6801b0f160064011803f07f202340248040811b195c2f0885721a101061358f0d04c610e40d1900c807f0324002801b039a1e2c011801902da09acb10843901b9008e01186590cba039c9ad90c48047010432b938d2181006e0648005039a006c011803f0083039c9ad90bc807f3d7c93395d30e5e144411d877d1e4228247e34023800a19fc01f801b000a19fc1fc800500460104b558097000a464406481bb011a13d427b90b4812f4b3c8c88078811b06ec8c884f7053d010616f8005039a04c409492b10f524812011c28b05c5006e00282df05c6073400d8023008208ec04688b703560a2c29a408d82f23de4135828b1d1900fe002919107f200fa020c02307f2001433f9191007f01e496780968047006c02a800505be07342098023007e4d6c7b0403f800a07346c68f6304763c74ae98e87227e098c13881b924d5008e00281cd0aa20b7c7ba8d67011208ec0af88b70d221ea446580788037) (q (ReplayFast.packedGroup 6 0x992011c01b003f005404580090002007c11e8e791c6e14f4011807904e2523a011c23d0742075c088401f8662007c1d092ca803f01b400a8027011602c4617820906d2045c22d87c718ea1e34051824101fe09ba004c0230522009400a8123001213dc1c14009803e009400a91150012193401180eb014e00a4abf40258046007c004864d0052000498c80eb019208fa011c02900f2005400f812323220c74275839323360d641b78001004a0502004c01506d60d5c00080230012061401583bf0a96069426c83d106bd00ae0158015003e005c0148001005a0eac1a8823e805b007c00a825d0246164c0009527009e04fc04a899d086213ac92a8097016602ea004c0090057005427b81228013008c00a802b093e007c00080092a4e01ea004c01500ca002400f802900020a041d5823f05b6011c18a8125042e01ea004c01f002a00a4000823f0012019401e802d035e258a016c01f002a0004a9380808013000400481f1075d00ae1488023802a048c275802900f2466c00a837b002e008c00f801500f2464418e839302460004012c029233600ac0d7823e804704b466d80b6803f07340028029003708fc000c025002a008c0168079227a01ac0128015004600b403c913d003e0004306801b010100b614880010c1a08e4016801500460dac10a83570062246448e40318472466c1b780010c1a00b416f801500460d64391806502460c04121854d0062132c275802b028100c6000860d047200b416f82b5002a008c1ab919b06de006c11d87230602090c2a680510c0a0dec1ac8017003e048c03284d308f252ec90b817d00624e34011823b003e0004306823900360e340a3826113bd00c65f1812b2da228cc17e938d071602dc5b38e1901fa01fa016c23923360b2c1bd8023047200541b5823b002e048c000860d00ca0d5c00d83932a1a13ac8e58d41046e0b948b084d32976100c22083d7005a4e347778c711d8500b6000860d002a008c1c99641003608ec6a0801f047200c40168489248a03fcb3c8852805b08e48cd836f072a00b418d40318f621edc3cf87db10021f4422f80ff190500b600f80010036195c329916d005a12141308ff6805b008c2c9821f025604b451985c10bca213c42588170f2652f44798c12804708e401b8239005a00043068023188a01e400d8025227a01a2011c02d0476006c3d98071000200948c88023087e0fdc41889130cae01d2011c0dd002e006c3a080710002005441886570046003a016c001003620c411d860d0472009401880790066133487c803b005900ce00d8741004a0b2c3e78001003601c44188657047601dc3d940318002006c03888310cae08ec3d98741072a0a4401882cb055201da018c001003601c441886570a7a08ec11c84cd21f20c7a000c039003e006c39f8039003608e4000801f018e25a4038801504761ecc018891300b600cc0458b9127263a4a019c2390002007c00d803904761ecc018891300b625a40388033272614d2018c01b0472007c01c80c70476153c3a0801500de159c018803307ee133406e919109ee0f1c0da8298806300c4012803ba27a599201cc239000200e400a8025006244f42a39665002a152c07d857707260094558801f00364e347798eed2bd214f42ac8edd059a0b5c7618e871e8652e43bb864d0ee64d242fb8eee807300541c9801f00a500c600f8015003600c41c9803b00f200c400a8017093d00c611d823900f2466c3918017003e005400d8025018e0b5c26682cd007200c48c8843f1bde47942a783c707ee0ba408d4039803e006c11d87b310620aa42cc401f847200da000c01b000200e401b801e807300dc0008033002a006c012823b00720b5c167854b077e466c2df8115079201e489e91151fae03ac26c813502e23ada01cc01b002a00e2019c015003600dc019854700730e4c01d40338036007e02580c68003006c01b80010476007a018c01b047607da000c001006e00542a380550726005400d8547073600e4b208f010fa21f743c08b5e800300dc00d8001006600fc063400180620b3401b8015003600943a0919b024601e406284f7227a02c40ff899d1fae000409a403784fa00dc02ed19b00f100ce018803305c600dc029c01b00774e341cd4033802a006c01982e3072600dc0634033802a006c2a79423059a0c7400b871d0cd61d0408280c5111d00c616f82d9003608ec0188051006e00ec01980150246464405e81b509ee002201dc2d9006e00c416f8015063a00ca01bc27d00f20dbc36e4033ab3e006c29a80c310cd00c616c823b0036120c018807906de1b7400f40318062120c00d823b004a09f42668033227a063a019c01b0f6616644184031890608ec00d919100f209f400fc4cd0e52007a00dc08d02c202340188033010e006c01d80250e3208041668037007a074436e83a1072a2ec400b84eb124237e41e582e5032e134ca1c840309161104343959f00a6044c22e40538d0e567c029805d0a5e0c6202ec6872b3e4e3402e89df043a098c3bb888d2171014e9c69240806300dc04683590036009410f8079020a031401880150a8e0efc89e813f09b202c4136807b026a116c0d64031811a0584046801b00f20b34118827d020a021c056802501221c640188f6d00f2014c04bc0b100f2005489e808b004e025c05d952d01bd) (ReplayFast.packedGroup 6 0x10aca1a401f865a000403c401d801601e2007c3e3001d000600a800b005e00ac00f8009004e000408f807d1dd1000601383f7005e00ac004800529420004016823f00f209c4169801d1c6e39b402193c722361ddc9b7401d803a00040168005047e009c16983f7005e00ac004807904e22ed400484132942000410e87370eee446c07f8db11d4d00760048001000a08fc1698413005e00ac00e8f132c9a3f22013c02f0056002400294a1000200b411f801f00f209c401380330062023a019c005005a01e4138801f0056009c000823f0012399c1698043135e0b447174031801201e413880331b6200c488d8ef50f060b4c78b4033801200047dc82d11e4626bc1698fca806301e413880ff280d009e08f8027022100be0158001005a001400f807904e200240e9959f005e047c088907d1f5a3f546d8402f8002002401581d3005e4e347dc402f800a074c000802d047e0b4434380090056567c01790c31f0626bc16990f4805f0024017938d1ccd00be03c8271005d00ae018938d0002001411f826b006600ac74e8e0f1d4a0fdc16980351d3e3aa48b488430f024dba015c02d00f24e341358543006600141388009006e38640158d98806f00cc2a1826b005a001403c827107ee00dc00e8efd006a52aa01bc5e128fa4fc4a568e1a8067098c2a18031271a00040168005047e01e4138800903a60b443438033006e3fdc0158e3c806f01e416281d305a21a1c0b08271043a0b4c3bb911b0f3e00dc19a8f991b6238ac72194551cd100de0e9838323661c62019c2d103a6150c0008f1d058a3e5410e811905a61ddc7dd879f1b7e0cd49a94031a71a007c000826b00623a6c0e98fa28063001400f8111023e14f4016807904e200aa00fc009000a007c0e98031271a11c2018c009003e074cacf802d00f209c40008269271a3ee48618035005f52a46d8401f805a01e4138835904ce00240008785000a1cf43088db1223620ec3c3873b0fce25a4a3e8a53294251849b9801f07ee3bfa016c005065a006a015c5e128f9009e00480010b490096004932880170a44005802506d2009a012c015001600c40588001133a00ac27b943f004900ae277899c8017002c0188209005a003409f913d002a008420a84f703fe1a3a005c00b004f0054013400b8162003432680eb006220dc3e38859041200b4015827100120004005802f0066041c7e2938b047a00dc6978e76805f02c4005800d005a19340758655005d002e01680b1001a19340758031106e1f2c4288271001200041b183130b7a183c30a80370eee446c2dd800b04523f2201bc00d0c2a00c4058864d01d620dc3e3878d0f9a1d2c3b3802d08b6000401b80390482549c63084f7012900e6b4d826e806f08744a6803523ed00c6016800d0c9a03ac06f8015004e0da497e87c710b2005401388d501c500b600a808a8057003432680eb097a00ac016800d0c9a03ac25e802b027e0054013800d01620da497e87c90f8e218c42c80332a3e0292016c13f0162003400a808b004e0da4018402b8002549c015802d127d00ce370804080631c341cc87c910c62154866402d805a0034326829101d6090400a803127ce0a44006864d01d600cc27b8020806713bc016835904820034058870d07321f143dc8015004e022c0198617005d00ce63d923317f900c600a802701160034058870d06b212f41ba825d00620e643e487c710c61e34137818d05e500c604580b1001a037c0ff868f08b6309490a8020805b0024016861300561cf413880311b62446c9bc4031801200043c2402d8056006c191827f0056006c148802d03a60c9c140801500620b8401982b9002a083c27784f725ae14140f289fd1a7500ce0458009006500c600a829103a60024164808b006200ce4ce8b768063208c00084f7287e0342016c09d04fe0c9c006864d04b614a401680150fda0b0c6c3820f040100b60158323003500ae11e802b005a0a9c1488032805b00b4110802b047a0b641a68291006601146a8803107bd00ce006864d001203848bc4031805608f41718031259e23fa018d32102b20024890812e805b00ac0ac823d001a1934000825b0a520c2c16c8221235e0b0a015c02b06ea00ac148800109ee020c068402b8a0a0a44015824f002a0e0a015c29104ba056412d837713c618b495d828101da194411e84bd001a1934004800109a606bc96283ab259e18349969113119e4e2c6114023801254a485f401f8012084200ec00901d239e2006c0b1002a009c00f800d002e1c8c00e837118060a442938b9c803b003400b806d002a009c0588b4729e60524635400d803e0054045807904e2008c006802b005a007427b899c805b01e400095270bae00540048cf322f200b410784ef01c234f431e871d224211646b984e7050e148c19d402d811600244ce82031dd100ae006802300f209c400a8027011602c400e836901be009622d8c24803b0024000811f1f5a000c29e87f520f90036011801f06b20094015801d0012000415181351d5a003425a82cd29610076015801f06b200940118073002a022c004801d0c7e0a8c09a80d1001a018c873402b86b2009438e802b0045007638e8001003a278a015c0790002549c967808322560932012c079002a022c058800100da30bc104811708b61f1c63a878d2a4e09041378c6b09ee))) (q (ReplayFast.packedGroup 5 0xc0218e791c5e39149b58e768013001c00180e905a20b4c014800321f21cbc3be8849000e007c1358001000638947068e1326d6387a003c2d300520b4400190f90e5e1dfc3a88001003e002c00390ef206a3e0c43f90f4800f002c00f82d300520b4400190f90e5e1de441e877f0e761ddc88d8239065a001c7e5805510f643ca003c0070ac200247e2400b803e0b4c01482d1000643e43978777223608e4196807904d609c4005911f27be056c012400b9b623a8c7548f4d1cf900260a88db0800f3c8c3368f7e8003001c0008009009a002c9658079001a08e4191820f09ee068c0bf81e52682231c077851b0df22212006c001000e002400592cb00f2000c11f893f0462071c06781d325320b8c27c85ff0a9e03dc5808dee8017000402b8009800e000c0028029058e0b2411c832d21f201e439782710eee446c00186130e7a36c43c24001801200140008af700150006000800980120cb403c400980ba001e16280058036000e0048003000a13948c884e5047a47ec33f8073000e09dc03c92cf001a06ea002c00f000a464403c8011047a01cc0078067000a021400a823b0012000c0238013052656d437981c9055a09145f58c532bfd004e0a58915120d00460078005047a0024008400f847a000c00e81af23350026001804700e608f411d8009000a019c8c884f700f2106c0078277004e052c545891502420054622827505ae21c4434400f801208f40398067000a464403c808500264e340e6959f04e213dc11d8003008e008c6cc924b001e1974a4784231d39002600184f706a1000e11e80030012012400c911d000600148c88009000608ec00c854f07f201cc0338079259e005c1fc8049000a07343128df3234a17bc0d284f72c16076c0f481eb0b22093c0938868802f00ac09040098006008400291910476037400281cd00e6019c03c8271271a567c00480170cba05b4a478f1c8043000c9c68005039a01cc0338019010a022400a9191047601e4009800f23ca008401681212d925542016d191002a073427588290582587c06d8b6b0125008600b90bc80270ffc0e68bf51056136c0098dd4802f3d7c85f8fb50bc2520a009c1f32279004613a863d1be6148400a96a72aa213f420e80f0801b04740104009a17a05b47b0400380124a44004823b00060c0c02f823b02b208840398007009200348898215233607f4381400d802a005c27b925900f215d41d5828e80070c0c030815900924b1430184df002a13dc0098b1d0706000a004c00925960034039938d01c20042004c2a302b2007498c829104aa002439f400d8c9a0032007c00f025900ae00a82f0804f) (q (ReplayFast.packedGroup 2 0xa4004801f00160b540068267001d002e00f800926ee1dfc39d8007047200a400893770efe1cec00540119e1e3a9c43d8e92801f3eb4851866d213500367878f170cda3a9a005c2671f5a01643f24009800e08e413580350bc209a433b4007851600a416982d1000643e4397877d1092001c00f80090002) (ReplayFast.packedGroup 1 0x14000832d0006007c203801c800300040038009269610e4b0382e08013001c01480030e7a001c014861326ee1de441e80070472)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39577 : (runProg 6 (evenMask 217) (s39577,get4 s39577 0) p39577).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h40 h76 h82 h84 h86 h88 h90 h104 h106 h110 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s39577 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,Z7459,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z4724,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1866 u104 104),(R Z5669 u36 36),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6702 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3882,Z7699,(R u84 Z173 84)⟩,⟨(R u88 Z1159 88),(R Z4910 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2139,(R (R Z5773 u36 36) u106 106),Z2139,Z2139⟩,⟨(R Z3122 u116 116),Z6888,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u40 Z368 40),Z4158,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1382,(R Z5054 u76 76),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5987,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z7008,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4526 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1545 90),Z5437,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2731 113),Z6298,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,Z7166,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3726,Z7587,(R u65 Z27 65)⟩,⟨Z934,(R Z4749 u76 76),Z934,Z934⟩,⟨Z1918,Z5706,Z1918,Z1918⟩,⟨(R u90 Z2998 90),(R Z6728 u116 116),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z232 65),Z4008,(R Z7731 u116 116),(R u65 Z232 65)⟩,⟨(R u88 Z1228 88),(R (R Z4981 u36 36) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2214,(R (R Z5796 u38 38) u106 106),Z2214,Z2214⟩,⟨(R u127 Z3165 127),Z6926,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4324,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1421 90),(R Z5129 u38 38),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2530 113),Z6031,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7063,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z692,(R (R Z4564 u36 36) u106 106),Z692,Z692⟩,⟨(R u88 Z1643 88),(R Z5473 u38 38),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2781,(R Z6482 u116 116),Z2781,Z2781⟩,⟨Z3555,Z7341,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,Z7637,(R u1 Z44 1)⟩,⟨Z1023,Z4836,Z1023,Z1023⟩,⟨Z1977,(R Z5725 u106 106),Z1977,Z1977⟩,⟨(R u127 Z3056 127),Z6791,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z286,(R Z4050 u76 76),Z7762,Z286⟩,⟨Z1280,(R Z5007 u76 76),Z1280,Z1280⟩,⟨Z2246,(R Z5818 u106 106),Z2246,Z2246⟩,⟨(R u110 Z3213 110),Z6960,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R Z480 u26 26),Z4368,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1478,(R Z5151 u36 36),Z1478,Z1478⟩,⟨(R u49 Z2547 49),Z6082,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,Z7112,Z3380,Z3380⟩⟩,⟨⟨(R u110 Z712 110),(R Z4604 u38 38),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1736 u36 36),Z5603,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2815 63),Z6551,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,(R Z7374 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R Z7664 u116 116),(R u65 Z116 65)⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z4867 u36 36),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5753 u36 36) u38 38),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3093,Z6842,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z320 15),(R Z4104 u76 76),(R Z7815 u116 116),(R u15 Z320 15)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z5026 u38 38) u76 76),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u110 Z2328 110),(R Z5851 u106 106),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3237 63),Z6984,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4480 u38 38),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u22 Z1508 22),(R Z5172 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2633 113),Z6139,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,(R Z7134 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z737 15),(R Z4652 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1797,Z5627,Z1797,Z1797⟩,⟨(R u40 Z2871 40),Z6611,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3644,Z7432,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3704,Z7477,(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4732,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,(R Z5674 u38 38),Z1871,Z1871⟩,⟨(R u113 Z2958 113),Z6710,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3895,Z7706,(R u84 Z183 84)⟩,⟨Z1167,(R (R Z4914 u76 76) u106 106),Z1167,Z1167⟩,⟨Z2146,(R Z5780 u36 36),Z2146,Z2146⟩,⟨(R u63 Z3126 63),Z6892,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4168,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1390,(R Z5095 u106 106),Z1390,Z1390⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z5995,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3266 63),Z7025,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4536,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5455 u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),Z6310,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,Z7294,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,Z7603,(R u65 Z31 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4758 u36 36),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1923,(R Z5711 u36 36),Z1923,Z1923⟩,⟨(R u90 Z3009 90),Z6737,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4016 u38 38),Z7739,(R u65 Z239 65)⟩,⟨Z1248,(R Z4985 u76 76),Z1248,Z1248⟩,⟨Z2223,(R (R Z5801 u38 38) u106 106),Z2223,Z2223⟩,⟨Z3195,Z6931,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z446 65),(R Z4334 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1427,Z5137,Z1427,Z1427⟩,⟨(R u113 Z2534 113),Z6050,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,Z7071,Z3319,Z3319⟩⟩,⟨⟨(R Z696 u46 46),(R Z4578 u36 36),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5479 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2791,Z6494,Z2791,Z2791⟩,⟨Z3572,Z7348,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,Z7642,(R u65 Z65 65)⟩,⟨Z1037,(R Z4842 u106 106),Z1037,Z1037⟩,⟨Z2003,(R Z5732 u106 106),Z2003,Z2003⟩,⟨(R u127 Z3063 127),Z6818,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z295,(R Z4076 u76 76),(R Z7784 u116 116),Z295⟩,⟨(R u90 Z1318 90),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R Z2267 u36 36) u48 48),Z5826,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R u110 Z3217 110),Z6970,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4432 u36 36),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1482,(R Z5156 u36 36),Z1482,Z1482⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6094,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3395,Z7117,Z3395,Z3395⟩⟩,⟨⟨(R u110 Z716 110),(R Z4618 u38 38),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1754,(R (R Z5608 u36 36) u38 38),Z1754,Z1754⟩,⟨(R u127 Z2837 127),Z6563,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3616,(R Z7395 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,Z7676,(R u65 Z127 65)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z4871 u38 38),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z2084,(R (R Z5758 u36 36) u38 38),Z2084,Z2084⟩,⟨Z3097,Z6847,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z335 79),(R Z4120 u76 76),(R Z7840 u116 116),(R u79 Z335 79)⟩,⟨Z1344,(R Z5030 u76 76),Z1344,Z1344⟩,⟨(R Z2347 u111 111),Z5856,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3242 63),Z6990,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z579,Z4494,Z579,Z579⟩,⟨(R u22 Z1515 22),(R Z5177 u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2645 u116 116),(R Z6158 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3458,Z7143,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z743 79),(R Z4668 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,(R Z5637 u106 106),Z1808,Z1808⟩,⟨(R u88 Z2900 88),Z6623,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3651,Z7436,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R Z7486 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),(R Z4739 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1896 u38 38),(R Z5679 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2968,Z6716,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z201 1),Z3978,Z7718,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4953 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2156,(R Z5787 u36 36),Z2156,Z2156⟩,⟨(R u63 Z3140 63),(R Z6898 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4180,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1400,(R Z5117 u36 36),Z1400,Z1400⟩,⟨(R u49 Z2515 49),Z6010,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),Z7030,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4548,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5463,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2750,(R Z6338 u116 116),Z2750,Z2750⟩,⟨Z3534,Z7305,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7625,(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R Z4804 u38 38),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u110 Z1958 110),(R Z5716 u36 36),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u63 Z3023 63),Z6747,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u22 Z259 22),(R Z4024 u106 106),Z7746,(R u22 Z259 22)⟩,⟨(R (R Z1260 u17 17) u26 26),(R Z4990 u76 76),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2230,(R Z5806 u38 38),Z2230,Z2230⟩,⟨(R Z3201 u46 46),Z6936,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4342 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5142,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2538 113),Z6063,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,Z7080,Z3325,Z3325⟩⟩,⟨⟨(R u110 Z704 110),(R Z4587 u36 36),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5493 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2802 u86 86),(R Z6522 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3581,Z7353,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3829,Z7647,(R Z87 u82 82)⟩,⟨Z1065,Z4853,Z1065,Z1065⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5737 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3080,Z6827,Z3080,Z3080⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4086 u38 38) u76 76),Z7790,(R Z299 u86 86)⟩,⟨(R u90 Z1326 90),(R (R Z5016 u36 36) u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u112 Z2285 112),Z5837,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3221,Z6974,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z518 15),Z4448,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1495,(R Z5160 u38 38),Z1495,Z1495⟩,⟨(R (R Z2593 u82 82) u116 116),Z6099,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3418,Z7123,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z727 15),Z4628,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1761,(R Z5612 u36 36),Z1761,Z1761⟩,⟨(R u127 Z2847 127),Z6578,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3620,(R Z7420 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3874,Z7681,Z139⟩,⟨Z1129,(R Z4883 u106 106),Z1129,Z1129⟩,⟨Z2109,(R Z5762 u36 36),Z2109,Z2109⟩,⟨Z3109,(R Z6871 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R Z7847 u116 116),(R u79 Z344 79)⟩,⟨Z1364,(R (R Z5039 u76 76) u106 106),Z1364,Z1364⟩,⟨(R u110 Z2382 110),Z5872,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨(R u127 Z3249 127),Z6996,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z585,Z4510,Z585,Z585⟩,⟨Z1529,Z5182,Z1529,Z1529⟩,⟨(R (R Z2671 u20 20) u36 36),Z6167,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3464,Z7150,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z748 79),Z4688,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,(R Z5654 u38 38),Z1814,Z1814⟩,⟨(R u49 Z2921 49),(R Z6663 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3666,Z7442,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3721,Z7573,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4744 u76 76) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1901,(R Z5691 u106 106),Z1901,Z1901⟩,⟨(R Z2989 u26 26),Z6721,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z221 65),Z3998,(R Z7724 u116 116),(R u65 Z221 65)⟩,⟨(R u88 Z1218 88),(R (R Z4959 u76 76) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2162 u46 46),(R Z5791 u38 38),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u127 Z3154 127),Z6920,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4188,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5125,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2526 113),Z6023,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),Z7056,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4555 u36 36) u38 38),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),(R Z5468 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2764,Z6442,Z2764,Z2764⟩,⟨Z3540,Z7331,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,Z7632,(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4829 u38 38),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u110 Z1968 110),(R Z5720 u38 38),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u127 Z3045 127),Z6781,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z275,Z4040,Z7757,Z275⟩,⟨(R u90 Z1267 90),(R (R Z5003 u38 38) u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2240 u111 111),(R Z5814 u38 38),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u110 Z3209 110),(R Z6943 u116 116),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z463,Z4358,Z463,Z463⟩,⟨Z1465,Z5147,Z1465,Z1465⟩,⟨(R u49 Z2543 49),Z6070,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,Z7107,Z3353,Z3353⟩⟩,⟨⟨Z708,(R (R Z4594 u38 38) u106 106),Z708,Z708⟩,⟨Z1712,(R Z5599 u38 38),Z1712,Z1712⟩,⟨Z2806,Z6535,Z2806,Z2806⟩,⟨Z3589,Z7360,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,Z7655,(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),(R (R Z4861 u36 36) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2029 u111 111),Z5746,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3087,Z6834,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4096 u76 76) u106 106),Z7806,(R u15 Z308 15)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z5021 u38 38) u76 76),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R Z2318 u46 46),(R Z5844 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3232 63),Z6980,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4470,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,(R Z5165 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2597 49),Z6126,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3437,Z7128,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z732 15),Z4642,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1786 u36 36),(R (R Z5618 u38 38) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2855,Z6594,Z2855,Z2855⟩,⟨Z3637,Z7424,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3878,Z7692,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1153 u24 24),(R Z4888 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z5768 u36 36) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3118 u116 116),(R Z6881 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z354,(R Z4152 u36 36),Z354,Z354⟩,⟨Z1370,(R Z5045 u76 76),Z1370,Z1370⟩,⟨(R u112 (R u110 Z2390 110) 112),Z5958,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨(R u127 Z3254 127),Z7001,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z590,(R Z4518 u38 38),Z590,Z590⟩,⟨Z1536,Z5191,Z1536,Z1536⟩,⟨(R u49 Z2706 49),Z6255,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3489,Z7161,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z754 79),Z4704,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1848,Z5662,Z1848,Z1848⟩,⟨(R u113 Z2940 113),(R Z6679 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3689,Z7451,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,Z7462,(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z4726,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5670 u36 36),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2953 113),(R Z6703 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z174,Z3883,Z7700,Z174⟩,⟨(R u88 Z1161 88),(R (R Z4911 u36 36) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2140,(R Z5774 u36 36),Z2140,Z2140⟩,⟨(R Z3123 u116 116),Z6889,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u40 Z371 40),Z4160,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1387,(R Z5056 u76 76),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5990,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7013 u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4528 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1550 u86 86),Z5441,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2732 113),Z6299,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R Z7170 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3729,(R Z7594 u116 116),(R u65 Z28 65)⟩,⟨Z935,(R Z4750 u76 76),Z935,Z935⟩,⟨Z1919,(R (R Z5708 u36 36) u38 38),Z1919,Z1919⟩,⟨Z3002,Z6729,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z233 65),(R Z4010 u36 36),Z7732,(R u65 Z233 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4982 u38 38) u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2217,(R (R Z5797 u38 38) u106 106),Z2217,Z2217⟩,⟨(R u127 Z3166 127),Z6927,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4326,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5131 u106 106),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2531 113),Z6038,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7066,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4568 u36 36),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u88 Z1646 88),(R (R Z5474 u38 38) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2782,Z6487,Z2782,Z2782⟩,⟨Z3559,Z7343,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3800,Z7638,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u22 Z1025 22),Z4837,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u40 Z1978 40),Z5726,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3057 127),Z6808,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z288,(R Z4052 u76 76),(R Z7766 u116 116),Z288⟩,⟨Z1287,(R Z5009 u76 76),Z1287,Z1287⟩,⟨Z2252,(R Z5821 u106 106),Z2252,Z2252⟩,⟨Z3214,Z6961,Z3214,Z3214⟩⟩,⟨⟨(R Z483 u26 26),Z4422,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1479,(R Z5152 u36 36),Z1479,Z1479⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6083,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3392,Z7113,Z3392,Z3392⟩⟩,⟨⟨(R u110 Z713 110),(R Z4610 u38 38),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1737 u38 38),Z5605,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2820 63),(R Z6558 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3613,Z7387,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,Z7665,(R u65 Z117 65)⟩,⟨(R u22 (R u18 Z1083 18) 22),(R Z4868 u38 38),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R (R Z5754 u36 36) u38 38) u106 106),(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨Z3094,Z6843,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z328 79),(R Z4114 u76 76),Z7817,(R u79 Z328 79)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z5027 u38 38) u76 76),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u110 Z2329 110),(R Z5852 u106 106),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3238 63),Z6986,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z567,Z4482,Z567,Z567⟩,⟨(R u22 Z1509 22),(R Z5173 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2634 113),Z6146,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,Z7135,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z738 15),(R Z4654 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1798,Z5630,Z1798,Z1798⟩,⟨(R u40 Z2876 40),(R Z6618 u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3645,Z7433,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3707,Z7478,(R u1 Z11 1)⟩,⟨(R u79 Z786 79),(R Z4733 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1892 u38 38),(R Z5675 u38 38),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2961,Z6711,Z2961,Z2961⟩⟩,⟨⟨(R u84 Z186 84),Z3915,Z7707,(R u84 Z186 84)⟩,⟨Z1168,(R Z4915 u76 76),Z1168,Z1168⟩,⟨Z2150,(R Z5781 u36 36),Z2150,Z2150⟩,⟨(R u63 Z3127 63),Z6893,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4170,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1392,Z5099,Z1392,Z1392⟩,⟨(R u49 Z2509 49),Z5998,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z7026,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4542,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5457 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),Z6311,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3527,Z7295,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3738,Z7604,(R u65 Z32 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4759 u38 38),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u110 Z1955 110),(R Z5712 u36 36),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z3012 u106 106),Z6738,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z244,Z4018,Z7740,Z244⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z4986 u76 76),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2224,(R Z5802 u38 38),Z2224,Z2224⟩,⟨(R Z3198 u46 46),Z6933,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4336 u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1429 84),(R Z5138 u36 36),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2535 113),Z6054,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,Z7072,Z3320,Z3320⟩⟩,⟨⟨(R Z697 u46 46),(R Z4579 u36 36),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5480 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2793,Z6495,Z2793,Z2793⟩,⟨Z3575,(R Z7350 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,Z7643,(R u65 Z66 65)⟩,⟨(R Z1049 u17 17),(R Z4849 u36 36),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2015,(R Z5733 u106 106),Z2015,Z2015⟩,⟨Z3068,Z6819,Z3068,Z3068⟩⟩,⟨⟨(R Z296 u86 86),(R Z4078 u76 76),Z7785,(R Z296 u86 86)⟩,⟨(R u90 Z1320 90),(R (R Z5013 u36 36) u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u112 Z2273 112),Z5827,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3218,Z6971,Z3218,Z3218⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4436 u38 38),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1490,(R Z5157 u38 38),Z1490,Z1490⟩,⟨(R u113 Z2572 113),Z6095,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,Z7118,Z3397,Z3397⟩⟩,⟨⟨(R u110 Z717 110),(R Z4620 u38 38),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1757,(R Z5609 u36 36),Z1757,Z1757⟩,⟨(R u127 Z2840 127),Z6566,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3617,Z7397,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,Z7677,(R u65 Z128 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R Z4873 u38 38),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨Z2104,(R (R Z5759 u36 36) u38 38),Z2104,Z2104⟩,⟨Z3100,(R Z6853 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z340 79),Z4130,(R Z7841 u116 116),(R u79 Z340 79)⟩,⟨Z1349,(R Z5031 u76 76),Z1349,Z1349⟩,⟨(R u112 (R u110 Z2376 110) 112),Z5860,(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨(R u63 Z3244 63),Z6991,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z580,Z4496,Z580,Z580⟩,⟨Z1516,Z5178,Z1516,Z1516⟩,⟨Z2658,(R Z6159 u116 116),Z2658,Z2658⟩,⟨Z3460,Z7144,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z744 79),(R Z4670 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1810,Z5638,Z1810,Z1810⟩,⟨(R (R Z2906 u104 104) u116 116),Z6627,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3661,Z7438,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R Z7487 u116 116),(R u65 Z20 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R Z4740 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1897,(R Z5687 u106 106),Z1897,Z1897⟩,⟨Z2971,Z6718,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z207 1),Z3980,(R Z7720 u116 116),(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4955 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2157 u46 46),(R Z5788 u36 36),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u127 Z3151 127),Z6899,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4182,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1401,(R Z5118 u38 38),Z1401,Z1401⟩,⟨(R u49 Z2518 49),Z6011,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R Z7034 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4550,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5464 u36 36) u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2753,Z6342,Z2753,Z2753⟩,⟨Z3536,Z7306,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z7626,(R u1 Z37 1)⟩,⟨(R u84 Z951 84),(R Z4806 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u110 Z1959 110),(R Z5717 u38 38),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u63 Z3024 63),Z6768,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u22 Z261 22),Z4026,Z7747,(R u22 Z261 22)⟩,⟨(R u90 Z1262 90),(R (R Z4992 u36 36) u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2236 u111 111),(R Z5808 u38 38),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3202 u46 46),Z6937,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z455,(R Z4344 u106 106),Z455,Z455⟩,⟨(R u84 Z1438 84),Z5143,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2540 113),Z6065,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,Z7081,Z3326,Z3326⟩⟩,⟨⟨Z705,(R Z4588 u36 36),Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5506,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2803 u86 86),(R Z6523 u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3582,Z7356,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7649 u116 116),Z88⟩,⟨Z1069,Z4857,Z1069,Z1069⟩,⟨(R (R Z2025 u104 104) u111 111),Z5738,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3084,Z6828,Z3084,Z3084⟩⟩,⟨⟨Z300,(R (R Z4088 u38 38) u76 76),(R Z7794 u116 116),Z300⟩,⟨(R u90 Z1327 90),(R (R Z5018 u36 36) u76 76),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5838 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u110 Z3222 110),Z6976,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u15 Z519 15),Z4452,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1496,(R Z5162 u38 38),Z1496,Z1496⟩,⟨Z2594,Z6110,Z2594,Z2594⟩,⟨Z3420,(R Z7125 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z728 15),Z4630,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1762 u106 106),(R Z5614 u36 36),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2849 127),Z6582,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3632,Z7421,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7685 u116 116),Z141⟩,⟨Z1142,(R Z4884 u106 106),Z1142,Z1142⟩,⟨Z2121,(R Z5763 u36 36),Z2121,Z2121⟩,⟨Z3110,Z6872,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z346 79),Z4146,Z7848,(R u79 Z346 79)⟩,⟨Z1366,(R (R Z5040 u76 76) u106 106),Z1366,Z1366⟩,⟨(R u110 Z2383 110),Z5915,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3250 127),(R Z6998 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z587,Z4512,Z587,Z587⟩,⟨Z1530,Z5184,Z1530,Z1530⟩,⟨(R (R Z2672 u20 20) u36 36),Z6234,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3465,Z7151,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z749 79),Z4692,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,(R Z5656 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2927 49),Z6667,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3668,Z7443,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,Z7577,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4745 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1905,(R Z5692 u106 106),Z1905,Z1905⟩,⟨(R Z2990 u26 26),Z6722,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z225 65),Z4000,Z7725,(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4963 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2189,(R Z5793 u38 38),Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z6921,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4318,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5126,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2527 113),Z6026,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),Z7057,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z669,(R (R Z4556 u36 36) u38 38),Z669,Z669⟩,⟨Z1629,(R Z5470 u36 36),Z1629,Z1629⟩,⟨(R u22 Z2768 22),Z6446,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3542,Z7332,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3793,Z7633,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4831 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1969,(R Z5722 u38 38),Z1969,Z1969⟩,⟨(R u127 Z3049 127),Z6782,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z277,Z4042,Z7758,Z277⟩,⟨(R u90 Z1268 90),(R Z5004 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2241 u111 111),(R Z5815 u38 38),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3210,Z6944,Z3210,Z3210⟩⟩,⟨⟨Z470,Z4360,Z470,Z470⟩,⟨Z1468,(R (R Z5148 u36 36) u38 38),Z1468,Z1468⟩,⟨(R u49 Z2544 49),Z6071,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,Z7108,Z3357,Z3357⟩⟩,⟨⟨Z709,(R (R Z4595 u38 38) u106 106),Z709,Z709⟩,⟨(R (R Z1733 u36 36) u38 38),Z5600,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u63 Z2808 63),Z6538,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3591,Z7361,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3848,(R Z7657 u116 116),(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),(R Z4862 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2040 40),Z5750,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3089,(R Z6836 u116 116),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z309 15),(R Z4098 u76 76),Z7807,(R u15 Z309 15)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R Z2319 u46 46),(R Z5845 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3233 63),Z6981,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4472,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1502 22),Z5166,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2598 49),Z6130,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3439,Z7129,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z733 15),Z4644,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1788 u36 36),(R Z5619 u38 38),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2859,Z6595,Z2859,Z2859⟩,⟨Z3639,Z7425,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3879,(R Z7694 u116 116),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1154 u24 24),Z4903,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2134 u106 106),(R (R Z5769 u36 36) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3119 u116 116),Z6883,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4154 u38 38),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1375,(R Z5046 u76 76),Z1375,Z1375⟩,⟨(R u110 Z2394 110),Z5970,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3256 127),Z7004,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z591,(R Z4520 u38 38),Z591,Z591⟩,⟨(R u90 Z1538 90),Z5192,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2707 49),Z6286,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,Z7162,Z3491,Z3491⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4706,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1853,(R (R Z5663 u36 36) u38 38),Z1853,Z1853⟩,⟨(R u113 Z2943 113),Z6683,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3690,Z7452,Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3697,(R Z7465 u116 116),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),Z4728,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5671 u36 36),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2955 113),(R Z6706 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3885,Z7703,(R u84 Z177 84)⟩,⟨(R u88 Z1162 88),(R (R Z4912 u38 38) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2144,(R Z5777 u36 36),Z2144,Z2144⟩,⟨Z3124,Z6890,Z3124,Z3124⟩⟩,⟨⟨(R Z374 u24 24),(R Z4162 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1388,(R Z5092 u36 36),Z1388,Z1388⟩,⟨(R u112 (R u110 Z2492 110) 112),Z5991,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3264,Z7022,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),Z4532,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5445 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2733 113),Z6303,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,(R Z7171 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3732,Z7595,(R u65 Z29 65)⟩,⟨Z937,Z4755,Z937,Z937⟩,⟨Z1920,(R Z5709 u36 36),Z1920,Z1920⟩,⟨(R u90 Z3004 90),Z6730,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4012 u36 36),Z7733,(R u65 Z237 65)⟩,⟨Z1235,(R Z4983 u76 76),Z1235,Z1235⟩,⟨Z2218,(R (R Z5799 u38 38) u106 106),Z2218,Z2218⟩,⟨Z3175,(R Z6929 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),Z4328,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1424 90),Z5135,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2532 113),Z6042,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,Z7067,Z3317,Z3317⟩⟩,⟨⟨(R Z694 u46 46),(R Z4570 u36 36),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u88 Z1647 88),(R Z5476 u38 38),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2787,Z6490,Z2787,Z2787⟩,⟨Z3560,Z7344,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R Z7640 u116 116),(R u65 Z62 65)⟩,⟨(R u22 Z1027 22),(R Z4839 u36 36),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u40 Z1980 40),Z5727,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z3061 127),Z6816,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z291,(R Z4062 u76 76),(R Z7767 u116 116),Z291⟩,⟨(R u90 Z1315 90),(R Z5010 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2258,(R Z5822 u106 106),Z2258,Z2258⟩,⟨(R u110 Z3215 110),(R Z6968 u116 116),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R Z484 u26 26),Z4426,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1480,(R Z5154 u36 36),Z1480,Z1480⟩,⟨(R u49 Z2549 49),(R Z6090 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,(R Z7115 u116 116),Z3393,Z3393⟩⟩,⟨⟨Z714,(R Z4612 u38 38),Z714,Z714⟩,⟨Z1750,Z5606,Z1750,Z1750⟩,⟨(R u63 Z2826 63),(R Z6559 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,Z7390,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,Z7673,(R u65 Z118 65)⟩,⟨(R u22 Z1086 22),(R (R Z4869 u38 38) u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R Z5755 u36 36) u38 38),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨Z3095,(R Z6845 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z331 79),(R Z4116 u76 76),Z7835,(R u79 Z331 79)⟩,⟨Z1341,(R (R Z5028 u38 38) u76 76),Z1341,Z1341⟩,⟨(R u110 Z2330 110),Z5854,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3239 63),Z6987,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z568,(R Z4488 u106 106),Z568,Z568⟩,⟨Z1510,(R Z5175 u106 106),Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z6147,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,Z7136,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z741 15),(R Z4656 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1799,(R Z5633 u106 106),Z1799,Z1799⟩,⟨(R Z2881 u24 24),(R Z6619 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3647,Z7434,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,(R Z7480 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R Z4736 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1893 u38 38),(R Z5677 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2965,Z6713,Z2965,Z2965⟩⟩,⟨⟨(R Z189 u76 76),Z3971,Z7710,(R Z189 u76 76)⟩,⟨Z1171,(R Z4919 u76 76),Z1171,Z1171⟩,⟨Z2151,(R Z5782 u36 36),Z2151,Z2151⟩,⟨(R u63 Z3128 63),Z6895,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z390,Z4172,Z390,Z390⟩,⟨Z1393,Z5100,Z1393,Z1393⟩,⟨(R u49 Z2511 49),Z5999,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3269 63),(R Z7028 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4544,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5461,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2744 113),Z6314,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3528,Z7296,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3739,(R Z7609 u116 116),(R u65 Z34 65)⟩,⟨(R u84 Z948 84),(R Z4761 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1956,(R Z5714 u36 36),Z1956,Z1956⟩,⟨Z3018,Z6742,Z3018,Z3018⟩⟩,⟨⟨Z247,Z4020,Z7742,Z247⟩,⟨(R (R Z1257 u17 17) u26 26),(R Z4988 u76 76),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2225,(R Z5804 u38 38),Z2225,Z2225⟩,⟨Z3199,Z6934,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z449 65),Z4338,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5139 u38 38),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u113 Z2536 113),Z6058,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,Z7076,Z3321,Z3321⟩⟩,⟨⟨Z702,(R Z4580 u36 36),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5489 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2800,Z6502,Z2800,Z2800⟩,⟨Z3578,Z7351,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,Z7644,(R u65 Z68 65)⟩,⟨Z1063,(R Z4850 u38 38),Z1063,Z1063⟩,⟨Z2016,(R Z5735 u106 106),Z2016,Z2016⟩,⟨Z3071,Z6824,Z3071,Z3071⟩⟩,⟨⟨(R Z297 u86 86),(R Z4080 u76 76),Z7786,(R Z297 u86 86)⟩,⟨(R u90 Z1321 90),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u112 Z2274 112),Z5830,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u110 Z3219 110),Z6972,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨Z512,Z4440,Z512,Z512⟩,⟨Z1491,(R (R Z5158 u38 38) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2573 113),Z6097,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,Z7119,Z3412,Z3412⟩⟩,⟨⟨Z718,(R Z4622 u106 106),Z718,Z718⟩,⟨(R Z1759 u106 106),(R (R Z5610 u36 36) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u127 Z2841 127),Z6567,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3618,Z7411,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R Z7679 u116 116),(R u65 Z129 65)⟩,⟨(R u22 Z1096 22),(R Z4874 u38 38),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2107,(R (R Z5760 u36 36) u38 38),Z2107,Z2107⟩,⟨Z3101,Z6854,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z341 79),Z4132,Z7842,(R u79 Z341 79)⟩,⟨Z1355,(R Z5034 u76 76),Z1355,Z1355⟩,⟨(R u112 (R u110 Z2377 110) 112),Z5862,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨(R u63 Z3247 63),Z6992,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z581,Z4502,Z581,Z581⟩,⟨(R u22 Z1520 22),Z5180,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2668 u36 36),Z6163,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3462,Z7146,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z745 79),(R Z4672 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1812,Z5650,Z1812,Z1812⟩,⟨Z2912,Z6655,Z2912,Z2912⟩,⟨Z3663,Z7439,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z7488,(R u65 Z21 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R Z4741 u36 36) u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1899,(R Z5688 u106 106),Z1899,Z1899⟩,⟨Z2976,Z6719,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z211 1),Z3990,Z7721,(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z4956 u36 36) u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2158 u46 46),(R (R Z5789 u38 38) u106 106),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u127 Z3152 127),Z6900,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4184,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1404,(R Z5120 u106 106),Z1404,Z1404⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6018 u116 116),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3292 127),(R Z7035 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4552,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,(R Z5465 u36 36),Z1606,Z1606⟩,⟨Z2755,Z6346,Z2755,Z2755⟩,⟨Z3538,Z7322,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3765,(R Z7630 u116 116),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u84 Z952 84),Z4827,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1960,(R (R Z5718 u38 38) u106 106),Z1960,Z1960⟩,⟨(R u63 Z3025 63),Z6769,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u22 Z264 22),Z4030,Z7754,(R u22 Z264 22)⟩,⟨(R u90 Z1264 90),(R (R Z4993 u38 38) u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2237 u111 111),(R Z5809 u38 38),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3203 u46 46),Z6940,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z459,Z4346,Z459,Z459⟩,⟨Z1447,Z5145,Z1447,Z1447⟩,⟨Z2541,Z6066,Z2541,Z2541⟩,⟨Z3351,Z7105,Z3351,Z3351⟩⟩,⟨⟨(R u110 Z706 110),(R Z4590 u38 38),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5592,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2804 u86 86),Z6526,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3585,Z7357,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3832,Z7650,(R u1 Z89 1)⟩,⟨(R Z1070 u86 86),Z4858,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5741,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3085,Z6829,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z302 15),(R Z4090 u76 76),Z7796,(R u15 Z302 15)⟩,⟨(R u90 Z1330 90),(R (R Z5019 u36 36) u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2295,(R Z5840 u106 106),Z2295,Z2295⟩,⟨(R u110 Z3223 110),Z6977,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u15 Z531 15),Z4466,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1497,(R Z5163 u38 38),Z1497,Z1497⟩,⟨(R u49 Z2595 49),Z6118,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3432,Z7126,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z730 15),Z4632,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1763 u106 106),(R Z5615 u36 36),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2850 127),Z6583,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3633,Z7422,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z146,Z3876,Z7687,Z146⟩,⟨(R Z1150 u24 24),(R Z4886 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5766 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3113,Z6873,Z3113,Z3113⟩⟩,⟨⟨Z349,Z4148,(R Z7852 u116 116),Z349⟩,⟨Z1367,(R (R Z5041 u76 76) u106 106),Z1367,Z1367⟩,⟨(R u112 (R u110 Z2388 110) 112),Z5954,(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨(R u127 Z3252 127),Z6999,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z588,(R Z4515 u36 36),Z588,Z588⟩,⟨(R u90 Z1532 90),Z5185,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6235,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3467,Z7158,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z751 79),Z4698,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1817,Z5660,Z1817,Z1817⟩,⟨(R u49 Z2930 49),Z6669,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3670,Z7447,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,(R Z7585 u116 116),(R u65 Z25 65)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R Z4746 u76 76),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z1911,Z5693,Z1911,Z1911⟩,⟨Z2992,Z6725,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z226 65),Z4002,Z7726,(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4964 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2191,(R Z5794 u38 38),Z2191,Z2191⟩,⟨(R u127 Z3163 127),Z6922,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4320,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5127,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2528 113),Z6027,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7058,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z671,(R Z4558 u36 36),Z671,Z671⟩,⟨(R Z1630 u24 24),(R Z5471 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u22 Z2771 22),Z6454,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3543,Z7333,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,Z7634,(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4832,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u110 Z1970 110),(R Z5723 u38 38),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u127 Z3050 127),Z6783,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z282,Z4046,(R Z7760 u116 116),Z282⟩,⟨Z1273,(R (R Z5005 u76 76) u106 106),Z1273,Z1273⟩,⟨Z2242,(R Z5816 u38 38),Z2242,Z2242⟩,⟨(R u110 Z3211 110),Z6945,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z472,Z4362,Z472,Z472⟩,⟨Z1470,(R Z5149 u36 36),Z1470,Z1470⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6078,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3359,Z7109,Z3359,Z3359⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4596 u38 38) u106 106),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5601 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u63 Z2811 63),Z6539,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3593,Z7368,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,Z7658,(R u1 Z104 1)⟩,⟨Z1075,(R Z4863 u36 36),Z1075,Z1075⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),Z5751,(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨Z3091,Z6837,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z314 15),(R Z4100 u76 76),Z7810,(R u15 Z314 15)⟩,⟨(R u90 Z1337 90),(R (R Z5023 u38 38) u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u110 Z2326 110),(R Z5846 u106 106),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3234 63),Z6982,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4476 u36 36),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1503,Z5167,Z1503,Z1503⟩,⟨(R u49 Z2610 49),Z6131,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3445,Z7131,Z3445,Z3445⟩⟩,⟨⟨(R u15 Z734 15),Z4646,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1789 u36 36),(R Z5622 u38 38),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2860,Z6599,Z2860,Z2860⟩,⟨Z3641,Z7429,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3880,Z7695,(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 Z1156 88),(R Z4906 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,(R (R Z5771 u36 36) u106 106),Z2135,Z2135⟩,⟨Z3120,Z6885,Z3120,Z3120⟩⟩,⟨⟨(R u40 Z360 40),(R Z4155 u38 38),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1377,(R Z5048 u76 76),Z1377,Z1377⟩,⟨(R u110 (R Z2399 u106 106) 110),Z5982,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨(R u127 Z3257 127),(R Z7006 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,Z4522,Z618,Z618⟩,⟨(R u90 Z1539 90),Z5432,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2719 49),Z6287,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,(R Z7164 u116 116),Z3493,Z3493⟩⟩,⟨⟨Z758,Z4708,Z758,Z758⟩,⟨Z1859,(R (R Z5665 u36 36) u106 106),Z1859,Z1859⟩,⟨(R u113 Z2946 113),Z6686,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3691,Z7455,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3703,(R Z7476 u116 116),(R u1 Z8 1)⟩,⟨(R u15 Z764 15),Z4730,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5673 u38 38) u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2956 113),(R Z6707 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3886,Z7704,(R u84 Z179 84)⟩,⟨(R u88 Z1165 88),(R Z4913 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2145,(R Z5778 u36 36),Z2145,Z2145⟩,⟨(R u63 Z3125 63),Z6891,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z380,(R Z4164 u106 106),Z380,Z380⟩,⟨Z1389,(R Z5093 u38 38),Z1389,Z1389⟩,⟨(R u112 (R u110 Z2493 110) 112),Z5994,(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨(R u63 Z3265 63),(R Z7024 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z643,Z4534,Z643,Z643⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5454 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),Z6306,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3505,Z7172,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,Z7596,(R u65 Z30 65)⟩,⟨(R (R Z939 u17 17) u20 20),Z4757,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1922,(R (R Z5710 u36 36) u106 106),Z1922,Z1922⟩,⟨(R u90 Z3006 90),Z6736,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4014 u38 38),(R Z7738 u116 116),(R u65 Z238 65)⟩,⟨Z1247,(R (R Z4984 u76 76) u106 106),Z1247,Z1247⟩,⟨Z2219,(R (R Z5800 u38 38) u106 106),Z2219,Z2219⟩,⟨Z3177,Z6930,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),(R Z4332 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1425 84),Z5136,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2533 113),Z6043,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,Z7070,Z3318,Z3318⟩⟩,⟨⟨(R Z695 u46 46),(R Z4572 u36 36),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1655,(R Z5478 u38 38),Z1655,Z1655⟩,⟨Z2790,Z6491,Z2790,Z2790⟩,⟨Z3561,Z7347,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,Z7641,(R u65 Z63 65)⟩,⟨(R u22 Z1032 22),(R Z4840 u38 38),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R u40 Z1981 40),Z5730,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u127 Z3062 127),Z6817,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4074 u76 76),Z7768,(R Z294 u86 86)⟩,⟨(R u90 Z1317 90),(R Z5011 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2263 u36 36) u48 48),Z5823,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3216,Z6969,Z3216,Z3216⟩⟩,⟨⟨(R u90 Z491 90),Z4428,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1481,(R Z5155 u36 36),Z1481,Z1481⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6091 u116 116),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3394,Z7116,Z3394,Z3394⟩⟩,⟨⟨(R u110 Z715 110),(R Z4616 u38 38),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1751,Z5607,Z1751,Z1751⟩,⟨(R u127 Z2834 127),Z6562,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3615,Z7391,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R Z7675 u116 116),(R u65 Z126 65)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z4870 u38 38),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z2083,(R (R Z5756 u36 36) u38 38),Z2083,Z2083⟩,⟨Z3096,Z6846,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z334 79),(R Z4118 u76 76),Z7836,(R u79 Z334 79)⟩,⟨Z1343,(R (R Z5029 u76 76) u106 106),Z1343,Z1343⟩,⟨Z2341,Z5855,Z2341,Z2341⟩,⟨(R u63 Z3241 63),(R Z6989 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z573,Z4492,Z573,Z573⟩,⟨(R u22 Z1514 22),(R Z5176 u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2636 113),Z6151,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,Z7139,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z742 79),(R Z4664 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1800,(R Z5636 u106 106),Z1800,Z1800⟩,⟨(R u88 Z2889 88),Z6622,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3649,Z7435,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3710,Z7481,(R (R u1 Z18 1) u17 17)⟩,⟨(R u112 (R u79 Z788 79) 112),(R Z4738 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1894 u38 38),(R Z5678 u38 38),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2966,Z6715,Z2966,Z2966⟩⟩,⟨⟨Z194,(R Z3974 u76 76),Z7711,Z194⟩,⟨Z1181,(R Z4920 u76 76),Z1181,Z1181⟩,⟨Z2152,(R Z5786 u36 36),Z2152,Z2152⟩,⟨(R u63 Z3139 63),Z6896,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4178,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1394,Z5116,Z1394,Z1394⟩,⟨(R u49 Z2514 49),Z6006,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),Z7029,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4546,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5462,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),Z6318,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3531,Z7297,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3741,Z7611,Z35⟩,⟨(R u84 Z949 84),Z4766,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1957,(R Z5715 u36 36),Z1957,Z1957⟩,⟨(R u63 Z3019 63),Z6746,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u22 Z250 22),(R Z4022 u106 106),(R Z7745 u116 116),(R u22 Z250 22)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z4989 u76 76),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2229,(R Z5805 u38 38),Z2229,Z2229⟩,⟨(R Z3200 u46 46),Z6935,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u65 Z450 65),Z4340,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1433 90),(R Z5141 u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2537 113),Z6062,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R Z7079 u116 116),Z3324,Z3324⟩⟩,⟨⟨Z703,(R Z4584 u36 36),Z703,Z703⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5491 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2801 u86 86),Z6510,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3579,Z7352,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,Z7646,(R u65 Z70 65)⟩,⟨Z1064,(R Z4852 u106 106),Z1064,Z1064⟩,⟨Z2022,(R Z5736 u106 106),Z2022,Z2022⟩,⟨Z3073,(R Z6826 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4084 u36 36) u76 76),Z7789,(R Z298 u86 86)⟩,⟨(R u90 Z1324 90),(R (R Z5015 u36 36) u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2276,Z5831,Z2276,Z2276⟩,⟨(R u110 Z3220 110),Z6973,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4444 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1494,(R Z5159 u38 38),Z1494,Z1494⟩,⟨(R u113 Z2575 113),Z6098,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,Z7120,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z726 15),(R Z4624 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1760 u106 106),(R Z5611 u36 36),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u127 Z2846 127),Z6571,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3619,Z7412,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,Z7680,(R u65 Z130 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4875 u38 38),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2108,(R (R Z5761 u36 36) u106 106),Z2108,Z2108⟩,⟨Z3107,(R Z6860 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z343 79),Z4140,(R Z7846 u116 116),(R u79 Z343 79)⟩,⟨Z1356,(R (R Z5037 u76 76) u106 106),Z1356,Z1356⟩,⟨(R u112 (R u110 Z2378 110) 112),Z5866,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨(R u127 Z3248 127),Z6995,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z582,Z4506,Z582,Z582⟩,⟨(R u90 Z1527 90),Z5181,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6166,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3463,(R Z7149 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z747 79),Z4676,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,(R Z5653 u36 36),Z1813,Z1813⟩,⟨(R u49 Z2920 49),(R Z6662 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3665,(R Z7441 u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7568,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4742 u38 38) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1900,(R Z5690 u106 106),Z1900,Z1900⟩,⟨Z2977,Z6720,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z213 1),Z3992,Z7722,(R u1 Z213 1)⟩,⟨(R u88 Z1216 88),(R (R Z4957 u38 38) u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2159 u46 46),(R Z5790 u38 38),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 Z3153 127),Z6917,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,Z4186,Z406,Z406⟩,⟨Z1413,Z5121,Z1413,Z1413⟩,⟨(R u113 Z2525 113),Z6022,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7036,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4554 u36 36) u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),(R (R Z5466 u36 36) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u22 Z2762 22),Z6406,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3539,Z7330,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3767,(R Z7631 u116 116),(R u1 Z39 1)⟩,⟨Z969,(R Z4828 u36 36),Z969,Z969⟩,⟨(R u110 Z1967 110),(R Z5719 u38 38),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u63 Z3037 63),Z6777,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4038,(R Z7756 u116 116),(R Z269 u38 38)⟩,⟨(R u90 Z1265 90),(R (R Z5002 u36 36) u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2238 u111 111),(R Z5810 u38 38),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3208,Z6941,Z3208,Z3208⟩⟩,⟨⟨Z460,Z4350,Z460,Z460⟩,⟨Z1464,Z5146,Z1464,Z1464⟩,⟨(R u49 Z2542 49),Z6067,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,Z7106,Z3352,Z3352⟩⟩,⟨⟨(R u110 Z707 110),(R Z4592 u38 38),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5598 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2805 u86 86),Z6534,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3586,(R Z7359 u116 116),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3843,Z7651,(R u1 Z90 1)⟩,⟨(R Z1071 u86 86),(R (R Z4859 u36 36) u38 38),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5742,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3086,Z6833,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z305 15),(R Z4092 u76 76),(R Z7805 u116 116),(R u15 Z305 15)⟩,⟨(R u90 Z1333 90),(R (R Z5020 u36 36) u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2315,(R Z5842 u106 106),Z2315,Z2315⟩,⟨Z3225,(R Z6979 u116 116),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z550 79),Z4468,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,(R Z5164 u38 38),Z1499,Z1499⟩,⟨(R u49 Z2596 49),Z6122,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3434,Z7127,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z731 15),Z4640,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R Z5616 u36 36),Z1765,Z1765⟩,⟨(R u127 Z2852 127),(R Z6590 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3635,Z7423,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z152,Z3877,Z7691,Z152⟩,⟨(R Z1151 u24 24),(R Z4887 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2131 u106 106),(R Z5767 u36 36),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3116,Z6876,Z3116,Z3116⟩⟩,⟨⟨Z353,(R Z4151 u36 36),Z353,Z353⟩,⟨Z1369,(R Z5042 u76 76),Z1369,Z1369⟩,⟨(R u112 (R u110 Z2389 110) 112),Z5955,(R u112 (R u110 Z2389 110) 112),(R u112 (R u110 Z2389 110) 112)⟩,⟨(R u127 Z3253 127),Z7000,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z589,(R Z4516 u36 36),Z589,Z589⟩,⟨(R u90 Z1533 90),Z5190,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2700,Z6250,Z2700,Z2700⟩,⟨Z3488,(R Z7160 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z752 79),Z4702,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1846,Z5661,Z1846,Z1846⟩,⟨(R u49 Z2932 49),(R Z6678 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3686,(R Z7450 u116 116),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3725,Z7586,(R u65 Z26 65)⟩,⟨Z917,(R Z4748 u76 76),Z917,Z917⟩,⟨Z1913,Z5700,Z1913,Z1913⟩,⟨(R u90 Z2995 90),Z6726,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z227 65),Z4006,(R Z7730 u116 116),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4980 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2212,(R Z5795 u38 38),Z2212,Z2212⟩,⟨(R u127 Z3164 127),Z6923,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4322,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5128 u36 36),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2529 113),Z6030,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),Z7062,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z688,(R Z4560 u36 36),Z688,Z688⟩,⟨(R Z1631 u24 24),(R Z5472 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2774 u38 38),Z6474,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3553,Z7338,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3795,Z7635,(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z4833,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R Z1973 u104 104),(R Z5724 u38 38),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z3051 127),(R Z6790 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z284,Z4048,Z7761,Z284⟩,⟨Z1274,(R Z5006 u76 76),Z1274,Z1274⟩,⟨Z2245,(R Z5817 u106 106),Z2245,Z2245⟩,⟨Z3212,Z6959,Z3212,Z3212⟩⟩,⟨⟨Z474,Z4366,Z474,Z474⟩,⟨Z1471,(R (R Z5150 u36 36) u106 106),Z1471,Z1471⟩,⟨(R u49 Z2546 49),Z6079,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,Z7110,Z3375,Z3375⟩⟩,⟨⟨Z711,(R Z4600 u38 38),Z711,Z711⟩,⟨(R (R Z1735 u36 36) u38 38),Z5602,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2814 63),Z6547,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3594,Z7369,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,Z7662,(R u65 Z115 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z4866 u36 36),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),Z5752,(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨Z3092,Z6838,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z317 15),(R Z4102 u76 76),Z7811,(R u15 Z317 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z5024 u38 38) u76 76),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u110 Z2327 110),(R Z5850 u106 106),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3235 63),Z6983,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4478 u38 38),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,Z5170,Z1504,Z1504⟩,⟨(R u113 Z2632 113),Z6138,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,Z7132,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z735 15),Z4648,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1796,(R Z5623 u38 38),Z1796,Z1796⟩,⟨(R u40 Z2865 40),Z6607,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3642,(R Z7431 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3881,Z7696,(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 Z1158 88),(R Z4908 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2138,(R (R Z5772 u36 36) u106 106),Z2138,Z2138⟩,⟨(R Z3121 u116 116),Z6886,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4156 u38 38),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1381,(R Z5050 u76 76),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5986,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),Z7007,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4524,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1542,(R Z5434 u38 38),Z1542,Z1542⟩,⟨(R u113 Z2727 113),Z6291,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,Z7165,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z759 15),Z4722,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5667 u36 36),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2947 113),Z6687,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3692,(R Z7458 u116 116),Z3692,Z3692⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39577 ok39577)
