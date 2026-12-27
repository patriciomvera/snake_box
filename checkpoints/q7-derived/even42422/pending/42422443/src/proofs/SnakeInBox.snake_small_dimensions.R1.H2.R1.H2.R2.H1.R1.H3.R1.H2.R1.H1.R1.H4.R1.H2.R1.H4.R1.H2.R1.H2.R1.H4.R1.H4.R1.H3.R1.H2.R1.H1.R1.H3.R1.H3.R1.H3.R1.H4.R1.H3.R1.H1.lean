import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s33882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 891810587452260400) (lf 57349)) (node (lf 10537361557) (lf 6715299469142098378768) (lf 10537361557) (lf 10537361557)) (node (lf 12550758555) (lf 1004392885984198664) (lf 12550758555) (lf 12550758555)) (node (lf 139103053766869) (lf 1062960575552520266) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 2751668233) (lf 3506487) (lf 8707800060372300988486) (lf 2751668233)) (node (lf 1351717) (lf 783709903146827800) (lf 1351717) (lf 1351717)) (node (lf 963883583311200390) (lf 1004423672578670604) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175128745) (lf 8117333079141820743688) (lf 16175128745) (lf 16175128745))) (node (node (lf 7600842263877932630150) (lf 3285391) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1053944578863022218) (lf 105564391079976) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813078204559) (lf 1062954526426628132) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194321) (lf 945832893065068556) (lf 16175194321) (lf 16175194321))) (node (node (lf 1677910035) (lf 837759151358033948) (lf 1677910035) (lf 1677910035)) (node (lf 1466517) (lf 138550948364346) (lf 1466517) (lf 1466517)) (node (lf 121510330785941) (lf 936846585403932722) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846250203) (lf 882795691481890852) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1204363) (lf 3178773) (lf 1062957271447273520) (lf 1204363)) (node (lf 270363) (lf 92368640737296) (lf 270363) (lf 270363)) (node (lf 138551351525532) (lf 891787499385962504) (lf 138551351525532) (lf 138551351525532)) (node (lf 843877) (lf 1062964968028889170) (lf 843877) (lf 843877))) (node (node (lf 5033271307) (lf 3178821) (lf 5033271307) (lf 5033271307)) (node (lf 100617059377319) (lf 10201169944) (lf 100617059377319) (lf 100617059377319)) (node (lf 99740291233316286277107722) (lf 860288693830090772) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 7674674271766769500168) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697043081) (lf 3449251) (lf 114908697043081) (lf 114908697043081)) (node (lf 91276186993368266130636814) (lf 1080956277599633448) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7583965201) (lf 1062954526560845862) (lf 7583965201) (lf 7583965201)) (node (lf 16577880243) (lf 8117477196528920117260) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253401) (lf 954858784151855150) (lf 1253401) (lf 1253401)) (node (lf 31339772796951) (lf 14227767372) (lf 31339772796951) (lf 31339772796951)) (node (lf 14430134471) (lf 1004418177973239864) (lf 14430134471) (lf 14430134471)) (node (lf 141304224719085) (lf 9002893903664964468772) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630814725) (lf 3408159) (lf 1098992666072973360) (lf 4630814725)) (node (lf 1269911) (lf 7822284257551779889168) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268019740704) (lf 1098953083654496264) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925315) (lf 6789032397843495747592) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932939) (lf 3457357) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339370061863) (lf 756690507358601244) (lf 31339370061863) (lf 31339370061863)) (node (lf 42336231399437) (lf 1004423673115541524) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091627) (lf 8707529812508821061644) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622121) (lf 116559910174766) (lf 35737416622121) (lf 35737416622121)) (node (lf 102158438020456222074355730) (lf 1098983323848310826) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549845) (lf 936830091722620948) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393365) (lf 927847087293972544) (lf 12416393365) (lf 12416393365)) (node (lf 9076653868811560468630) (lf 119861129461846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 945863680263340100) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 8707628905994274553894) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4765048839) (lf 3522857) (lf 9003002001051137835064) (lf 4765048839)) (node (lf 4362346513) (lf 9664659472) (lf 4362346513) (lf 4362346513)) (node (lf 55531042086981) (lf 882810539720867852) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 7231862342004387381256) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3391835) (lf 1171471) (lf 1171471)) (node (lf 12416524453) (lf 7084333443002902364200) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947084) (lf 882795693293994020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194287) (lf 7674593209172499939340) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981046451145187332) (lf 89619861962768) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 63225878470707) (lf 981884780365316150) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995625029) (lf 120959097602096) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 9003001981259928535060) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698127515) (lf 14228414548) (lf 14698127515) (lf 14698127515)) (node (lf 12416639129) (lf 12818571312) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029609626) (lf 945864779774967878) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 891806189405732906) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 155655) (lf 3293443) (lf 1062947375842476080) (lf 155655)) (node (lf 14832345243) (lf 8855121781696298680336) (lf 14832345243) (lf 14832345243)) (node (lf 138001260044443) (lf 765686709819359240) (lf 138001260044443) (lf 138001260044443)) (node (lf 138553297944788) (lf 1098989367538212938) (lf 138553297944788) (lf 138553297944788))) (node (node (lf 92919001325703) (lf 3391803) (lf 8707809069770579001418) (lf 92919001325703)) (node (lf 11342749829) (lf 6863008534118911098904) (lf 11342749829) (lf 11342749829)) (node (lf 5436399685) (lf 1098955282677751820) (lf 5436399685) (lf 5436399685)) (node (lf 131956832239784) (lf 828737101985349640) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 44533509398541) (lf 3457393) (lf 44533509398541) (lf 44533509398541)) (node (lf 7315267627) (lf 1080956277062467624) (lf 7315267627) (lf 7315267627)) (node (lf 8781650092566125297806) (lf 1098968476817285156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248952529) (lf 8707664920497642422284) (lf 17248952529) (lf 17248952529))) (node (node (lf 3691175955) (lf 10940022812) (lf 3691175955) (lf 3691175955)) (node (lf 1515685) (lf 113262583201856) (lf 1515685) (lf 1515685)) (node (lf 16443482325) (lf 1062954527366152242) (lf 16443482325) (lf 16443482325)) (node (lf 2072701) (lf 945846087204601892) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3326229) (lf 945864778902454320) (lf 1597587)) (node (lf 221207) (lf 783705505100316688) (lf 221207) (lf 221207)) (node (lf 516151) (lf 936853734980976648) (lf 516151) (lf 516151)) (node (lf 942187) (lf 1099000918718709842) (lf 942187) (lf 942187))) (node (node (lf 9597722763) (lf 3293509) (lf 9597722763) (lf 9597722763)) (node (lf 127005875314855) (lf 113259898847256) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206509461643) (lf 1004410478975811604) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 9002893888271801679880) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674566190327676371080) (lf 3187075) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 96218744414351) (lf 7822239238048180518958) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027440272) (lf 105014769352746) (lf 14027440272) (lf 14027440272)) (node (lf 9224480056519836713138) (lf 8707809035685718540300) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759285257) (lf 837769597188259894) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407855638) (lf 16107044940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430036119) (lf 1062950674377728056) (lf 14430036119) (lf 14430036119)) (node (lf 17249050861) (lf 8117477209723059650596) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 1062970465587003440) (lf 13221568645)) (node (lf 1237135) (lf 927820693310636048) (lf 1237135) (lf 1237135)) (node (lf 1597507) (lf 1004384090159480844) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 9002641686692668473352) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 3490127) (lf 42333143965709) (lf 42333143965709)) (node (lf 26940786647049) (lf 100066027552796) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140421) (lf 1098983322371915796) (lf 51132727140421) (lf 51132727140421)) (node (lf 131957302051044) (lf 6567779557548658819084) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14161207443) (lf 89619861889040) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688721) (lf 131953073193006) (lf 62125695688721) (lf 62125695688721)) (node (lf 133605361361107) (lf 107764957872176) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147507) (lf 1098959680723877908) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416393353) (lf 13087801408) (lf 12416393353) (lf 12416393353)) (node (lf 66524816023607) (lf 131956025983066) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825607806998102042) (lf 1004423676336767044) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 909407) (lf 936839987327270950) (lf 909407) (lf 909407)))) (node (node (node (lf 13355786375) (lf 3408175) (lf 8117477227315245695044) (lf 13355786375)) (node (lf 10805780625) (lf 7084252369413516525592) (lf 10805780625) (lf 10805780625)) (node (lf 116561454579844) (lf 891789698409218060) (lf 116561454579844) (lf 116561454579844)) (node (lf 15369543845) (lf 8707601867903835865096) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301723147) (lf 3178845) (lf 5301723147) (lf 5301723147)) (node (lf 1400875) (lf 783718702192640040) (lf 1400875) (lf 1400875)) (node (lf 61028331806795) (lf 1004411579561197604) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911023) (lf 6789167508031340363788) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312403) (lf 13087408144) (lf 10537312403) (lf 10537312403)) (node (lf 11289920815357025861650) (lf 113261912113206) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 46734814781461) (lf 129749620613168) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615723) (lf 7231871364596804927524) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698111115) (lf 14362894422) (lf 14698111115) (lf 14698111115)) (node (lf 12953526441) (lf 115461539487826) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605909) (lf 1004423676470984774) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445859000902036996286) (lf 1098971775351783466) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1138821) (lf 3211529) (lf 990893079265738800) (lf 1138821)) (node (lf 10805813389) (lf 85771570872336) (lf 10805813389) (lf 10805813389)) (node (lf 16980123835) (lf 860285394489851912) (lf 16980123835) (lf 16980123835)) (node (lf 138553297895580) (lf 990906273606893648) (lf 138553297895580) (lf 138553297895580))) (node (node (lf 92919001391241) (lf 3350935) (lf 9003074068540780544074) (lf 92919001391241)) (node (lf 30239724216359) (lf 100065759117336) (lf 30239724216359) (lf 30239724216359)) (node (lf 180324605132808) (lf 860278798225293332) (lf 180324605132808) (lf 180324605132808)) (node (lf 1925227) (lf 936823494652854280) (lf 1925227) (lf 1925227))) (node (node (lf 82209907429028706310520840) (lf 3178869) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 3288637453) (lf 116559507521576) (lf 3288637453) (lf 3288637453)) (node (lf 5436465229) (lf 860285396503117862) (lf 5436465229) (lf 5436465229)) (node (lf 7852679251) (lf 7453367388276404027404) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282175639) (lf 837761900606865448) (lf 12282175639) (lf 12282175639)) (node (lf 16443187349) (lf 119859653066816) (lf 16443187349) (lf 16443187349)) (node (lf 16443416725) (lf 882806688410271800) (lf 16443416725) (lf 16443416725)) (node (lf 14020088513050675347548) (lf 8707664933691781955620) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1409359877) (lf 3490073) (lf 936859778536783920) (lf 1409359877)) (node (lf 778263) (lf 7084369458605781860368) (lf 778263) (lf 778263)) (node (lf 1564855) (lf 945830694914506760) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 1098999268176199772) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 3227975) (lf 11476787339) (lf 11476787339)) (node (lf 8486322024707362447522) (lf 10201530392) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053962173196812426) (lf 909832138022010900) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68726792478797) (lf 8117513223126915891208) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 936836693155217544) (lf 3416479) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1071961176664260774) (lf 102266258800686) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16107839632) (lf 828755796300333098) (lf 16107839632) (lf 16107839632)) (node (lf 13724936103172250681444) (lf 738671705970737172) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 84122774184073) (lf 13087719478) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669479) (lf 117661569302606) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430150809) (lf 891820484734795844) (lf 14430150809) (lf 14430150809)) (node (lf 16980549853) (lf 8707809048879858073636) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 9003001997752602951730) (lf 11074183301)) (node (lf 1826959) (lf 79172890886160) (lf 1826959) (lf 1826959)) (node (lf 680003) (lf 860278797688422412) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 666607514862911496) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321394720907) (lf 3195219) (lf 86321394720907) (lf 86321394720907)) (node (lf 10920724719606218145800) (lf 10469605404) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 51132727140365) (lf 860280998322323492) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 7453223273088327909388) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 119857706909763) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477585) (lf 7822257256844736544822) (lf 4362477585) (lf 4362477585)) (node (lf 120410953375891) (lf 122608834625584) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 9002893894868871446548) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 116561319460940) (lf 3959660571) (lf 3959660571)) (node (lf 35737953443865) (lf 138554572243056) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003542139083) (lf 1098986074036666436) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 1098969576328527910) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355901063) (lf 3162419) (lf 8117513256112264724548) (lf 13355901063)) (node (lf 1335331) (lf 6715371531134182948888) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1004413776973873164) (lf 1630279) (lf 1630279)) (node (lf 2023655) (lf 6789149491433807593480) (lf 2023655) (lf 2023655))) (node (node (lf 9731956871) (lf 3318163) (lf 9731956871) (lf 9731956871)) (node (lf 3959775243) (lf 100066832859176) (lf 3959775243) (lf 3959775243)) (node (lf 100949364644900102929465358) (lf 936838888822538276) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 8707628891700623392780) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117108525703317) (lf 819744752580083736) (lf 117108525703317) (lf 117108525703317)) (node (lf 16308986035) (lf 119858981978166) (lf 16308986035) (lf 16308986035)) (node (lf 64327672045589) (lf 860288695843356722) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255266875) (lf 765702099828031524) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129505521685) (lf 16107044899) (lf 51129505521685) (lf 51129505521685)) (node (lf 864792845495894168) (lf 860264503768612872) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 68725718605853) (lf 1098987168514957382) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 8707746001783609655338) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 1138823) (lf 3440913) (lf 909834881834975280) (lf 1138823)) (node (lf 121506572181645) (lf 6715371526736136437776) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581213) (lf 882810539452432392) (lf 1581213) (lf 1581213)) (node (lf 778319) (lf 990907379560972370) (lf 778319) (lf 778319))) (node (node (lf 756688309476966532) (lf 3473729) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 88858040197222780681601030) (lf 864774696439644184) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 50033081294923) (lf 105013292957716) (lf 50033081294923) (lf 50033081294923)) (node (lf 109412288176133265261412394) (lf 1098953083654111240) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 79724190736521) (lf 3252619) (lf 79724190736521) (lf 79724190736521)) (node (lf 1351139265060618252) (lf 119858042454056) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 62127843434513) (lf 909818390569893926) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846332147) (lf 9002893890470824935436) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 13087604776) (lf 12282159239) (lf 12282159239)) (node (lf 16443023509) (lf 1080969471739166784) (lf 16443023509) (lf 16443023509)) (node (lf 12617996332616565440534) (lf 909832140437930040) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980599029) (lf 7674728330355460833316) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 2483134469) (lf 3473693) (lf 1098989367538040880) (lf 2483134469)) (node (lf 1319063) (lf 819734305072136208) (lf 1319063) (lf 1319063)) (node (lf 11806208975238511067168) (lf 1004423672310235144) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1990887) (lf 5460866824533992112136) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3490121) (lf 13624500363) (lf 13624500363)) (node (lf 1384489) (lf 7084306414808068325404) (lf 1384489) (lf 1384489)) (node (lf 59928820162635) (lf 945860935041040404) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194637) (lf 9003001974662858768392) (lf 7584194637) (lf 7584194637))) (node (node (lf 3422740499) (lf 3539325) (lf 3422740499) (lf 3422740499)) (node (lf 3288719401) (lf 864786794020339758) (lf 3288719401) (lf 3288719401)) (node (lf 102158438020456222141603906) (lf 990896932791222314) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664576213) (lf 8707628896098669903892) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88520954912905) (lf 12483584058) (lf 88520954912905) (lf 88520954912905)) (node (lf 7010591510958326464662) (lf 138552290541646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14363033752) (lf 936856487451033668) (lf 14363033752) (lf 14363033752)) (node (lf 1056887) (lf 9003074047650059616292) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1105927) (lf 3309863) (lf 9002893914660080746552) (lf 1105927)) (node (lf 2214830097) (lf 116557896908816) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 76972189679628) (lf 1728707) (lf 1728707)) (node (lf 1941733) (lf 6125057697579801018376) (lf 1941733) (lf 1941733))) (node (node (lf 79174300680324) (lf 3342675) (lf 79174300680324) (lf 79174300680324)) (node (lf 101716168335497) (lf 119857237147676) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551661581) (lf 860285396368900132) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 8707601870102859120652) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182728842672787832836) (lf 756694357259911184) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 62126769446929) (lf 7822284278442500816950) (lf 62126769446929) (lf 62126769446929)) (node (lf 8929188018558074372242) (lf 122609505796144) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 8707773011286746021908) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107389979) (lf 131954482479180) (lf 6107389979) (lf 6107389979)) (node (lf 11511056563710617518104) (lf 105012756471820) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 138003407855771) (lf 909835982755938374) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 9003001991155533185062) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2751537159) (lf 3326259) (lf 9003074065242245660740) (lf 2751537159)) (node (lf 1351843) (lf 8855193843688383250456) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 945832893937762316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 8707610875103090622472) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706443) (lf 3309923) (lf 13892706443) (lf 13892706443)) (node (lf 129205167055019) (lf 8855274917277769089064) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912858300559) (lf 1004418176631062564) (lf 114912858300559) (lf 114912858300559)) (node (lf 111225898279995991998988336) (lf 882782497342357516) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14295474325) (lf 13087473688) (lf 14295474325) (lf 14295474325)) (node (lf 1515699) (lf 12482871354) (lf 1515699) (lf 1515699)) (node (lf 16443416787) (lf 891810589130145842) (lf 16443416787) (lf 16443416787)) (node (lf 16980599003) (lf 7674611236765148987428) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164982626875817996) (lf 1597560) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11585104751532957909018) (lf 666607518017028104) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718491165) (lf 945866985240674378) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050865) (lf 8707800044979138199594) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 936846584397054000) (lf 90117)) (node (lf 121506572230805) (lf 7084234350616960499728) (lf 121506572230805) (lf 121506572230805)) (node (lf 16845856939) (lf 860278797419986952) (lf 16845856939) (lf 16845856939)) (node (lf 121510733455517) (lf 1062960569982378058) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 79790579942186610048679940) (lf 3211577) (lf 9003002008747719229510) (lf 79790579942186610048679940)) (node (lf 2751766533) (lf 95667712540696) (lf 2751766533) (lf 2751766533)) (node (lf 1035941177349128326) (lf 1062926485121916940) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175112361) (lf 8707628889501600137224) (lf 16175112361) (lf 16175112361))) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (node (lf 8633913991695749628042) (lf 8855301938875533361192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717199) (lf 1062939679261450276) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248952557) (lf 990868890009862156) (lf 17248952557) (lf 17248952557))) (node (node (lf 1677910023) (lf 878304192388087836) (lf 1677910023) (lf 1677910023)) (node (lf 2007219) (lf 12885524544) (lf 2007219) (lf 2007219)) (node (lf 134704470319301) (lf 945860937054306354) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846250171) (lf 891802890870849572) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 3195157) (lf 1098986069003108400) (lf 1335435)) (node (lf 270359) (lf 8855193839290336739344) (lf 270359) (lf 270359)) (node (lf 1564735) (lf 1004411577682149384) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 1062972121699680338) (lf 942181) (lf 942181))) (node (node (lf 2885804043) (lf 3195205) (lf 2885804043) (lf 2885804043)) (node (lf 96218610196615) (lf 1080947480969445400) (lf 96218610196615) (lf 96218610196615)) (node (lf 99740291233317385788735498) (lf 1004403881905946644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 8707691939896383438856) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817677) (lf 3473785) (lf 114909770817677) (lf 114909770817677)) (node (lf 91277957943850287122169894) (lf 9298239969427482083368) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716465226540220432) (lf 1062940778773078054) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16846315731) (lf 8707773006888699510796) (lf 16846315731) (lf 16846315731))) (node (node (lf 13745439023113) (lf 11678277678) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772698647) (lf 1135023662652096588) (lf 31339772698647) (lf 31339772698647)) (node (lf 16577650899) (lf 990896933730746424) (lf 16577650899) (lf 16577650899)) (node (lf 141304224719069) (lf 7453376408669798318116) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 990907372917112880) (lf 9463472261)) (node (lf 1269903) (lf 105562780467216) (lf 1269903) (lf 1269903)) (node (lf 12953526433) (lf 1099000913752653832) (lf 12953526433) (lf 12953526433)) (node (lf 1925283) (lf 7748263089678137262088) (lf 1925283) (lf 1925283))) (node (node (lf 5167489035) (lf 3490125) (lf 5167489035) (lf 5167489035)) (node (lf 26940786663433) (lf 95667980976156) (lf 26940786663433) (lf 26940786663433)) (node (lf 59929625469003) (lf 1062954525352886292) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091621) (lf 6125057699778824273932) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (node (lf 26941189333009) (lf 8043744282121173909550) (lf 26941189333009) (lf 26941189333009)) (node (lf 120410953392339) (lf 1098971775352168490) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443547861) (lf 945837291111579668) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715631349897) (lf 12885426211) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515577) (lf 131955757547606) (lf 1515577) (lf 1515577)) (node (lf 67626206978131) (lf 1004418178778546244) (lf 67626206978131) (lf 67626206978131)) (node (lf 1007711) (lf 801731996492890150) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9597689991) (lf 3391789) (lf 7453376426261984362564) (lf 9597689991)) (node (lf 10805813401) (lf 138548129792016) (lf 10805813401) (lf 10805813401)) (node (lf 46734412128261) (lf 882782499154460684) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 7453223270889304653832) (lf 15906676933) (lf 15906676933))) (node (node (lf 3154255887) (lf 3473755) (lf 3154255887) (lf 3154255887)) (node (lf 11342749833) (lf 7822203205952626606120) (lf 11342749833) (lf 11342749833)) (node (lf 100344827939109294114897932) (lf 1004410480049553444) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943823) (lf 8707610877302113878028) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321931657363) (lf 963859940119330832) (lf 86321931657363) (lf 86321931657363)) (node (lf 11289668611578869858322) (lf 12214435894) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327672045651) (lf 120952655151152) (lf 64327672045651) (lf 64327672045651)) (node (lf 1693419988264583224) (lf 6272640672762163413028) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12550627475) (lf 14228676692) (lf 12550627475) (lf 12550627475)) (node (lf 106115288719529) (lf 105015306608690) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956382669815962) (lf 1004418178912763974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 936842186350526506) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 882806686598234160) (lf 155659)) (node (lf 88521223348365) (lf 684626316250775568) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 105012487651336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510666338460) (lf 945870283775557712) (lf 121510666338460) (lf 121510666338460))) (node (node (lf 84122371432581) (lf 3440955) (lf 9002956974950468698186) (lf 84122371432581)) (node (lf 15369314469) (lf 7084369463003828371480) (lf 15369314469) (lf 15369314469)) (node (lf 4765294601) (lf 860277698713649172) (lf 4765294601) (lf 4765294601)) (node (lf 15436906664) (lf 882780298319101960) (lf 15436906664) (lf 15436906664))) (node (node (lf 44533509398537) (lf 3482023) (lf 44533509398537) (lf 44533509398537)) (node (lf 2885984269) (lf 92367030419496) (lf 2885984269) (lf 2885984269)) (node (lf 8781650092566125265038) (lf 860280998456541222) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1153054011731837136) (lf 7231952416195958210572) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5838921751) (lf 13087506460) (lf 5838921751) (lf 5838921751)) (node (lf 1515669) (lf 8855365002464456196160) (lf 1515669) (lf 1515669)) (node (lf 14832803989) (lf 1098983324385181746) (lf 14832803989) (lf 14832803989)) (node (lf 68727329366109) (lf 990882084149395492) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 990900775847247920) (lf 7158066364012550996100)) (node (lf 221199) (lf 95667175669776) (lf 221199) (lf 221199)) (node (lf 516143) (lf 936823495659749384) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 1062970471157170268) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403029131) (lf 3342661) (lf 10403029131) (lf 10403029131)) (node (lf 100617059360903) (lf 117657945423896) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 891817739512496148) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 8707773004689676255240) (lf 15772246187) (lf 15772246187))) (node (node (lf 936828446616682632) (lf 3219847) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131403384971431) (lf 100067235512366) (lf 131403384971431) (lf 131403384971431)) (node (lf 131955422773392) (lf 860285396771553322) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007157) (lf 8707854071681992327180) (lf 2007157) (lf 2007157))) (node (node (lf 84626873552489231146975240) (lf 864791194952532022) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 93696104730989123407757334) (lf 983116) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577650839) (lf 1098983324787834936) (lf 16577650839) (lf 16577650839)) (node (lf 17249050845) (lf 8707773020082839044132) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 10000375941) (lf 3195173) (lf 1098999263142838320) (lf 10000375941)) (node (lf 1564823) (lf 981863889644388368) (lf 1564823) (lf 1564823)) (node (lf 565315) (lf 860277698176778252) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 6051198663690790535176) (lf 1876069) (lf 1876069))) (node (node (lf 5167521805) (lf 3211601) (lf 5167521805) (lf 5167521805)) (node (lf 31338833158153) (lf 819740902141902876) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 1098959680724262932) (lf 59928820162629) (lf 59928820162629)) (node (lf 138554573168874) (lf 6789140486433576091660) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 12013756563) (lf 89620667195420) (lf 12013756563) (lf 12013756563)) (node (lf 4362477609) (lf 11677925422) (lf 4362477609) (lf 4362477609)) (node (lf 120410819158163) (lf 107758515421232) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147495) (lf 7453367392674450538516) (lf 8121147495) (lf 8121147495))) (node (node (lf 6789122479188201341064) (lf 1080969474624847936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339772715033) (lf 14630715482) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733439179) (lf 1062957277017636932) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 945847186716229670) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 11208351879) (lf 3440943) (lf 8707773037675025088580) (lf 11208351879)) (node (lf 12953329817) (lf 85772107743256) (lf 12953329817) (lf 12953329817)) (node (lf 125357547602052) (lf 1004411577950584844) (lf 125357547602052) (lf 125357547602052)) (node (lf 1892455) (lf 9002749773083725561864) (lf 1892455) (lf 1892455))) (node (node (lf 3154239495) (lf 3244381) (lf 3154239495) (lf 3154239495)) (node (lf 3959808043) (lf 7084369471799921393704) (lf 3959808043) (lf 3959808043)) (node (lf 61028197556295) (lf 909832139095752740) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 7231889365801174908940) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295408787) (lf 89619862323216) (lf 14295408787) (lf 14295408787)) (node (lf 12550856883) (lf 927841586850152502) (lf 12550856883) (lf 12550856883)) (node (lf 64327135158293) (lf 129757338239024) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 7674593222366639472676) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 14631067738) (lf 14698373275) (lf 14698373275)) (node (lf 12953526425) (lf 120959097626716) (lf 12953526425) (lf 12953526425)) (node (lf 51133398294557) (lf 1062958376529264710) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105473) (lf 6789203553321033809962) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 1062950674377408560) (lf 1204357)) (node (lf 121506840682637) (lf 8855139796094808195088) (lf 121506840682637) (lf 121506840682637)) (node (lf 1532061) (lf 801715506838388744) (lf 1532061) (lf 1532061)) (node (lf 1826911) (lf 1062963868517261392) (lf 1826911) (lf 1826911))) (node (node (lf 6198790635083801870468) (lf 3375425) (lf 8707854110164899299410) (lf 6198790635083801870468)) (node (lf 56628003282983) (lf 819738703118647320) (lf 56628003282983) (lf 56628003282983)) (node (lf 180325276237832) (lf 747678908379611156) (lf 180325276237832) (lf 180325276237832)) (node (lf 7315742795) (lf 945830694041813000) (lf 7315742795) (lf 7315742795))) (node (node (lf 82209907429036952849072140) (lf 3277173) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7315267621) (lf 8855392010868080934952) (lf 7315267621) (lf 7315267621)) (node (lf 44535523155985) (lf 860288695038050342) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 7674728317161321299980) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429659287) (lf 864783498371137576) (lf 14429659287) (lf 14429659287)) (node (lf 1351829) (lf 131954281152576) (lf 1351829) (lf 1351829)) (node (lf 134705007206597) (lf 1004410481391730744) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020102025498824900700) (lf 7674674287159932289060) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 2483101701) (lf 3375389) (lf 945866977925742640) (lf 2483101701)) (node (lf 778255) (lf 7822239221555506102288) (lf 778255) (lf 778255)) (node (lf 1564847) (lf 1004418174752014344) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 1098999263142862940) (lf 1876163) (lf 1876163))) (node (node (lf 13624270987) (lf 3260743) (lf 13624270987) (lf 13624270987)) (node (lf 8486285992611741450374) (lf 138548666662936) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 909808494965243924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389501035) (lf 8707809033486695284744) (lf 8389501035) (lf 8389501035))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 1071961176664260750) (lf 864786791067549742) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 882810541734133802) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316500) (lf 8707601874500905631764) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268893333) (lf 100066497855542) (lf 10268893333) (lf 10268893333)) (node (lf 100617327796375) (lf 119860592590926) (lf 100617327796375) (lf 100617327796375)) (node (lf 1753300) (lf 1004411581708681284) (lf 1753300) (lf 1753300)) (node (lf 16980484317) (lf 9002956954059747770404) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 7748515317645549535288) (lf 13221666949)) (node (lf 8191210140627507527822) (lf 1134986279256686608) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1614019) (lf 747674510333100044) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 6567707497755597504520) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321394720901) (lf 3227987) (lf 86321394720901) (lf 86321394720901)) (node (lf 10920724719606218129416) (lf 113260167282716) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 59928820162573) (lf 105014366699556) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211023) (lf 7674584201973245181964) (lf 7584211023) (lf 7584211023))) (node (node (lf 1220629) (lf 138549404860483) (lf 1220629) (lf 1220629)) (node (lf 7583834161) (lf 102266795671606) (lf 7583834161) (lf 7583834161)) (node (lf 133605092909203) (lf 111063492804656) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880279) (lf 7453376399873705295892) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 1335372) (lf 6107144219) (lf 6107144219)) (node (lf 66524816023593) (lf 16912449656) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733373595) (lf 1098986069003329604) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 7674674288259443916838) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13356032135) (lf 3195187) (lf 9002956971651933814852) (lf 13356032135)) (node (lf 303139) (lf 7084306412609045069848) (lf 303139) (lf 303139)) (node (lf 5839118407) (lf 936825694683004940) (lf 5839118407) (lf 5839118407)) (node (lf 1892551) (lf 7231871349203642138632) (lf 1892551) (lf 1892551))) (node (node (lf 11745239183) (lf 3514795) (lf 11745239183) (lf 11745239183)) (node (lf 7181131819) (lf 8855256902879259574312) (lf 7181131819) (lf 7181131819)) (node (lf 100949364644900102929432590) (lf 1004417077119418404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242064) (lf 9002776796880513089548) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10268876933) (lf 837759151089598488) (lf 10268876933) (lf 10268876933)) (node (lf 16308920467) (lf 131953610063926) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 882810542271004722) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 6789167521225479897124) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 16107462768) (lf 51129237020685) (lf 51129237020685)) (node (lf 1531963) (lf 630578720997998600) (lf 1531963) (lf 1531963)) (node (lf 68725718556749) (lf 1099000917913403462) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658034801) (lf 7674737340853250474026) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 936856480001851440) (lf 1204359)) (node (lf 14832345237) (lf 7084306408210998558736) (lf 14832345237) (lf 14832345237)) (node (lf 2072769) (lf 882780300131205128) (lf 2072769) (lf 2072769)) (node (lf 1827035) (lf 990907373118521426) (lf 1827035) (lf 1827035))) (node (node (lf 756688309946753158) (lf 3506497) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 88859811120685952419553314) (lf 105563317338136) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99740291233317385855918146) (lf 81370236190740) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040960235) (lf 8117369107938839773192) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059469) (lf 3375481) (lf 114908697059469) (lf 114908697059469)) (node (lf 1351139265060569100) (lf 131952670539816) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 7583965261) (lf 936839988334166054) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 8707754992490189996044) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642887) (lf 1134999476013858856) (lf 14429642887) (lf 14429642887)) (node (lf 1098979476094877844) (lf 13825065036) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 12618104422856248672278) (lf 1004413779926663224) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067180253) (lf 7748515306650433257508) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630618117) (lf 3490077) (lf 945870276460675120) (lf 4630618117)) (node (lf 1319055) (lf 102264245534736) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705568816) (lf 1062954524547579912) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1892547) (lf 6051162634893771505672) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26940786663461) (lf 756690504405811228) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 945837291984273428) (lf 44535388921869) (lf 44535388921869)) (node (lf 68726792429645) (lf 9003074032256896827400) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3422773267) (lf 3359103) (lf 3422773267) (lf 3422773267)) (node (lf 4362477615) (lf 11677564974) (lf 4362477615) (lf 4362477615)) (node (lf 102157552558725185994768402) (lf 1004423674591936554) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662549) (lf 828743699055116308) (lf 16443662549) (lf 16443662549))) (node (node (lf 10805780629) (lf 13087752250) (lf 10805780629) (lf 10805780629)) (node (lf 9076653869361651925158) (lf 117661971955796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1753240) (lf 936856481008582724) (lf 1753240) (lf 1753240)) (node (lf 1056879) (lf 765703199339659302) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2617319431) (lf 3424553) (lf 8707755016679445807160) (lf 2617319431)) (node (lf 4362346525) (lf 117657408552976) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 122604942131212) (lf 1613893) (lf 1613893)) (node (lf 2007269) (lf 6272631650169745866760) (lf 2007269) (lf 2007269))) (node (node (lf 85771571798154) (lf 3359063) (lf 85771571798154) (lf 85771571798154)) (node (lf 12416524455) (lf 131951865233436) (lf 12416524455) (lf 12416524455)) (node (lf 59929625468941) (lf 801730900001177636) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 9002749775282748817420) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981046451145187346) (lf 819744752043212816) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 91882494649641645491159056) (lf 105565330604086) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8929206032956583854226) (lf 115461539381296) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577650871) (lf 9002920916466635718676) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361555) (lf 138551552344140) (lf 10537361555) (lf 10537361555)) (node (lf 11511308765289750265880) (lf 105013293342740) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956933029675210) (lf 1004413780866187334) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 801734195516145706) (lf 2056415) (lf 2056415)))) (node (node (node (lf 22541666230281) (lf 3359031) (lf 7674755370644922777670) (lf 22541666230281)) (node (lf 1368227) (lf 756688308335345688) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 1004418175020449804) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 9002758780282980319240) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222791) (lf 3342691) (lf 11745222791) (lf 11745222791)) (node (lf 837765199679471754) (lf 837761897721184296) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405666967751) (lf 990896932388569124) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577380161132323012656) (lf 891789696731316236) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14295408773) (lf 89620399194136) (lf 14295408773) (lf 14295408773)) (node (lf 12416606357) (lf 119859250413626) (lf 12416606357) (lf 12416606357)) (node (lf 14295916693) (lf 1004411580500721714) (lf 14295916693) (lf 14295916693)) (node (lf 16980598971) (lf 8707628904894762926116) (lf 16980598971) (lf 16980598971))) (node (node (lf 10478164980977407000588) (lf 16912769148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104751532957843482) (lf 1004384089891045384) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12839492372788973043788) (lf 945866978798223434) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 17248952513) (lf 9003001993354556440618) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 945853783786012720) (lf 155653)) (node (lf 10537361549) (lf 684626313297985552) (lf 10537361549) (lf 10537361549)) (node (lf 16845856923) (lf 747672311309844488) (lf 16845856923) (lf 16845856923)) (node (lf 139103053766813) (lf 1062972121162809418) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 84122371432583) (lf 3326265) (lf 8707800062571324244042) (lf 84122371432583)) (node (lf 6778331173) (lf 8855220865286147522584) (lf 6778331173) (lf 6778331173)) (node (lf 1035945575395639430) (lf 1062972117002059788) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16108011748) (lf 9002776794681489833992) (lf 16108011748) (lf 16108011748))) (node (node (lf 26939175837705) (lf 3408241) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288686629) (lf 864783495485456424) (lf 3288686629) (lf 3288686629)) (node (lf 8781650092566125297862) (lf 1062972118612672548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177937) (lf 1062926485121531916) (lf 16175177937) (lf 16175177937))) (node (node (lf 3691192343) (lf 864780749122306076) (lf 3691192343) (lf 3691192343)) (node (lf 12013838485) (lf 1080969471202000960) (lf 12013838485) (lf 12013838485)) (node (lf 117112149942421) (lf 990896933328093234) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846119099) (lf 909817289648767012) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597579) (lf 3277077) (lf 909835981346619440) (lf 1597579)) (node (lf 270351) (lf 756683910288834576) (lf 270351) (lf 270351)) (node (lf 532543) (lf 909832137216704520) (lf 532543) (lf 532543)) (node (lf 876647) (lf 1098993770618060882) (lf 876647) (lf 876647))) (node (node (lf 5033287691) (lf 3227973) (lf 5033287691) (lf 5033287691)) (node (lf 127005338443943) (lf 83570937397272) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314800843) (lf 882810540257738772) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 7748515291257270468616) (lf 16040943787) (lf 16040943787))) (node (node (lf 114909770817673) (lf 3506553) (lf 114909770817673) (lf 114909770817673)) (node (lf 91277957943850287122169870) (lf 1134999473396580392) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178595473) (lf 1098983323579875366) (lf 132505178595473) (lf 132505178595473)) (node (lf 16846315699) (lf 9002920912068589207564) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143619751945) (lf 11677491246) (lf 18143619751945) (lf 18143619751945)) (node (lf 30239992635415) (lf 14362001484) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134423) (lf 990893079467360312) (lf 14430134423) (lf 14430134423)) (node (lf 17249050869) (lf 7674737337554715590692) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 1062964968028782640) (lf 10000343173)) (node (lf 1564827) (lf 8855301925681393827856) (lf 1564827) (lf 1564827)) (node (lf 17248559289) (lf 860268902083624972) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 8117197971152999383048) (lf 1990851) (lf 1990851))) (node (node (lf 1140957189) (lf 3408207) (lf 1140957189) (lf 1140957189)) (node (lf 31338833174537) (lf 8855220867485170778140) (lf 31338833174537) (lf 31338833174537)) (node (lf 51132458688525) (lf 1062930883168428052) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399416036) (lf 6272631652368769122316) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622097) (lf 117659421818926) (lf 35737416622097) (lf 35737416622097)) (node (lf 133605092925651) (lf 105015306240048) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135041812513980628) (lf 990873288056373268) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10805780617) (lf 12886237248) (lf 10805780617) (lf 10805780617)) (node (lf 35737953558569) (lf 14362280022) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608357357961242) (lf 990899682979577924) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 828753594659766310) (lf 974959) (lf 974959)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 7674755369545411149892) (lf 10134560903)) (node (lf 10805813393) (lf 1080943083460100112) (lf 10805813393) (lf 10805813393)) (node (lf 97926681115943859833552900) (lf 1004410478438940684) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 7674584199774221926408) (lf 15906676901) (lf 15906676901))) (node (node (lf 5301739535) (lf 3490139) (lf 5301739535) (lf 5301739535)) (node (lf 12416524425) (lf 95668786282536) (lf 12416524425) (lf 12416524425)) (node (lf 1695823) (lf 891817740586237988) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 765688905688498188) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268876947) (lf 981874338628845584) (lf 10268876947) (lf 10268876947)) (node (lf 11289920815357227327522) (lf 1080963973643862070) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51132995624981) (lf 122610311200816) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693423836756623416) (lf 747687701318516772) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14698111123) (lf 1135023667417153620) (lf 14698111123) (lf 14698111123)) (node (lf 106115288719513) (lf 105015709261880) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810525) (lf 990900782491205702) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 990885382684278826) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 891813885987192880) (lf 77978150488493595035746308)) (node (lf 10805813397) (lf 6198808649475800924176) (lf 10805813397) (lf 10805813397)) (node (lf 1581243) (lf 74773166424072) (lf 1581243) (lf 1581243)) (node (lf 138553297944732) (lf 945870277333106768) (lf 138553297944732) (lf 138553297944732))) (node (node (lf 92918464454789) (lf 3506491) (lf 8707854105766852788298) (lf 92918464454789)) (node (lf 1026913085091496068) (lf 819738700165857304) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436399625) (lf 738671709124853780) (lf 5436399625) (lf 5436399625)) (node (lf 16108011688) (lf 891787497708060680) (lf 16108011688) (lf 16108011688))) (node (node (lf 82208726765350394861289480) (lf 3506545) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7315218469) (lf 113260972589096) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092016033906830) (lf 765703202493775910) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 7305739392490930634764) (lf 1990771) (lf 1990771))) (node (node (lf 10268893331) (lf 1135014318951071772) (lf 10268893331) (lf 10268893331)) (node (lf 2007225) (lf 927847084408291392) (lf 2007225) (lf 2007225)) (node (lf 16443416773) (lf 1098976173398679602) (lf 16443416773) (lf 16443416773)) (node (lf 14020102025499227619420) (lf 1062939679261065252) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1089541) (lf 3408153) (lf 1062958370958917680) (lf 1089541)) (node (lf 778267) (lf 8855220860888101011472) (lf 778267) (lf 778267)) (node (lf 1581247) (lf 1004417075240370184) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 1062970465587028060) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3162439) (lf 11476770955) (lf 11476770955)) (node (lf 127005875364007) (lf 119856968712216) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 891794096455729172) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023324234301610) (lf 9002920909869565952008) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936836693155233932) (lf 3375485) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 131403384971407) (lf 819750797746552878) (lf 131403384971407) (lf 131403384971407)) (node (lf 131955422773392) (lf 801734198536060970) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727597867123) (lf 9003074034455920082956) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10330428900450345598996) (lf 981884785264377910) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 101717107957927) (lf 16912449612) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164807) (lf 1098979471933562936) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664527069) (lf 8707800041680603316260) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11074117765) (lf 3227941) (lf 1099008059235991600) (lf 11074117765)) (node (lf 1826967) (lf 9664299024) (lf 1826967) (lf 1826967)) (node (lf 581699) (lf 738667311078342668) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 6124985639985762959368) (lf 7852630117) (lf 7852630117))) (node (node (lf 1946263557) (lf 3244369) (lf 1946263557) (lf 1946263557)) (node (lf 31339370061833) (lf 102265050841116) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388872717) (lf 860278799299035172) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554371817700) (lf 7231862344203410636812) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 14161240211) (lf 102265520676922) (lf 14161240211) (lf 14161240211)) (node (lf 3288670225) (lf 138550143057966) (lf 3288670225) (lf 3288670225)) (node (lf 133604958691475) (lf 122608700391472) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121147479) (lf 7748515297854340235284) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 105564055994432) (lf 1269787) (lf 1269787)) (node (lf 66524279136297) (lf 138553095848026) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 1062957271447494724) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 990883183661023270) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 9002920942854914785348) (lf 13355835527)) (node (lf 12953329809) (lf 702645112806801432) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276495052932) (lf 909832137485139980) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 747672308155727880) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301985295) (lf 3277149) (lf 5301985295) (lf 5301985295)) (node (lf 3154468875) (lf 819747496258879528) (lf 3154468875) (lf 3154468875)) (node (lf 43435743043599) (lf 909817291058266148) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 7305676342096147333132) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321931657349) (lf 1134996725959720976) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388627) (lf 116560447045686) (lf 12282388627) (lf 12282388627)) (node (lf 64327672045637) (lf 134153237332016) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 8117315080136474017828) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 14631329882) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416524441) (lf 129755190755423) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605901) (lf 1062958370959122502) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067577) (lf 8707691958588081111082) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 1098979471933243440) (lf 1335429)) (node (lf 14832378013) (lf 702640714760290320) (lf 14832378013) (lf 14832378013)) (node (lf 2072763) (lf 860288693024784392) (lf 2072763) (lf 2072763)) (node (lf 778331) (lf 1062972121565462608) (lf 778331) (lf 778331))) (node (node (lf 684626317392527492) (lf 3408193) (lf 9003002015344788996178) (lf 684626317392527492)) (node (lf 30239321546759) (lf 7084387477402337886232) (lf 30239321546759) (lf 30239321546759)) (node (lf 180325276221448) (lf 860280997248581652) (lf 180325276221448) (lf 180325276221448)) (node (lf 7315742763) (lf 990866690986606600) (lf 7315742763) (lf 7315742763))) (node (node (lf 82209907429036952849072136) (lf 3309941) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7315267597) (lf 954855488033030184) (lf 7315267597) (lf 7315267597)) (node (lf 7583965263) (lf 882810541465698342) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 8117450174931155845132) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159251) (lf 981877088682983464) (lf 12282159251) (lf 12282159251)) (node (lf 2007205) (lf 12885884992) (lf 2007205) (lf 2007205)) (node (lf 9003002017000365523092) (lf 891817741928415288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067245805) (lf 8707691955289546227748) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 990902974870536240) (lf 4630585349)) (node (lf 86441664369572614215221262) (lf 100065222246416) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 990896930509520904) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1099000919389798492) (lf 1876131) (lf 1876131))) (node (node (lf 11476885643) (lf 3342663) (lf 11476885643) (lf 11476885643)) (node (lf 8486322021408760414342) (lf 9298239960631389061144) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388921925) (lf 936830092729516052) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930637) (lf 9002956938666584981512) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3422724115) (lf 3473789) (lf 3422724115) (lf 3422724115)) (node (lf 1071961176664227982) (lf 105564793733166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 63228026216531) (lf 936842187357421610) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781798484) (lf 747678905225494548) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10268893321) (lf 1135007172595253302) (lf 10268893321) (lf 10268893321)) (node (lf 135801968418983) (lf 131955220676686) (lf 135801968418983) (lf 135801968418983)) (node (lf 14363033752) (lf 909834883244310596) (lf 14363033752) (lf 14363033752)) (node (lf 9445872513900345131228) (lf 8707854084876131860516) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 8117450199120411656248) (lf 13221798021)) (node (lf 1318945) (lf 113259361976336) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 860280996711710732) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 8707529810309797806088) (lf 7852564517) (lf 7852564517))) (node (node (lf 702640716170477700) (lf 3277139) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92919941079177) (lf 116558702215196) (lf 92919941079177) (lf 92919941079177)) (node (lf 59929625468997) (lf 90166329212964) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584210991) (lf 7748371178268217606156) (lf 7584210991) (lf 7584210991))) (node (node (lf 15944596496389) (lf 734170311808974864) (lf 15944596496389) (lf 15944596496389)) (node (lf 7583703057) (lf 864791189114060854) (lf 7583703057) (lf 7583703057)) (node (lf 8929206034056162730178) (lf 114362027737136) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880247) (lf 7748542319452104507412) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959644171) (lf 622659) (lf 3959644171) (lf 3959644171)) (node (lf 66524816023577) (lf 105012488036360) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 1099000917779185732) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 8117459196424061763622) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7305658333200028598407) (lf 3277107) (lf 8707854102468317904964) (lf 7305658333200028598407)) (node (lf 319523) (lf 756688305382555672) (lf 319523) (lf 319523)) (node (lf 6912860231) (lf 1004417075508805644) (lf 6912860231) (lf 6912860231)) (node (lf 1892519) (lf 7674593206973476683784) (lf 1892519) (lf 1892519))) (node (node (lf 13892722831) (lf 3162467) (lf 13892722831) (lf 13892722831)) (node (lf 32438747488267) (lf 819747499211669544) (lf 32438747488267) (lf 32438747488267)) (node (lf 114912858300615) (lf 945860936114782244) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323242032) (lf 801717702841729036) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 117108257235077) (lf 864780748853870616) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816619585683) (lf 12214796342) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832804051) (lf 882803389875388466) (lf 14832804051) (lf 14832804051)) (node (lf 16980599027) (lf 7231889378995314442276) (lf 16980599027) (lf 16980599027))) (node (node (lf 10477894764999764770828) (lf 16107724912) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 32439015923739) (lf 1004379691844468744) (lf 32439015923739) (lf 32439015923739)) (node (lf 51132995575837) (lf 936859779543466058) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034753) (lf 8707755008982864412714) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 1335431) (lf 3490065) (lf 945863679390810160) (lf 1335431)) (node (lf 14832345229) (lf 756683907336044560) (lf 14832345229) (lf 14832345229)) (node (lf 16980123805) (lf 1004410478170505224) (lf 16980123805) (lf 16980123805)) (node (lf 1827031) (lf 1004423677276291154) (lf 1827031) (lf 1827031))) (node (node (lf 756688309946753156) (lf 3522881) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 88859811084653856798556166) (lf 8855301930079440338968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 122605479002132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846266603) (lf 8707664918298619166728) (lf 16846266603) (lf 16846266603))) (node (node (lf 114908697059465) (lf 3408249) (lf 114908697059465) (lf 114908697059465)) (node (lf 1433647) (lf 11275272232) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 945847187588923430) (lf 5436448785) (lf 5436448785)) (node (lf 16443662515) (lf 7674755338759085572108) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429905047) (lf 819750800632234030) (lf 14429905047) (lf 14429905047)) (node (lf 1499191) (lf 1080977167783411788) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248573974) (lf 1004417078461595704) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599021) (lf 8117450188125295378468) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 2483200005) (lf 3522845) (lf 990906273405468720) (lf 2483200005)) (node (lf 1564833) (lf 864770298393133072) (lf 1564833) (lf 1564833)) (node (lf 11806492703664705568800) (lf 1062924286098661384) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892515) (lf 6272523563778688778248) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3244363) (lf 1155085) (lf 1155085)) (node (lf 31338833174565) (lf 92369446043676) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688581) (lf 990896931314827284) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501005) (lf 6051198665889813790732) (lf 8389501005) (lf 8389501005))) (node (node (lf 5570453523) (lf 3383707) (lf 5570453523) (lf 5570453523)) (node (lf 3288719377) (lf 1080959575597350958) (lf 3288719377) (lf 3288719377)) (node (lf 102158438002440724053245970) (lf 1062954526829281322) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461525) (lf 882786895388868628) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715094446217) (lf 1135014320964337722) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925142) (lf 119860995244116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1736856) (lf 1004417079266902084) (lf 1736856) (lf 1736856)) (node (lf 1056863) (lf 6567806593440074252326) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 8117513249515194957880) (lf 4764803079)) (node (lf 2214797329) (lf 119856431841296) (lf 2214797329) (lf 2214797329)) (node (lf 5704884293) (lf 860285394758287372) (lf 5704884293) (lf 5704884293)) (node (lf 1876165) (lf 738665108900970504) (lf 1876165) (lf 1876165))) (node (node (lf 85771370446980) (lf 3424599) (lf 85771370446980) (lf 85771370446980)) (node (lf 11342766217) (lf 10469965852) (lf 11342766217) (lf 11342766217)) (node (lf 100344237589254090412032012) (lf 860288694903832612) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194343) (lf 6272640659568023879692) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182981044251920580612) (lf 837759150552727568) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466419) (lf 8855301946572114755638) (lf 1466419) (lf 1466419)) (node (lf 8929206034056095482002) (lf 115455096930352) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1112522164304265398) (lf 8117513229723985657876) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10537361547) (lf 13825761358) (lf 10537361547) (lf 10537361547)) (node (lf 12953526455) (lf 105014367084580) (lf 12953526455) (lf 12953526455)) (node (lf 8191345281055680184474) (lf 936857586962661446) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 828755793683021866) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1677860873) (lf 3408183) (lf 7748542346939895201862) (lf 1677860873)) (node (lf 1400995) (lf 6715398552731947221016) (lf 1400995) (lf 1400995)) (node (lf 118211393151111) (lf 990896930777956364) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 765686706665242632) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706439) (lf 3441003) (lf 13892706439) (lf 13892706439)) (node (lf 1053944579064422562) (lf 864783492532666408) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912858267791) (lf 990882084351082532) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132188794928) (lf 909804095509233676) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7822122132367603810436) (lf 756694358065217564) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16443187379) (lf 131953878499386) (lf 16443187379) (lf 16443187379)) (node (lf 121510330785989) (lf 909832140035276850) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315739) (lf 801730896981262372) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478164982626875768844) (lf 16913031292) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12550824107) (lf 860277697908342792) (lf 12550824107) (lf 12550824107)) (node (lf 12839352759550854397980) (lf 1004418179181199434) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 141304157569216) (lf 828760191729549360) (lf 141304157569216) (lf 141304157569216)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 990889780730806320) (lf 286725)) (node (lf 121506572230797) (lf 83572547584016) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001260109995) (lf 860280996443275272) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053717661) (lf 1098989372571549770) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 92918464454791) (lf 3359035) (lf 8117513259410799607882) (lf 92918464454791)) (node (lf 10773348921001831055364) (lf 783709906099617816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466157489704943750) (lf 1098983321835044876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131956832239784) (lf 801715503818473480) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 44531361882121) (lf 3441009) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288686605) (lf 11274911784) (lf 3288686605) (lf 3288686605)) (node (lf 8191291231262545068174) (lf 1098983323445657636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347153) (lf 1098955282677366796) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5838675991) (lf 107212853313564) (lf 5838675991) (lf 5838675991)) (node (lf 16443138197) (lf 105561169952832) (lf 16443138197) (lf 16443138197)) (node (lf 14832804037) (lf 1004423675128807474) (lf 14832804037) (lf 14832804037)) (node (lf 9298289549712696230074) (lf 936838887815643172) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1335443) (lf 3293461) (lf 936857579513495600) (lf 1335443)) (node (lf 778273) (lf 7084333429808762830864) (lf 778273) (lf 778273)) (node (lf 516155) (lf 909801897895477256) (lf 516155) (lf 516155)) (node (lf 942183) (lf 1098993765584724050) (lf 942183) (lf 942183))) (node (node (lf 5033517067) (lf 3260741) (lf 5033517067) (lf 5033517067)) (node (lf 100616656707719) (lf 1134990677303197720) (lf 100616656707719) (lf 100616656707719)) (node (lf 120410416439435) (lf 882786897200971796) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 8117450172732132589576) (lf 16846250187) (lf 16846250187))) (node (node (lf 720655664502898824) (lf 3539321) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 91277957943850287122137102) (lf 7084369475098456277038) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16107839694) (lf 1098969576328912934) (lf 16107839694) (lf 16107839694)) (node (lf 16309182643) (lf 8707800028486463782924) (lf 16309182643) (lf 16309182643))) (node (node (lf 31338296188949) (lf 13087653934) (lf 31338296188949) (lf 31338296188949)) (node (lf 65424633258023) (lf 14630469708) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577650887) (lf 1062954527768805432) (lf 16577650887) (lf 16577650887)) (node (lf 141304224653533) (lf 8707755005684329529380) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 1098993765584617520) (lf 11074084997)) (node (lf 1826971) (lf 864770301345923088) (lf 1826971) (lf 1826971)) (node (lf 1153027620231119008) (lf 666609717040283660) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990819) (lf 8707493781512778776584) (lf 1990819) (lf 1990819))) (node (node (lf 1946296333) (lf 3440975) (lf 1946296333) (lf 1946296333)) (node (lf 31339370061861) (lf 7084369465202851627036) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928551710733) (lf 1062972117538930708) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399416036) (lf 738667307924226060) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446959) (lf 119858445107246) (lf 62126769446959) (lf 62126769446959)) (node (lf 118211795902611) (lf 105015708942384) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 1062930883168043028) (lf 2023543) (lf 2023543))) (node (node (lf 12416458905) (lf 12885450816) (lf 12416458905) (lf 12416458905)) (node (lf 35737953558553) (lf 138552827412566) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 990899676537126980) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 882796790993518630) (lf 974943) (lf 974943)))) (node (node (node (lf 11208302727) (lf 3359023) (lf 7748542345840383574084) (lf 11208302727)) (node (lf 12953329821) (lf 6715317487938654404632) (lf 12953329821) (lf 12953329821)) (node (lf 125358554259650) (lf 891817738975625228) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443547845) (lf 8117306057544056471560) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154239499) (lf 3539291) (lf 3154239499) (lf 3154239499)) (node (lf 828755251310133384) (lf 8855220874082240544808) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523139655) (lf 891802892548751396) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 6567806579146423091212) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108257235091) (lf 10939924496) (lf 117108257235091) (lf 117108257235091)) (node (lf 11289920813158002606098) (lf 100063611813942) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327135158341) (lf 129755190755376) (lf 64327135158341) (lf 64327135158341)) (node (lf 1693423836756607032) (lf 6789149506826970382372) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 12550627467) (lf 14362632278) (lf 12550627467) (lf 12550627467)) (node (lf 101717107875993) (lf 107764958093380) (lf 101717107875993) (lf 101717107875993)) (node (lf 51133398294605) (lf 990900776048754758) (lf 51133398294605) (lf 51133398294605)) (node (lf 1958079) (lf 1062942977795948586) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1106053) (lf 3178761) (lf 936849882931986480) (lf 1106053)) (node (lf 121506840682645) (lf 7084252365015470014480) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953542813) (lf 122604673695752) (lf 12953542813) (lf 12953542813)) (node (lf 1135028616763703452) (lf 1004418179583852624) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 92919001325701) (lf 3522875) (lf 9003002010946742485066) (lf 92919001325701)) (node (lf 1368103) (lf 7822239225953552613400) (lf 1368103) (lf 1368103)) (node (lf 5436383241) (lf 1004392886789505044) (lf 5436383241) (lf 5436383241)) (node (lf 16107995304) (lf 909801896485978120) (lf 16107995304) (lf 16107995304))) (node (node (lf 82209907356971112272592904) (lf 3539313) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 7315218445) (lf 927833890268758056) (lf 7315218445) (lf 7315218445)) (node (lf 1712209) (lf 105014500917286) (lf 1712209) (lf 1712209)) (node (lf 8255348851) (lf 8707691942095406694412) (lf 8255348851) (lf 8255348851))) (node (node (lf 10268893319) (lf 819747502097350696) (lf 10268893319) (lf 10268893319)) (node (lf 12416491669) (lf 117660629778496) (lf 12416491669) (lf 12416491669)) (node (lf 14295802005) (lf 882810542673657912) (lf 14295802005) (lf 14295802005)) (node (lf 14020102025499227553884) (lf 1098968476816900132) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 872488965) (lf 3424537) (lf 1098987168514752560) (lf 872488965)) (node (lf 188431) (lf 783705508053106704) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 945860934235734024) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 1062972122370768988) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 3211591) (lf 13624254603) (lf 13624254603)) (node (lf 6715398561535624495238) (lf 131951596797976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053955576127045770) (lf 1004411578487455764) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 8707800026287440527368) (lf 1941613) (lf 1941613))) (node (node (lf 936836693155233928) (lf 3391869) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 855780147877691534) (lf 7822257252446690033710) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131955422773392) (lf 860288695306485802) (lf 131955422773392) (lf 131955422773392)) (node (lf 68727597867093) (lf 6272631656766815633428) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330428900450345598984) (lf 12215148598) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 101717107859607) (lf 116562057658446) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 891820491177246788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549869) (lf 8117513238520078680100) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 7748515314347014651954) (lf 13221601413)) (node (lf 1564815) (lf 1080943082922934288) (lf 1564815) (lf 1564815)) (node (lf 614467) (lf 1004392886252634124) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 6272559592575707807752) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167620109) (lf 3162451) (lf 5167620109) (lf 5167620109)) (node (lf 10920724715757726105608) (lf 105563585773596) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 59929625501773) (lf 747687704472633380) (lf 59929625501773) (lf 59929625501773)) (node (lf 138554573168868) (lf 7305649320498383061004) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 14161436819) (lf 105564055560256) (lf 14161436819) (lf 14161436819)) (node (lf 7583703081) (lf 7084387493895012302902) (lf 7583703081) (lf 7583703081)) (node (lf 133605361377491) (lf 108864469516336) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 8117450179329202356244) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378251) (lf 113262784528460) (lf 1946378251) (lf 1946378251)) (node (lf 66524279136281) (lf 16107110512) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439131) (lf 1062972120760156228) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 1062940778772693030) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 8707800059272789360708) (lf 11208417415)) (node (lf 864779649611399312) (lf 6420223625954293252120) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1026937276495052932) (lf 909804096918732812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958119) (lf 6567788562548890320904) (lf 1958119) (lf 1958119))) (node (node (lf 9731956875) (lf 3293533) (lf 9731956875) (lf 9731956875)) (node (lf 7181033515) (lf 7822239234749645635624) (lf 7181033515) (lf 7181033515)) (node (lf 61028197556239) (lf 936853736860024868) (lf 61028197556239) (lf 61028197556239)) (node (lf 1974385) (lf 7674611223571009454092) (lf 1974385) (lf 1974385))) (node (node (lf 10537345173) (lf 756694357796782104) (lf 10537345173) (lf 10537345173)) (node (lf 16308953267) (lf 117659958689846) (lf 16308953267) (lf 16308953267)) (node (lf 51132995510293) (lf 134148203995184) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332411) (lf 8707610890496253411364) (lf 8255332411) (lf 8255332411))) (node (node (lf 1286173) (lf 1135026965952036954) (lf 1286173) (lf 1286173)) (node (lf 106115288604825) (lf 134153237332063) (lf 106115288604825) (lf 106115288604825)) (node (lf 51133398229021) (lf 1062972120894373958) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067569) (lf 7674728333653995716650) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1597573) (lf 3408145) (lf 891820483057057840) (lf 1597573)) (node (lf 10537312397) (lf 6420223621556246741008) (lf 10537312397) (lf 10537312397)) (node (lf 16980074653) (lf 1004403881100640264) (lf 16980074653) (lf 16980074653)) (node (lf 778327) (lf 1099000918584492112) (lf 778327) (lf 778327))) (node (node (lf 756683911430455428) (lf 3440961) (lf 9003074078436385194076) (lf 756683911430455428)) (node (lf 56628540153895) (lf 102264782405656) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 1004396185324437524) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1062924286098276360) (lf 7181262891) (lf 7181262891))) (node (node (lf 82209907429036952849055752) (lf 3342709) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7315169293) (lf 117659019165736) (lf 7315169293) (lf 7315169293)) (node (lf 5436465169) (lf 882796792805621798) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 8707745985290935238668) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642899) (lf 11275624488) (lf 14429642899) (lf 14429642899)) (node (lf 2007189) (lf 138551351017536) (lf 2007189) (lf 2007189)) (node (lf 1761367) (lf 1004411580903374904) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 7453367401470543560740) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1409392645) (lf 3440925) (lf 1062960569982206000) (lf 1409392645)) (node (lf 1319067) (lf 8855256889685120040976) (lf 1319067) (lf 1319067)) (node (lf 35737953509409) (lf 990866691188293640) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925351) (lf 1099008059235991647) (lf 1925351) (lf 1925351))) (node (node (lf 13624369291) (lf 3424585) (lf 13624369291) (lf 13624369291)) (node (lf 8486322024707295297670) (lf 6715371533333206204444) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140427) (lf 1004417076045676564) (lf 51132727140427) (lf 51132727140427)) (node (lf 8389533805) (lf 8707854069482969071624) (lf 8389533805) (lf 8389533805))) (node (node (lf 5570207763) (lf 3506557) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959233624260750) (lf 8855301942174068244526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618214931) (lf 945860936517435434) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250566740) (lf 765693303735009300) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12416393367) (lf 864793393975787578) (lf 12416393367) (lf 12416393367)) (node (lf 135801968320663) (lf 13825409102) (lf 135801968320663) (lf 135801968320663)) (node (lf 14363033752) (lf 1004413780731969604) (lf 14363033752) (lf 14363033752)) (node (lf 1056891) (lf 9003001990056021557284) (lf 1056891) (lf 1056891)))) (node (node (node (lf 7231862348606289805445) (lf 3211559) (lf 8707746009480191049784) (lf 7231862348606289805445)) (node (lf 2214830105) (lf 8855364976076177129488) (lf 2214830105) (lf 2214830105)) (node (lf 1663171) (lf 105012756086796) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 9002677715489687502856) (lf 6778560549) (lf 6778560549))) (node (node (lf 702640716170477700) (lf 3293523) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11342766245) (lf 117658213859356) (lf 11342766245) (lf 11342766245)) (node (lf 51132458639373) (lf 122606552743972) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960527) (lf 8117306059743079727116) (lf 7449960527) (lf 7449960527))) (node (node (lf 46731190542357) (lf 734172510832263184) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737416572945) (lf 7600923349557583544374) (lf 35737416572945) (lf 35737416572945)) (node (lf 8043744303020015894674) (lf 114355585286192) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 8117477200926966628372) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107127819) (lf 1597516) (lf 6107127819) (lf 6107127819)) (node (lf 66524279021593) (lf 122604942254092) (lf 66524279021593) (lf 66524279021593)) (node (lf 120410684874907) (lf 909835989198389318) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 8707800042780114944038) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1122313) (lf 3309875) (lf 9003002007648207601732) (lf 1122313)) (node (lf 417827) (lf 92369177608216) (lf 417827) (lf 417827)) (node (lf 5302181895) (lf 945860934504169484) (lf 5302181895) (lf 5302181895)) (node (lf 16040911047) (lf 8117315064743311228936) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222795) (lf 3260771) (lf 11745222795) (lf 11745222795)) (node (lf 102816082649227) (lf 102265856147496) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405666967755) (lf 945846088077295652) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577312605488510795824) (lf 828739301008605196) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295441557) (lf 10939990040) (lf 14295441557) (lf 14295441557)) (node (lf 8929061901273685835922) (lf 105565599039546) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14295916741) (lf 891817741525762098) (lf 14295916741) (lf 14295916741)) (node (lf 16980599019) (lf 7305676355290286866468) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164982626875818004) (lf 1335416) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 67623924949035) (lf 860268901815189512) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 1004417079669555274) (lf 68725718556701) (lf 68725718556701)) (node (lf 8657969217) (lf 8117477213021594533930) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1597575) (lf 3522833) (lf 990899676335603760) (lf 1597575)) (node (lf 8117288054694580748428) (lf 7822176171160722800656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 2072733) (lf 891817738707189768) (lf 2072733) (lf 2072733)) (node (lf 1827023) (lf 1062964973599031378) (lf 1827023) (lf 1827023))) (node (node (lf 1138699) (lf 3547567) (lf 1138699) (lf 1138699)) (node (lf 88859811120682653817520134) (lf 864774699392434200) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291179273090748661770) (lf 860285395295158292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 9002812823478508863496) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520417976457) (lf 3424633) (lf 88520417976457) (lf 88520417976457)) (node (lf 26941189349415) (lf 138549740404776) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418129) (lf 990883183862710310) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880275) (lf 7748542315054057996300) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026202252887867526) (lf 878304193596047406) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772796967) (lf 981901273039798348) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038389123694614) (lf 945860937456959544) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16980599005) (lf 8707745998485074772004) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 1062963868517138480) (lf 4630683653)) (node (lf 1826977) (lf 7600923328666862616592) (lf 1826977) (lf 1826977)) (node (lf 11806492703664705503264) (lf 1098983321566609416) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1990891) (lf 630578717843881992) (lf 1990891) (lf 1990891))) (node (node (lf 1140957195) (lf 3260747) (lf 1140957195) (lf 1140957195)) (node (lf 22542605918217) (lf 8855193845887406506012) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 990873288258060308) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623630630988) (lf 666609713886167052) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (node (lf 7583703087) (lf 113261375242286) (lf 7583703087) (lf 7583703087)) (node (lf 102158438020455122562727954) (lf 1062942977796333610) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549861) (lf 891794094777827348) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876937) (lf 105564055633984) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361651826838) (lf 131955623329876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 945863686705791044) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 6789167522324991524902) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2617368583) (lf 3506473) (lf 9002956965054864048184) (lf 2617368583)) (node (lf 4362346521) (lf 131951059927056) (lf 4362346521) (lf 4362346521)) (node (lf 6778626117) (lf 860288693293219852) (lf 6778626117) (lf 6778626117)) (node (lf 1876133) (lf 6789140484234552836104) (lf 1876133) (lf 1876133))) (node (node (lf 85771571798148) (lf 3490135) (lf 85771571798148) (lf 85771571798148)) (node (lf 101716168319113) (lf 138548935098396) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344827885064449117683724) (lf 882810541331480612) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194319) (lf 747674507178983436) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182981046450943836164) (lf 864780748316999696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 32439284424723) (lf 864791192066850870) (lf 32439284424723) (lf 32439284424723)) (node (lf 1744981) (lf 122609640030256) (lf 1744981) (lf 1744981)) (node (lf 1693423836756623476) (lf 9002956945263654748180) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12550643867) (lf 13826023502) (lf 12550643867) (lf 12550643867)) (node (lf 12416639145) (lf 105014769737770) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 936857580520210502) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 882798990016774186) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2751602697) (lf 3424567) (lf 9002920943954426413126) (lf 2751602697)) (node (lf 1466531) (lf 7084333434206809341976) (lf 1466531) (lf 1466531)) (node (lf 1035945575865442498) (lf 990868890211549196) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503777959) (lf 7674611221371986198536) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892968591) (lf 3244397) (lf 13892968591) (lf 13892968591)) (node (lf 1053937981793255562) (lf 7822284270745919422504) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717255) (lf 1004423674189283364) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194349) (lf 936825693676109836) (lf 16175194349) (lf 16175194349))) (node (node (lf 1237015) (lf 819744752848519196) (lf 1237015) (lf 1237015)) (node (lf 1466533) (lf 12483231802) (lf 1466533) (lf 1466533)) (node (lf 134705007206611) (lf 936853737799548978) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315707) (lf 828752495148138532) (lf 16846315707) (lf 16846315707))) (node (node (lf 86322065875085) (lf 6420151563962208682000) (lf 86322065875085) (lf 86322065875085)) (node (lf 12550824091) (lf 738665112055087112) (lf 12550824091) (lf 12550824091)) (node (lf 12839492372788973043740) (lf 990902975072010314) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3162371) (lf 882803388063301680) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p33882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12b2255c4570955141e30f85068a0b187c282450b8c3e142a1ddc43107750efe21883be878310c41e0455588b21552205c42f08150ad613d82b4856309ec15842b784f60ada180c27d0601429605890a48abb11642ae455788b2155a157c27b055d121622a84848b5f18742d743b988620ee21dec43107790dde13f8376860709f4181448788aa121a241c455090511fe22a847e8903115424044af88ae12ba258c4570961156e22c855a8bc7186c2f145df8c36177a2eec61b0bb9178630d85e0a2ff11648bf516d84fa45b287fc43121fd46ee02790bea1ab09ec86a51b986ce451c0af51b7825e46d603582b2a367038405e8126905f248441751b185d63dc2199c2af056a19e41994841908208d242dc92110b5237e47988de90ff248443f51af84d204ba8d6c827122946ae36086c30c9146a60f490d8a34f03ec07b802aa34b0d341a78a448ab311642ac51a3886603cc86f51a184f2011c8c0862d01bd467e13c8675227a003c15a50718ad641c28cec1e901de094a8cdc6590d1520f644f883ca33309a40e5446d809211b28cbc61d0b65465633a868aa3271b7436d8648a32310c40c883b8a31f076c015491f9242247a575d18f15d629cc1e48a7095d70f541e78aeaa31f0f5c1e683d31515463633a86869e4b12fc26c8f24a2b719a48ad518b9ec241dc2b49094953f1f3c3eb87b48ab31c9c2ac4a7b953e29ea8c4d0231e9215a48234559829e15628c3c7f9223645f43244b5f846e09040e54a9f953e0f441e38af4953f2c141e58b5e952708fc12681ca88df01542374a7b952629ec1e28a9ea30b45f48c051838c3a16da8c0c067056945fe30d861d0aa945f633e86790fd10d9e13b8366a2f7098c0e5517988b205142ac511b8ff2446a8bbc4590ab1204e4788812a2eb01140df8098a2e70efc0c88199013145c622a8673090545be13d867505610c9e0718326a2db1aac05c8300866b10cc19a516b866245a637486e50c913c8679091691e2a12fc79551699e4245a425e8f16a2d3130c790cf231e4213547885167898a130483a51658076458e3278464915323c4454482791e2209a8b0c3d70e65457e22584d703e643d488b915d915620a64488828a2b7015406f4ea79d623ae42b38ea6a2b318dc31c8786a0cb19fc83251578cb219d48955155925e24c4482515381e604b28a8c6d50d6e1be28a7c7f10879453626681071499452e32f86591f3d45267c086f11f31451e4108871925221c2098c6b70d722eb2095c131047604aa8a2c26901ea04a28a1d1430caa194483c51439f3e19347d04f6985920b0c7b451419f020afc7e3513f829e15721d4c429075144f632f80dea277115403680ff090d44e61d69064a26f197c89ac04d01bd44ce05784aca26307840ee84aca25f1874367802b03b6094a896c89310cf24f44334835926220d2895c7770eea1922894c26d216303cc097428d9f0e3f2415f8e9081bf09e414640db81b6004406f42b384f60aca842c0af095d419613d90b09e3b40fc25f90309e273c748378f1320c93c7678e84c1097e3c9a78ed08509b23c72893c6a7095e12ac011877d0c91111e21684469e27131c25f8f128a13187c07f8508a24b02bc25851238efa15242ef51218cb21a7c364511f8096434c015511d885e1e0c88dc6db0fd111ae029846aa23303cc1368126a22f15cc09a815ea22b0f441e58b54902324ac40851138dc21c2a3bdc77b0fd144463fc87b4a21f1e2c2b88734a21b07bc0af510ba206085c869811901a9442606a81ff0416094a883c40104a5441645288ff923223fa881c2112203047c06a4807900e244c39a50ff8eb606741de48bb917624a445050fd917624a442450fb804a004423550f9803200440548121012a43de0dc81b104a543d6329803f0ae61192879c7030dfe1fa2878c56b026e057a877c4510e2204dc29f50ed82be43ae427882592022092874c1870e9a439e0d7876521cb20c44798924a1c71b7c38550e1847608e419a87df077d437e3708334a1bb10a40c2874f07561d9486dc87b127a246a86cc7790bbd435e86b83130622391a86bce3b062a39a204ec0ad01a9026e04e800f0135432e22b90caa1ab19d416d83af00de0ad2865c6ab017212ba003c007000a432a869c141027e094a284c6eb0a11434621986eb0669433e2198332a19b187c375850ca1971c4c1b350c983220f840e550c78c3e1422862d0b704a522b649488ba9003200445648c19216230246ac4c3203d22160c98252901b203444248af900e235243ac80710e9200e40188aea187114c2c7846890af215c4958872a18324ac42b50bf88a61974235432f88660cba017c035006600bc01690bb21723b3285ec45308d942ee32f865d1d9921564948854a173114c235481b9216206a367c197033600aa365c6cf0c5e1b2a0cac199032a00aa85bc18f031a00aa85ac77903c2177a859c6590e1542c603982b4925b221c49e892c887f109421f50af810e023401550ad818e0432855d0a91dca0c5c7f350a986260c441828ef0a14f3b1c7c6830f1ee1429613d832905f53b6e7dc8f8f062a3b6a851c31706263c1a82fc56d0ac2417a84fd09f2143146c28a8b9aa13f2ea484ec51d0a22295284dc06b00de094a84cc04f08dd38e684c8e39005e00cc75e4e39a132392c01c8e38a13300c401b803d1c75) (ReplayFast.packedGroup 6 0xcbc12483c0a51f01f40d7528d8d520c02945c22907f54a263b5878e95bb2b742fc8baaa50f011404a5285a2ce0252941d1a706694a0622c84570bb949fe07f8334a45b14248b691c2905b20b40fa481f8fde096435b80c7103d231e91688c6a4fb0794129527b8f9a1f4493cc5e124ef090c863527587c6111c3e787d124d149ce41e81f8a4e320ec446520583a21db490281f8a4df012c04e526d83a61712935c2430bc149a6150833504920efa8e1c0ff2385499e0229167005549968b38092a4c7090c0975261809211a292fc6ab218d497603885a90cf6121292dc22903f13c7678e901aa4b310fc0fc883b11350dd615583750055060e069912e8303060c0c0836710ea201292bc1db03ba00aa92ac185035d210e40d8842918b238446252538fe248d2928c7f12415493e7818ef9097a3bf2926c4c12041492e3a987e8a4931264278c6d909e1491e39087e8a48b1b641925243a486135c2629018a487407c2609034a4831fc421f523f83a21db41fd523d8d420bf2777c3111ddd221630e8884a4771fc491cc43f0f1e48de4898894a46b09841a880cb241548ce16e81caa46305b40b1802aa45f0bac1fd522d91ba1672915c07d022948a60278468a40f1fdc9035227865e0cd43728300a44b214c4555223812209a490b92218492072a90fc7730932171a8e5c43d239606ba90ec7850bc5486e13583ef088d48662f185e10a86184290bc091242b09a4093521383220ef2908ced31dde0c1477f520f868a038c905520d8096035a905c43f23ca044a904c0f1025d481e8f5890f0df148163c7883d907a24e2901c1d90ee60fea900c375077147fe0c883bea3fb019c15951fb8cea0aca8fcc1c9013547de8f2843ea3eb07842f051f38cfe1212094c243025147c60e985f10ed6171a8f7c8b9126d05c61318171043d47b611591c986160fea4a3c76d128e1b54175890310ce221c8e483248dfb07ac3c285e08def1bf43dd86f6a3d7096c8f4c7f7087d479e1758324a3cb207444d51e381e6433a8f0c0f32389477e32d868aa3bb242437d51db83a207e28ecd01f099a3c0a8ebc04323ab02bc06e51d389963be28e8c83b03f1473e3bc85e0a39b1edc21f490f913a243a416c8351059472e418889aa0f71264239907aa39308ac1fd51c7a2ce025a8e2c6e1219d470e37590cea34b19cc345519d8cba119a41cc117103620e28c3c8af114d46164808804a2ab45543c7517392261e3a8b5c267088d459e031806504a545964048844a2c71964343515f84d6111a8abc23511f5207e08986f9103e243a8a8c6df0a15453e00c8092a283039408a51279f02194c7c7511b8ace3cf288bce3f1d2e0c3c73e510f8dc20cc2885c88707f144264898792a20709ec8c350f980964422870c04b22150cce13d8332a1bb10c48b950ad886645aa7b4c27b23092bae05590f894f73da48a049478fde45424a2c64d221d250e1e790dc92830964856493f8696469249ec61b233924c62639166925f13648b247778eee446a193c42b064d24ae5758a7a925309ec8ab4921884a453a48cc44b22c5242e01f915e91e71fec38548f1847a4382472c0432205227e22b9126894700fc88b436384ee0d8a220c42508810c962158324889f113c25143ab88520eaa14fc275053d0a6e13a829a853b09d414e429984ea0a62190c42b0641127e227849e864710ac191428784e60a1a1b4c27706d10d9613b8364887b109421e443b884a10ea21cc4250871119622584648a7b114429e4479889a11e229cc4510a71150622885408a77114429d45c78c2a171a278c61909e120fe44f883e913b227c44e488f913e223a430c89f10c1207e44f881e846b23cc11a483b91e620ea461c8f31185232647988c8917323cc472481d91e62072448c8f3117120c64798830801b224400648539122214a43cc89110f12026478880891df23c447748d791e2235a484c90b12112196485886490bb242c42e48dd9242237245bc921116d244e498892e91c324c4470488992622222431c93110c523de49e88f6901724f440548db927a236a443c93d110d21ee49e887a9203240448948ed920223b2475c91911d5233648c88cc917b246445e486f923221ba465c92b1195220e495888291eb24a447a47ff92521ffa467c929119d1f2e4a187ca9277251c3e548fd927e1f2a47dc9450f9523e64a087ca91ef24ec3e5469991fa1a62315c8f70c5523d647a862a908f23ec315484591f218aa11ac8450469210e4218234907f211c11a480b907e08d2006c80b00192026404800c900b201400647ff8ffe00321fcc42707f10fee21383fa8b9318542e445c58c2a17122cdc6170b35167e30b859e8b33185c2cc459d8c2e1672279c61909e51276227849c8943113c250449b889e126a29fc4510a7d46a630d91a8a3430b548d0519f85ae467a236c45308d9436630d90d8a30309ec8c0509988a64262237c45308dd452e32e914aa27319fc89c51c184da454a898c457226144ce22b9132a27f1c9c89f512588ae449287ac44b21e9421622b908488d7114c23551238c36448a86fc43321bd46fe02790b8a16b181485a50c380a6430a198c43306610cde21983368a1b187c28642fb84fa0bea17fc27d05fd0bf613e82fca37b115c84c45db8c36176a234c45308d1119e22984668967115c25944ad88ae)) (q (ReplayFast.packedGroup 6 0x204c5b08c25010606842c5935c984b040c0828c610432035a5b0c655183200cc143884f12022144409801b003201640078c2516c2020c08180d896c319545b08217034205f42af81a1086210b40be857b1b7e1c4439983cf07aa2b1a5b0c1a11b8a1f74122843103de05f42af857b1b7e177c38887330e6a0f3c2fc85f116c130966a4831118c12906218843322de0ae416e82d726562904612856d1baf30d42458de4984b309401a86530916123c6728de51bba0a1c42888a908ca12f426a8dd7263a37aa612c65317fa307c61a8041050e21444548465091212f426a8c29184a30ec98ec69f0cb21c143644a41886210cc33a82b70036006402c800f22de0ae416e82d726564da498e936b049e08f40938653086210b4020828710a2204c454936d26ce01f42c58a33078e29029b6c44b183e2fc4244892f185230ec3828530a6d3157c2b3931d043605f40d0936926d733942458bfca6d3194c020828710a2204c127823d024e1f9c9b38c1f185e122461485290c16172c28653678106122c6a7810518cd4d96218843322de0b6c16e932b1b1e30542458d94a6c71c143425361885e10c4219932785fa4c9c17d535f8c6e1b129aec21b02f94d6e09e87fea6b319843a2863f0d894d5e31693558c6e1b229a9c42f0862050c1bb535182424d3e02281bf01294d3687281aca697165c0e085b8a69319843d68744a68f240439953458c6e1b329a1c0ad06054d062178433267f1aac05c8302a677197499d533da5d6251299dc46f086210cc33a82b72673003c85c53378d2e127a999d33316cd4cd631b84aea6670f1c1e78b86a6631954143532f8c3203b411a532d94020f24501532b886210cc994c67f00e60ada993c63700320ada992c69f22494c8e04a93218032035a98fc04b0432475298ec21901b94c6e0b785bca63313d486553178b96449298ac5a1262701a424253118cce119a987c55f0b794c362c48610a6171ecc984c21d08414c1e10e842f085a4c163d88420a5d31ebc2104ccd83de342a648c431086610b459383cf14fd11be2378ccd25d23242981c1a915294ba62378ccd1a2a4be49745301809e314297ec5cb0c15349638d87449a4310bc2188d13829e1c9c1bb4d118d3e1b12687c65d25cd342e3c484209923342c1828d0e98a3196485c4c038a4a04ba237cc51009a44f4171846f1a420e4c648446f98a2013489e82e318060e24689837f07260e542378d111922349401892fd25ed2a562178433085a2a52690c15318a2345468583891a26092c217823d086610b460181cb03522a5654a82eb14fd3456217843325e931466908c510726324401b83951a4a0dfc68883891a26092c11e842d08de4c048ad913d1a2a011c3298c03039645840d48a72a60334841c98c9118a20e24689824b049e08f421682e31806049c0e58d0f035204145014d2198a20e4c6488037072a34941bf8d110712344c23792f70c9a348497c8d0b060e343a237c65f072a11ba97fc0550cd242f297ec3951a4a194c68a92fb80aa42fa237cd25072632442af857308de345297cc42f086648f297bc713026a4bdc1b3887710e2209c488815d07aa1cca97bc3c9078e4bda8b0c713026a4be41b3887710e2209c488916102b94be61e583cd25ef05748d68732a5eb02b417d52f3807a0574978d0eb050d45e62d09178a5df16843398484a5db1c5409e853c88db199c2c6846ca5d7240442752e99a420c5c62852e7809242e2972c4310866019c15751518a4a4542971c4270eda23da970c87b11254b7e31c84830aa54b7613e827b0661154e2a985aea5b71fec90d52478e4a491a96cc76d0f1d4b5e064825903f14b5633391bea5a71ffc410815c89e303b427852d18e9a061c2ce52cf83d61e142ef51e581de03c401541db83ba076c042c08b010a00aa0e7d1e50881030606081cf03f14b160e8876d07f14aa6175923e866709b421680f325524b14867832f0fa2111c20c83e906654b360c3874d0b354b2e43f888aa59315ec0be52c78cea0ad2962c41904da03cc95480ad25924b1496383dd088e1fec20683010c5e46321b6c19500560db41de52c9881a489a963d2c5255202b4079840d244e0c0431b82b5001e037288fc0ad04fa447a962c26d07d2111c95487fb01e61f4419a82a5081a02b418092c38c5e1a12954c0f304da446495483e9088e1f44960c2dd06694afe1e781850e9e0eaa95ed2bd1dee0c4c76552bd862e0c547bf52bb9e1e0c447ca52b982622f4435e8ba8a56f033c782526d8ed649b295ac19d0b5d4ace790893120d213648464149829a052412952a9a5521fec0ba52ad8a8616ea55ad2ad0d722ad2958c3151f694abe2868526a55b1af435b8aa2a55309b407991192552111c20683eb07ba4ab419a8067230218dc180801101314ab6079832b244e4aae008801901314aa6867832f0fa21ba422383e907ba4602953c7d1088d0cce1ee8333254b003c00c80dca547040c06d41df885e077c12952a18f9a1dfc3c190b30c91495603e9254a4bf0bfc371925ea53f1bac07f850aa53b0c2c669520385d6480a94dc0ad25331a8417f529785fe02c4056812ca4e32f3c28d8baa8d1f0d340638ec68d1b0fec93881f882eb1a34316868e82cf059c0ba802a9087210c08952958086035241cc259107207d2949c05b053d49fe375927ea523) (ReplayFast.packedGroup 6 0x11940f781a1035216fc5fe9323024233bc26584b51a024c9467541a7834e0dfc1be83831a0d1c3e0d081a9012a2ff2315c15f02ba07bc0d480d702422ff21bec1a706fe312c1be8d1519a10df60d38d2106fe33d4388837d1896337c2b3870f26a6322c217843106ee004c0998021007e00a413f862b1852340499285bf0a7e23644148c249853069c690837f19ea1c441be8c4b19be159c3879353191610bc2188377002604cc0108c290e6a1e24216894517e118ae67a85670e2230a439a82e9089611bc13a87dd0fce091467585e30d2e4c24453862b21d243d433586ad096a4d8c67753098f1200fc41288af02be14fc0f785f10c1a33ea874c44b08de09d4453862b21ea19ac25f86490cb23402614c03f0ace24544138c2582be07bc06e470f9a4233d42b387110c7e18c43878d01184a30a439a8911119e14fc2df912519d617046858cfa985318fc31887890d991c3e3878c25984a30a2387c70f18530e04645470f8c7e348467a85670e221c3c48a87350f1230a2387c7110e1d30a6217842d0f162fc69848cfa8e1f15a446b88a90a7e43d42df84bf224a33aa1bec1a706fa194c1bf8cde86fb069c1c1837f1a0d069e0d386570caa0e0c6e841a79a4211bc2178431070243a402081a7185231dc62281370ad21c3c643871d06fa0ddc62f801300360af41438851104e05740d081a9012a2fc2387d0e90702069c6148c451a4231dc2b4813717b20104388936b050e0294428884f104e24040ae815f0e66095c387536b88de4d9e15d8c56985330a439b4e0b8082382c1434c29985215a42b99367185f008400980d89853010469083791c1630a41438851104e036c0f790f102c2367c0d081a9185e4d9602180952687006406c4c299c160104140846f051e10bc2188c29050e2144413815d02be06840f7910d06ee18e431893652647010c991510d8026008406b4e0ba6de11ba6d5c1ef01b52fde15f8286834f0e040d38c450e6f326468a83051929069e2378bf7057a040c8748041070234841438851109e209c40988a912024dcc6d581a70e6e15a41c18e248e6f30a42378041057a0a1c42888270e6e0572614c13318511cde0208281085e10c439b934306ee382c099910ca68718fc38e93431c3f35b41828d409c17010c217843106ee37e601080dc8e6f06841e1846f051e10c4216936a834f34842b990f50e6e30bc09b871121e2057439981a70e1d1cde0908573085e1f9c3ea84310e6e0684048815d02ea04cc85983770c721a2a39bc121008615cc690827f085e10c4216892b010e387c39b815d026604dc1bb8e0b0c8a12d401580af1bf11cde2b981a70e6d387e2b98d21085e10c4878815f1c1604cc26584c906ee387c70c92c58c7e18c4685c7b30d991cde217842d03de1c3c68587368e1f1cac690835d085e10c421683cf07aa2d3c5ac81d10b2a17940fc8833110e0fe4962870f0e6936ae2378041057a0a1c42888271092233c6908c77026e15a40ae81a10706321c388853d1b2b165c2dd4bf7a1d20e049b88d2117ee4dd41bc8041050211bc1478be51b3e30540528dab0916196c6ca867326c94dd65fb80411a424ddc5f28d9f014a0e0c6d540a5814a0a1a5fbcca126ea2fdc9bbc2e5086210b40e483f0a6eb3264127823d00ee04bc2458cab0ce64d8c1898cc2a6c719649b1537188de0aec1bc8d46a1d34dc463045c785763522052c7110ad604dc228846f04ea108c4248851109e233c41389010a7a14fc878815d0e661cd43a681870ed617c40e982570fda1d94874892500b622e411a87ff014a171a9b9c05b0352020a9b8cd491a2a0c14699536f85760af46a3536d87920f5453e5343885e10cc9a1536b85ce24aa9b2c2e70d154cee27a852aa65734cc8b7c31f1a9137ae21784330d424d0a6f2c87f103137762e084a09baf0c4c1868d289b730cf41a88b369b5f019c9a74c0798160c146034c358e3645da5b0c65b0b1a42f2520c13721e21cd42f8853e88df11bc99d8a41186a2d8261dc041006a2ff261ac431086645bc16e82d726564dac218843322de0b749958c351a9e122c6054c35886210cc33a82b70032003c188830526c2315460fc21701b92d86218843322de0b5c66f8c3b1a9129065209365086210cc33a82b700320164007916f05720b7416b932b183e36bc66f8c191a9237445b08651186a372a61dc30526c234ca61ac65b091a4d8c6dc4b6199be2d846524c29826e4d9a60fc431086645bc16e82db0cea0adc00d801900b2003c15c82d72656379460f8ddd17ed307e0208657049608f40e5828710a2209c40988a91bae119460f815d02c204d409b81ef26ce37ac6084c1f8352307c61f84890cb630a434287051876135461a93698b1216f26ebc55f0ade15a49b38dd703524da461a5367885e10c469083770e3a38926ebc0410cae0a1c42888130ade375c2b4855f26d24d9c10e8deaa6d330bc9aec39b0cb61ec46924deba6ce020c08180d69bcb10c4219916f05ba0b5c995936a984b04d409b8cd91a4233d2520c431086645bc16d82dd05ae4cac5208c249bbb122c6554c25849608f40e587e3184a36fe2d785ba984b1cac690839a96c300cc0d4828710a2204c0418103020a03646304a41a6ca10c42198675056e006c00c8059001e45bc15c82dd05ae290466f8c191a921954019828710a2))) (q (q (ReplayFast.packedGroup 6 0x104225846f04ea08743988287109221c44068e2507364ddc61f805b0ffe029c97e8e06901b1ec41c68569026a11bc32d935d1b3e1d141cf870d06cd1cc623782bb057a35b41c68d468c4b11bc65e93071992189415d8c988c4b159c65c8657008211bc143873110921894335866d115a32ac2d0847f090a139400d85570b7e172c65880a7089d1cc632b8041089611bc13a87130ace0a1c65c884911ea1a4434b931719611c3e3d7830d1c55128e12d9258886f3454217842d192a15bc2b98d391a82029610e9304810734540418c951a2a34ac09a8657008211bc0528d2f071a3504389837d050e0aec694437d885e10b4428884f104e24040af8ccd0e6902962378431086610b41cf8b2916b20cec694408386fa11bc041843718220afc64f8d8b17c6195c0208433091635dc6a2831f15c60e6c1e183ed014a16e42d08d82886f3514237843305760c7c57182e507350df61be842301060c146b64423826a195c020844b08de09d421784330e26108c14383d9052a0a5c1488b2f05e20bcc8b244238e2604d44248851109e21c441388a912020d9c1b484a302ba119439a8733073e0e9c1fa82570bf21fb40fc8765123e20da1bec3051931020e1be8083193e11bc1ec839f071a3282041c657008211bc217842d061a020c09a83d9073e0e346d387af084207bc10e815f1b46209425e88a708c90f66217843108662d441758b288107195c020846f085e10b46c487af08420e3410e8d711b0a0af425e8083050d0df61ec8d7d196204d41be830d1c010df632b804108de10bc21687af08420e340f7837d1b310f66186813b07b236221edc3051acd0f6623784310866359c18f8b29071a0e7c6d3437d82be0af4978413b8f5e04ea1b2c13d0e2a14fa14ccd151a6504ee33080a38d3e1b32041c8511152119202fc89d124d001e3fa84408003069c66f800119ba001c66c400d89aa2462003cc4b000e10bc216838b071a322c6838135007e1c4c02f8915104e057c0f7800d0841017e329803f085e10b439a8789084207bc10e815f19f620944a288a71a02119426486cb0e0a33ba006cd070e26194c01f81350896312c5ee846f0fba1f5421187890e6a34544888915122e3344438882711520d9c1b4815f02ba11940c283f504ae036c006880b106607e42f284c9097a1ed46778ceb024202bc34f8bfd095e122c27a8ce4801b09d4051805f0019001e1c5838d191615cc683400198960004003842f085a020c645856f17e1020e217842d042e1082003c789027633d420f8083072e001a041c0830abe3364237839f0786341c1cd86530e261cc40258145122e05f440681a1037e0f6c1628bfc8277159c2b08d070f6233ea041ccd908de0e7c04181a107aa3244218842d085e2d3c68a82eb19a1020e003804b0abe336423783971a0e1c4c2b3856d19ea33ec0a2821902fa06fc5fe8c3b00b60b1468a8cd102764a8c041413b88de0e7c407885510e20a641758364827318bc31f8744800f157c64585690ade33d467d83c326b9000666c846f073e0004311864f0ca63404683842f085a1ebc210839703de322c09a803f2371000666c846f073e312c218842d06fa322c00081a1000e2d641ea839719b211bc1cf804b1a0e1c4c3998217122205f4438813306cd001e66c837d191600042c88d07000e15ec67a40078e2611bc1cf8431085a04f41b3887710e2235c488853f0e6a1ccc1ea81790b162b1c2f88cfa8003322c237839f18962f74000813b027204f467a800719de29c42bd8423086210cc2168b2916b228cc071834504c2210a003c57b1072123c5fe40019916312c21b800116ca11bc1cf871306ce21dc43888d711522444232870f0992132c25a853f19f634046758cf50b964c92000c46f073e000461d88390b22341c00388732182220c66982c105320cec1ec4839886206fc5474437991611bc1cf8c4b086210cc2168cef14e210dc8748cf5006a1c541b3887710e2235c488853f10722ca45198b59072e038c1a282611a0e494439a4839885e10c40bb817915162a245008a6703b220e2538c3c308de0a3c218812119a60b9c1608a7102ee2bba874c46f073e312c21b8cf50e2a0d9c43b887111ae244429f88a908ca1c3c5b2c3971a0d1c3e2df87350f1217b467d82190b16183a21bc46f073e10c4219842d072e341c389836710e2244439a857b165228cc5ac80e3068a0984928437d99b2312c5b28c4b06fa33d4237839f21d210dc677848919ca18ae3399314886f312c237839f21d2010c66982c106fa33d401f81350862143c315870f02ba2084411885510e2220c1b383db07b2189c38987f5086e0a6c683920f0af228ca315d0e9008611bc66982c1007e016400c806919ca19b414f8859104e18aa545c431086610b45458a7d068a2802874c46f19a60b040a983c3051e092c11e843117fa072c17390e896cb054c66c846f073e0f0c147824b047a10c45b2812119a62ff40e582e7058243a60d48a7096cb336401f813508de0e7c66982c116ca07bc0af8d151042334442a8871063e37ae14d8c298c4e0d9a5b2ccd319de3364237839f0fce1f542188c291a021c2c26586f116c930a666c815308de0e7c1e1842f086210cc2168deb19a20c7c594839b184b1d04210437d807e04d4237839f0e2a0d9c43b882711ae22a40af815d0a7e) (ReplayFast.packedGroup 6 0x149c6de4cbd8b1632f267ac7b30c1933be2938df699d704f41b44ce58d420c02643c1c1190d336618a8c9c958f161c5634cd18c3a187c99c848085b301140de82d91993019c04c4cc3862235922f5c61b0bd62e9a65ec61d037e16d265cc3111a99325e64b8307193932c63d787369957186c30f913299431d7c48f88f8993f1c4461290f0992b04842944c918b0e31f262ac1ef18a9322e3898734990f162c8c144a1834230fa001c4bf0d26234c45788bd114e1284001891898fb186c10e860a98ef187430f8a8e900f201c4534c6d8c5a4d12633c4c108c9317e3318c5d8b0e119a14dc29b115531563c4860c9897187430d8b2e988b135c2324c3f8c3a16ea61dc15d184b46b439a4c11877a0efc1b78c07855219225f8ca6b155a17c45594bdd81da49125b2d1dd11312d6638d917e96a305142ab4b2f88b244fa594c61b0c3e2b8e34f84aa958f186c3d98608951f01a42404a898e9a1fd41ea8a718882280644b891f0ec926863f8876b2471220e921924e908701cc8f9477b8ff21dea41cc3e7077d127e09a871302ba451c1b44129846e04a21b2d19d06ca210c24f80550092014c72581370e22157c01680111106398c25885bf0a7e236441488389107015402480531c96157c0168882907343c40f98838893f0c2c544802d14020d948ce855f14e2210c32e80490022127c41989a0951300b450083650caa46742af8a7110861c4432e804900220c5c1858a89093f0c5c32a871103e6127c0af86cd104e1e2448a87349513157c54489a106020fcc1b4887112221cd43c486cd0b0e3ada545c06105392a262c38e9a94e3012402983111ca10d8e33a83629403210c0088053009204dc09e8e53061620cc72748438092015402988431c960c5c72a830b0d42393a421d19d1086157c0248055005a280418b804906160c4474b80490d4239f2519c0a1098a3772500ce631107220c41c491791120fe2421c84300921a7c35589169343161c7404917862e212e1858e829087015402486ab0d3e39a41878e5a9073161c7334365809201547358365062e3aea1b2c04910863ab402a8e6b233a157c008869f096216fc42588cf06ca20e474f484ba33a01240298e57026e00b4410855f1096057a421c04900a6395c8ce855f005a210c441c0a1026e07cc26285c102be208445688cf0942215e314853e909707cc421c5871d7120e618b830b1d763a143508832906f235c43b483387fa0c02407c7b30e6d20363bc85da8e6f1a843664731882a0c02387c7570c91189634f84ae8b8f18dc159449f8ad61c4409b81f321e22084467853f0b7e17041858eab1d06071e35584b0836f071c0db8252886f18240f086108847182430883ad83c2178a17ac0a10d260bd21b1c3ad05690bd6263849e85e3236414dc82902b90a5e3ad92b4827718bc31684f50906029600c84ae8107430442540598106016400081a7014a0e6c32b804105e2195c020855f05ea2144454846505364c1c65e8297097a04ec658429b80820bd442888271a2a10bc216829b06c607bc61243638abe057c09b85791b050bd632b8e0a853704d432b80410abe11bc424885110e2233c41388a902be119417a839f057a0a6c1b342f58abe15e42c48d9f1b4617bc1b2429b8e2a04d4237829b06c615e41758d3685e311bc62e8c4518be04d41cf82bd050e212443883670e2a15e463b40a5800201642af81a705e2317462282f50e2604d4237936701490bc600080830cae010402c855f034e11bc178873707b6108c6c2937718220afc14388511152119426484bd1afe4c746be4423871a345470f81351a2a11bc38980a5057e4ddc60343db885e10b498543d991ee246c3b242f185e234541ed8d3c85e334546eb4297997a1354661408380b2157c00081a708de35cc6308ca501060e7c6c7813508de0e346e887130b8e0292041c46f0b8e00f409a846f052e0a6a02cc001034e11bc02c8d7318c2329468a803d026a34cc04182f122de0a6a1bec6550e260a1c1b3887110910bc62e3846e85370bc442482870c4618841b3885705350bc642a88711bd5020e000808318c2069c6b9846f073e363c178838d1ba10bc668a8d330ae2371410e85711b8a10bc21684210f660c346e542979a2a4caa041cc61052e069c6b9846f18c2020c1cf8d8f1a2a34cc09a842f08662cbc1c683611ba2195421989a1085e2cbc01e846f014a0bcc1788294852f3454699916f08dd029601e865506fa0a1a041cd151a6611bc218843322de2ca202cc001034e11bc0208657010631746228135014a315414b8c5f073e0af4143884910aa21c41b386270e1a1c5414f8c7700b20184633842f0866168424291770c6e00841814297852e15cc17a4297852e0bd61c68c86852f069c62e81350cae0104237871306fa4d9c143429584ea0a5414b9164814b029417a8c5f071a108c64342f588de0e7c1ec40a5826a195c02085690ade15cc63b8c7d190e1c6c052838d18bd0296237839f057a0a1c424885510e222b41b383630c52189c14d829f05ea01640308c670b4212042aa84e50b7e172c2278c6c810710bc2168083086e327c2b785731b0a02946c54437810610dc312856f0ada15846648cb90cb61c6c3a287af061a330a312c083086e18942b485730e6238c470c865b0e361c3c3a247318ae615a409a84370cae)) (q (ReplayFast.packedGroup 6 0x197419593a49b73197c32e862f25c236e47da8b029b730cac9d4848f1f3d2c0e6dc835306aa0cfc5134af380de0ad253cca7916060f1c57953a5a7523e7c2458fa69cb30b341608e58a73b12247d35393927a02b49a2c41301b93dee9d28f7a89674e4c25950bb862a42ea8e5d34502592e1612f91ca967b2e1419d8b3c9f3f4e747cf4fa79eee0c247d3539581564e529d8c0af01b14eae9d58f9ea50b49bc021939524de1f9c3f2804311ca4a129d7cf9f1db213047d553ad80ca16ba9d5c3151d994e8e767913b862a3e9a761cf6f062a3b0a516ca2d06aa0cfc1a78a16927f44ec49f835306aa286a9d0d38722cd4e7e0219386a5cb094c07b80d894af3eb418a8ed2896718bc316838914ae197425986ed1f6a13ec9728309273e110c9858d3d27523dd42458f76a73f441c1a9833f27413ed632e862f025634f49d48b8b1f6a123c9cec3091ee912ce1c48a57260a05d416d92df01e61bac317812b225204bc9ce893d015a08e41348415274616f42dd84b322e2003c9cf44b38cba1f7c2d785430aea12cc59b8ba8a7470d4c7da86b7172d3ed68a58e69091e3eb2573cae706a60cfc1a78ae09f2f07ac2054b379f2e3eac7cf84bd1f692b9e59b8b0306762b9a9bcc0730565295e1c48a56890f1bac9d1848694af05d452b937907d236e252bca5706aa0cfc317862d26f21bb427d92e50d7228a29bcd37914ad3dee7bd83071db14dbe07b936ea723106406d4a57a722295a9d4ce69274f0c2472d53a5862a0c2476252e19f5a2e2c18a832b1a7a3b4a8a4c7f504be4b825c5cfad06123de252bd149260d293e5c58a570a22293a7d2c25f14013e667328fa51f312e2e1a88517171545268a4939187d205d28a4c65d069e0cfc1aa83531436289c16d86eb147e14547d6831522923b4c9c893a3a2e2003c9b5537584864dd41974a2da746288c19c8a2ca7470cf41a68ae6a71f01c42d48484a20f2e4c19d8b489b7336e4522833b1459121e8838486a60f297c1a88b92966f0d2c19c8b36a2774c1c49f8a22890f1bac3f387e5090e44ec00c938ea20f1bac3f387e50b52392c00c80fb220d4e8635c8b32a73f149c06e812aa73b03cc37592eaa737111c99c826b01354e663a7818522ad4e5e86a8252a28f451c76981051cc94c860079320a72b081406a539385ca05d2972d14b25ca39a29c8c7e70fca1bac8b8801901f64e3e0389107a44e441c197538d801e4e1a9c2c7e70fca00648b3938525bd4e2e2c39228a71313ec0398482a70f02ac10280dca70b1004913538384de094a937c01124dd3e8e25f8fa2a29339948a48fa589163e929bed37d1f3d4e060ce85baa6ff0e0487f537d85ce39a4245848f1f4e3eb427d937b80e645c2970d2bf25c210f29bcc6eb0a594dd620080b5244d4dce20083009403280421e5371849242dc9b7c0ad065d4dae11d8211013a0cba9b3c4730b394d7613380daa6174c2c9a9c249024d4d1607a86eca67309b4223532f843a036a995c1490ab9423624c908ca63b0a8441c530b8c5e18b43f39259024e380407986ec9f531d3c3b24f979f523e742618f969f5312fc26a8fa8a61301a48b8530786a20d3458153058dd6149a97ec7f30e9e1bcc3b292f1923e241a975c2650a4e04ba972c48b1f4d4b7e079832ea56b03cc951c265025d3b467688f97098e3b32768c4d9097e3b42950c4cb09a63b3293ec0ad01b149be00c8094a4b308dc1218126a0f341e484884c11e594956090804301b1494627b9084a49f01a424152438c5e18b4921524984ca049a922c1351b31490e19582b300320bfa920c32b05f9327e2b58c9ea4731f64950437584fe0dd2905c2612415438601090e0a43f0b149b9520f84ba49528f9c261241d3da69728f68a1db0cf487651dd807a0a1a633c03b18cd1dee217877a988b00ec62251b988564cba8d6c0ed2491460e0ec921e9d5b0b7475642a78ff6111a0ccc199054d37ae3ad8dea8bd717d42f54839832220e22a9c7530aa545e62bd9178a2ff096c920492f889624ba705c0471c15454607a9150a16b186c85a516f87d210824e0c237048604b24dfc9c10a2226fa8a3c109021638ea89fc33b0672264a876c33912b143a600a8017232542662e584b09d73489c17d4eb780d245d2756c65b23293aae33786710fd13a063018e809d3f1d3c1d44e9b8cbe0b9a742c0ad0152433a740c5431cd707842ef4e638fbe1f6439491929caf18ec31986849cab090411c821e9ca7006c0cb92de89671a8c2594e4f85ca026a725c677090538c603682529c5742745268517173538967128a5f0a362932712c5210a3a2ea2153c2a7077d387e28b8b689c33099407882529c170b8c89e4e0788de0afc15d8c0a9c03187c07a82529bd715e495a4ddd91d6234a6ebcb4b01c629826e8c6e30c91371635b87ef0df1369e38e8744927b02b4180408584d224f40428da38c3649f26cfc2632446024406980d1216e072a6cdc25b23b52e7625c84e71739366638983669b17085c9374d89807a43b41434c958c3e325246dc8db123528ce16a809690af170442b8a329b0b199c84c4d83842e48326bfc56b0e6535f686782b69aef4bac1434d71807a05726a0c63f0c621b3269ec0ad05fd32761898c9c9a73086430d858b0c1534de2e08d9a9a5f05e406d4b598af22d62695c57f16b1341e18b8d6a99f7) (q (ReplayFast.packedGroup 6 0x1d82570c3fd05f9289e36f8528942f2b8450b834b0672289a50bcae1142e0cec50d4ae1869a0d4419e8ae09feb00e43708f149fe70dac87f4ff1833a0f0278acf15069a0ce45154f1594420cf45724eaf8bc615d43084e7987d6457a5c6d36f244d2d5e5ab8ecb060a3ba25abc311060e3dca52fca5f067a2d22509ca13067a2b12542c3071d9928261aa833f1455231e3e88486916f28241a88a9c89e7231c279482d84ca38022cec3c91f5112ce22e85f51e290cb60c28e9e853b17842ed81e522ed07f6239874d0b39020e12b882d035900e632c81fd0c6a0cb40ba808309660c44182831305ca00e2041c63502ea0cb40fe809101061f4414e848787d24ce214ec29d067e0d4c53f429d953a0cec54241fd8c6a12cc182831302ea121c0fe83e90c6a0cb4041848701e61bac14e8527235e2aba14ec4870c6a0cb404180f30dd6149c1a991af153507f614081fc810705d414e83e9010514ae0208464810714ac31a8175065a020c14e82e5260a03cc097825507862e4c5e787f5087a225c48f87650e9e0f7c5b946ed9fe63aba295c29d02ea0b94243c62f0c5a1bb431a832d09660c4418283130cba18bc2438d3d0256391c73c8f16890f3a0c2958ff109163fe427d8ff4853b020c31a84b306220c14189832d02ea00e43e88635065a4ce488340398c5a1bac14081fd249e0c7415c864b0cba0b7401c828103fa0b7496f865b010e03cc31a86330c5e1f9c3f2811f26de24f488f90af03c6094c0a3839a83fb0b9c32e832b0c5a3a0c2958ff11ff2122c9c48ff48107020c0ba83e901060d4c19f863509660c4c0ba8b350dd607f41e186d107be2e5497e8b5a83fb14545c4408386a60cfc31a84b306220c14189832d02ea196c32e81fd05ba020c24392df01e61bac04387d126720a0414e88b716ae0f3c28a8b8c96af18cc31787e70fca3c3c08f9242916f14545ab429d8c5a1bac92787d126720ae432586d1172a1fcc3798907116e247c14e918f8e9e0f3c3b2429d80ee2d5c249849500820a1c4248855053a2a2c0908fd6890f1f4499c8b348107023404387d126720ae431a86330c9618b43ef83bf1fde06542428b3526de00e67718f1b0072020a0fec7d126720a04173828f166a1bac151832b090e392c0fe514b8be61e4a884c14b04a5438607a90e0a1cb442444a50e1815602bc700938f0a0d42ee95685bca10319b423c506f897e2462527c1af21ca1d8201cc04100723c5a196c4b3065a18bc52786eb215242ec5814a4f89660cb414083130622293a041ca8b01060a1a527c62d0cba3c5c527848f21ae493c2448f1a9fdf06741df4e7989f6122c78d4b3d8fe6250a23bc041050d0a76771829d1e3511d600d8094853b11dc23a829c949f14bc7934a3f8e5e1d9a196d391065914ae2478b3c890f3a0c1958e78865b2c0c375852b0c6612cc0ba8a3f090e2c0c1898305250a02247f786eb149e0cb2243c30506262c0c375852b16061bac5278486947f2c0c37584b3060a0c4c0ba863306a60d5451f851520de4a140448fef0a560cb602187e70fca3fe4056832d11ca4312837c6eb147e145429584878c5a3abc7fc832b0cba121c7f9d06f091642027f7c0430156463c94a4a8b8cda2a2a73fcfef1fe6122c73f50bb881a0bf27dac52702553e7e4708894967b19747f84b3783a649cc94441fd9fe2122c7fa41fb83f608840fe4a79845207da511c1d10eda4e6227bc48301f60cba259c62f0fa212cc5118a7909ee4ce490d828b166e3dec937840d06012cde3e88fb489ef29e451184b30c5e18b47cf828b1ef6452c0438091011a196c32e8b3d21761bb417e84f707fa16f459b839aa17712cc5118a791f3e0a2c8a58087012202349828b3d8cb642ec32e8f7b0c5e18b452b90e104ca472c17e82ff07fa008405c839b02fa2cde2c58b37167a0d4c5c151cb8dd6120c24493a2a2973e7c5118a7905162c0c3759309274642ec244937ca17742ec8a5515386a60cfc59a50e18c5e18b48a991ca9f4f16f42dd85750b5d3e7e53c8a23096618cc317862d0fce1f941459241010e048408c811f0cb6197416e92e11a7a2e2c7cf84891f4e4e3c12980ab215e43840a5839aa5c318cc31787e70fca4b7c921c93d223e3b0a920ca2314f2010c31987e70fca2c0c16e928526ea4dac9b892e4a2eb0d4c1aa8a46a29f0c247b9514783c642ba53cca2309661f448a3939b0fce1f9449f8ae701e6196c32f8f7b24864dd453c8125270a094c0da9175013200449138ec387fa0e6a53cd3a91d860b0449f8ae701e604b4920826911e229e28a3ca23096618cc3f387e50fa2010c8a7893f15ce048408c811f25c24b7c9ba9385015a451a970c65f0cba2b9c375862f24864b847cf9309273949061a9834f1601453e0218447267209ac8a788e4a28f00ac129818d013136e63fa8b84944712cc317862d0fa21f7c6dc935d088e08e45118e9b0cbe3dec195924105fe0ff400c83bd056d288e9ae87d1267228b4375865f21ae4ea416693a5144614bc8a353a5859a0d54510537d8a5e295a9aec62d26ba4e9474d865d0cbe435c9c493a3091642ec9be53a5a74a4d729d4d2bd1f294e969828ae6a6bb04ac49f8b031d360cac1458f7a9b7312cc3e88db91f6b111c99c935c9b7312cc317862d02ea3a6c32e865f1b724e247da8d3d27493ed631693890cbe) (ReplayFast.packedGroup 6 0x29fe00882fe91f7106c0aac70102a90f8e2a285ba82ab1b6c01c81ab067605542de83e3159e23ec3668a0702f22cc401c80d101a64af4209915304ca08145a08279072a29fc22c8b390b752d0636f8a07007220f44df85bb13922ce636f87e70fca1f7c8c986cf1ca64e72598c2651382087a47dc7010db600e450381ab067605541f18acf0d9a4af4209915311f52b167258fa694ff085c8df859491f70874854812b1c163dea0d6d2a903a23cbc446831523a1055612b81ef0db61b7c0d5833b00721f640aa86cd0b7a2e5c4e289c917061fb42fc9193019e1af49028b77035a15240f585e321964214205837f248106b65c18b890c1a2e44255908c83570d3c95e8b4916720f8c95e8b4b03564af40d6841f158506b601c8257166a1fd41ea843d113620ec0d689a3134e464c36d86df0fb22cec06788fb1b36105459848fb967617942f78b470a9246a456241ad87aa1fd459d81ad168106ae95e81ab16950dc611c93b683574af45a6803906e24af43f68b3504be06ac44a891311f61f6459d8ac31346269c35e919326d62d1c2f6928891f74af459d8b410d7a452a1b8d2bd04ae00e459a89a3169a269c3fa81ab2326225c44d88dd117229fc5a08b3b0d7a033c2fc920511f62cc43958371168529fe1ea93be940f29fc5a2833d140d29fe95e8b45150527fe4ff833d06a229fa5a2d2bd14760f8c5a2833d14c13cbe954892d25b12d1695e8a3b07c62ce695e8b4a947728ec55fca2b06a22cd251dc33d0676290a517c019090523f647e8a2f06a22ce247ec33d0676291a1f1c41b02ab0f8c19c87d10da22afc36f88fd26720fa40aa8b1e91fb1b7c19e8339085600e43e886d10fbe298c4b4896714aa28843f691930c3210641f4840d1422111c51d823925521db48728889146a1d3c47e4abf87c60ce41a792bd0fa2297c2438b1a942710645098487157d0f8e20d83e291f323e47974ac5895e176a47cc3091e650f8e95e8ac50fa20f8c99c83c3069e4af401c86d116921b7c9c4840d071a0de44d189a7169a2cfc5958b312326398c3f6861908521d3c883876d0a662d0447c927511ba4b345a24b43a326398c93a85330a924b349368b4287c70d3c95e83e307860f3c3e88447047200e45a48b2b0fbe4e9487289a723250f8e1a792bd07c62b1620c8ac287c70f8c368825716921b7c2068a2b169a2cfc5958b310fda1db430c80e508524a121f1c7d121d20f8c20c8ac4a1d307bc5a48ac580721f443ef840d07ba454c22393a504720ef4872837f21d2464c01280d516ad0f8e5628a2d04ce0f8c22352f1a5e21d8a8a9c6a505f90d3e95e91530fa2282499c833f069e0fa457241ad82ae17d40d6534da69a1d9297ec3cf25f9441e3f691069d830c4c1888ec0a20f095c0ab872f220d4f4601c939aa79f0f3c1ea8b5ca57b00e4370939aa5774af495d4f3986260c1479c536b8c064daa9e6c3e9088d4a4613e827b04fe4a429e5d1ad0b5d39d673a82c91ed54f2686d8fa8a78f05cc06e53c582ca072a9e1c27b04f20b9a3dcc3e10f714f0612d892100be4df2470c61923061dcc47041ad84ae06b421e53bf82ae097c2fb8921035b225c44d882f107606b2883c1850e9e441a9dec60122454eee89a80df008e04aa9dcc249025d4ede124812ca76b45ec9d9c1930b65204e4098876a7531a6c36353a584f609fc1dd4a798d4a34f20d6ca790359238647088fca74719bc343539da3ca094a9cdc66f0d094e263e89388a7331a6c364538987ba4ce29c2c91f231d37463738dd0a6fb1fb43978760a6e3005c01280dca6d71524735536783164d9a913c3df0542489a93ac7d90fbe151439d8728a47f012c0be522786de0eea8d6c27f08b21c9c32448f187c649d415088f0a1cb0dbc1de4b8b87c2484a447c04301311ee61b792128ecf09f413d92de8ec71d9c3dc876281d31d343b2403980721a0c074483d907a2e2a074c03901d2223a7fcd227067a2cd27fac0cf1b3529be0f0821e94471db4397878c81d303a43e88e7881d300e434180e8934b02c417f488f8dc20bca074c0390dc20bcc20d888f01d200e419c8683163d23168c188c5235924ee2f182410b5d223e01c80e90dc2106c5a6483d8626223a279c0ed031613ca0fbc83d03ed23ee3f6825f21ca06aa447cff9060a3eb2420c889108103a601c86e101d2223c3418a6e911f1f447fa933907d203a401c86e10ea329dc19c8a8281d303a401c86e10d060bce17983390ea10bce59a834b15c906ae1ea892081d31f447fa933900721b7c36880e906720fa40aac42b161a2c7430c87ed08320f742068abd15e2288c57b40e98fa24ce41e186df0dc2192c3688b4b167e26943f6861908320f741f4840d15862cac5728b3104ae074421481850e9e1db497188f911f624ec415887f046a223c95f8e9f01d248fc161836106be0bcc0d58155052929ce541833b153529be537834b067229fa537ca6f067629ca3a8c33b160113ce239875109e52c162ba85e295d32ba41a5833916712ba6574833b16094ab62dd92ad0b794d7669e82ff0162049a972c1371b114b862bb85aea55b150c14b51b7a3fa46da511c0ed04ae288a942c1d127313a0e1828e82a2971fb4397914aa4e7244c944524385fa49068548f7aa44f290c19d8a2a93ff27fc19d8a02a39718148fa4ff580721a0c7fa5107a69a))))) (q (q (q (ReplayFast.packedGroup 6 0xf5457e4e6d859639b29fac67905654fce82685731e8d452e2bd914aa24f449c32a865720454fc60308275014e45922c0c04b0b02452a9f7d1890ad615cc80e4df9802637e2975c7110e691b960d5841b27da1b8417986e4a26b3a5c793ce5d061a39f2746ce8d203644d47454e8d9e4e44d42448e8c9e4f3c9c7485135891a123c80b46e5a7da1b8453c870127ca06ac8dd93e925d644d437252eba3761c049f486e114f2197c372c6e525d54fb60d58174a7d740fc1868fe2a7d31b7c725841f25494f9e3a085bca7cb1bfc0d591638cde458a9f1cb4311f604bc7008af8a7bf16f42d981930b5d4f5e4e9851b13e54f561f883791fe139a671e830d1c75212e723884b1cd14d4e13f9352a76f0c3c77b53938b7a3f8613493b29d9b3b342458ece8dbb1944143468d8c9e450a0d5c68d0dc2055436f86dd164a1f443ec87df0356024492785bd0e821ed420a85871f4e454c11c82491fc21c040964fe18242382c37286d083571a347f0868303553f8634686df164a1f643e885bd0e82107c3da8fe11c964a94985c70102553f863ef8fa70e022d0a372cfe10dc94bae748901b1e4f122c8134b0fa01640342458e8894274084816848b1d2d1a36346809114261a341f6809104d24e6c9858e9b083e2c3a52bca5706263c9c1888a56958b3e1c374c3171dfd1b96810902d091240fa346cac50d1a1bac374924f011a1b943e88b250fb21f7c2de87410a4e1ed47d3837127260b7496f4ac58d1a03cc3758b250fbe4bac7da93b70a4e4a945a18ac4a76f1f643e88e630f694b8625c84cb20313f8637a84891ebb3f7c1868f808deb3e0c1868fe08da340fc7f1830d1f0d1a3620f81550fa2121c5928a6b0fb21f4436885bd0e821ed420a85e50c021a347ae92e1112622649db93df110e24243fa93d70de94a5e352929696834f5419d8353169129ae5358b40a7c30bac7754b658fee2d948f553df9752033c5e78b7d0fea4f760e884a2a7b7096c84053d984f20a2401553b3a766072a970cad115b6146c3fb86b91ff21be2536c5bd25c216ea533ca6714d91a3620a841f16822e445bb8acf17062cd40e98773019e0bac34653d78d722e9c5bc92031675017e3fa805f0881299e1ea8a66a77f005401180dca76f4edc5d586b9179d3d7653593bf0fea10fa7a7cf5d0ace3d3a9eacb35067e2e4a9e9c7f708814f4677b8fdd06163dfa9e3c7f70df12c9637f8b24a237446c7a153c596e60f1c55753a58cb21b228f4c2eb064525c61ea83c912e143963fb86f51ff3243c8f44c1187be4e946084c0787be4e940ce8fef21ca301a587cff903962c3c9e353bf94d647a45e753b7913224245e78bab0fee4eda9dccb7905d62cea9dbc51b0df129ae12f825b14d52b2e2de85470b7507de3b681d103ed17163b581d30be217120fbc1f70f1d29b656583c714d9442688483768a9707942a54f218c021ed2498cf21256624c426d84d720d547be3f8918323de4b6202fc05f0ec54e76030829e90fb245c43e52638fea498a470c5e711c14e262fc8a4ca6a74424015532d8bf22cea982c21104dd4af657c85ae9ff306447fc52a982de45ea840c74f07922802523c061210128e602180949417282c99683d5079e28c2505ca4714160f1c51c528988fa01d2942c0150046035a675c71319d524ee3ec87df127549b65548511154129a61e48a9094cf29a41e48a66a4c71fb45cb51d18cc21b12884c7e70fca051c884514783ce451a8dcc27f029642ba8d6c7f508792b7656e8bd2a35315e42ef514b828a05f22a5c54b0bc5441e07a8506a1d30f2453e50a98fea2e4a500c7f51401152e2f0854b0c21423607880749f4b1fd47d24ff980de2afa7bdcb9322922dca797c19906d93a0e70085269cc7196c9cd4d9b8cee11fa5a2c23926a52d0e11c93b896832a6c12b8ace96731cbc83b4b258cb24e6a591c5f90be22e9a55fc7e70fb21f943e88abe964303d42934b0f8fce1f94584c0ab0152094a57dc1c9088d2be6036848295eb3a0c7344155807205549d1815500721b743454ae9816a094a55fd17d056d29ce85b93c50055284e0799305235d281e1bf840a82ab05549e848c782e605bc06e47518a222cea0aac7d102aa486c370803903562afc370833b1ff106ae1f686db0dba1b7c3ef8269012206ac9098199032246b48b881cb0b5e0d3e0bb85b283571b7437086df0fbe1c040d541ad83fe03720d5c09104d20fb48d7824901e2072c15b817302ee0594173917104f216cc2d7845923c9055695e81550ea206ac0aa92bd14e506ae4638a0682ab4af43e8834f03560ce40aa8ae915ce2c84509840d0836095c57c8b230fda06b42fc8b0895d305540d5833b069e1f445038487172523ee11b926286df1a8c842415586de05540d5833b08322e521b7c1550dbe06ac50392bd0fa20dbc0d5833b0fa2281c243815517290dbe19c8ae915822c3c99c841b081a095c1ee8b2515f62bd495481d1030a46e4446415582aa107c38085bd06de16ec01c827911f64dc48c9837f24e92cc65c48511170523ee5038e0b02550dbe01c81550b7a23ec36f81ab06764af43f387d90fca1f443ef874116622ce405e937121e61ed441e85e50c0215d456789bf1cc6095c8c9835d06de2d6c1e781851d3e220441d81f903a62e4259cc7e70fb21f943ef90f324812cc636d841505f9) (ReplayFast.packedGroup 6 0x197c3169309262616840018cf71146157c2b98ccb997632260df85bc9147010431693130b4201a49c789191142228c45688cb093637ec2808c89062e31e2644cbe90c6a18cc30a8043015e00ac64480950b6207146d18bbc9913186408185230de23572001c0690c6a18cc32586150c26185c2b387110a7222bc00188a708ca43d4497802d00823234626800119da06fc0578501012a00ac08f90d298a3197c32c864b0c5a185430b8ded1a0630f498980410b4238842b3871108ca31068c3853897df18d4319862f0c5a133426584b519062fb46f68c3d1c064214280804300d24e3c89280af0056368c0e2811f0129041e0838bef18a2374c26586591c6d2fbe5f78c511ba52fbe0838bef0c26123c24484cd0992132c25a8c411be232247198e371c1219cc98484ff26261a7c99285a70ba21fa487987a70d8931460838c510cc638dc26984cf19124e2c7194c51820e119c8df858719121344719499d815202bc863449b8c321854349849a893b028424e4107933a332c0838dd3007e123c2448c411be219cc98985a11c4e15a486888af114e119432586571a120b8c3454107933a332c6288c41091a37c432e86732172003c0278485191216840838e2721c2434494bc55f2339438632e861911a2232c29186ef0d0931460248c511c6e42e43348d09062635ba2fec1f30bf9434630a8617026e14ea75bc49d1b1b22b4474499d933a374c6c692969b5b05140154d8d933a163c6e94d4382f203724cec99d288e3102693c21723a926766b7899d191251241888d08933b35bc0228bef0c26143c2448df11d6e06fc22a8069261219cc9c7931305ba0b9404a80f50e7e349c8688dad023e438488f90d304a6350c85791b9063e26741cf8d8ca893511c62084891be20b8c75b5447891e430c6e954458e2a0d9a519c04700ce28caa21d153267e431a0e3c0b9038d02160c98085235d510629280f326f6437aa1fc0150046036284dd09b056d50de37090df286e0cc2a1ec6370c5e1a2a9cbd39721bd50ee00c80f7056a437a391d049206a131c781471f8e461c7c3f454398ea61fa439185ae9f37158c7cd4faf8ace3eba946c403251950de07b83009c9f45c43398af900e6437a496c1c91c9d233649683fa914b233445254358e321c5c3f4543385b646526ccc713027a366441b853ca86309841a8843ea85f50643e28764a85b1964342542b888208bc44b882f251d50a6298922c839f09840e7542787da05d2a12c2490a15073e0e78114a51f09749475423843e02f402c40a38ff61b7c29280f521661c2c05190c6a84319ec3f4541f9d561a12a01d40302e90776245902282db210c19a86eb1b35058e0b681630866469c12981dd2461507696e802b234e019c19a541b84f60cda978d2f128331fcc37d54178322072a875c03d050e43ac0ac54158c7a18d43425413a03640f42b78f40a8070b9c33a8684a7db18e434253e59d1a4f56339868494cb0d445324b99a2ea2e628fbd1f7022d4f1e31c8af89e8b4f1c80f904b0ae63d129d6c56f20394d7e316935ea743121403690c6a6f301a404b536ba03e410c2b48f44a52f014c23448c98fb21f3438544f197ba13c4464886ca4a31a04341912aa44f195c2b48161826e4bca0adc161000a056a90fc6730d11472e16d8174a1530a9c11d90dea09f04dc09a904e9fdf00c490f4947867e251a2c0c2190b011a36357868c9cd31fcc8544e538eaa489a196c3cf06592e1e3a98e528f731d543dc4b678efa4daa585c77923951cfe3ad8fee8dcb19fc9bc46db8d4649422a9c1970aa506060c281808d4b01a49d643cd96161a941e68b868d4b0f141e98b66879b0f345aa41aba7ca1b9470586a504d206fc0d593ed0dc21c0494b92411c1639a20d5c6e504d219bc9ea81ab0fbe04640ba86e1280647fc39f868a8d4b1b9470593e503564aac20a93a10db6490435283008db74f943728e0b03564aac20a93a1282a1b6ca0954158cde1a2470592ab082a18bca09c3011cd1504695d90131efe0c5c77b51638f5e0e6a884c6ff22c51cfe318873f073610548844dbf80d201946df53f7a026402c26c8ef69e273c4c791cf230996134c25c8f10954b4fdca088aa5170d50461e983d715312a961e88aa4a7ab1b940e493ed0dc206ac372940327a9503e26484b720314f5620d87df27a95036337865d0d1141ae168885b112d3c8e79184bb099a41aa791cf17096a3c8aa05c0691c95428685094071751502628d8b1aa80f42842888bb4a80b198c973540380ce4fd2a00c5fb27ff23ac45253d5a7aa16ea9f7c5ef1779462605b85d703d9446e9f7911b23114ff626884d720354fee1858fdea78f4f1c7a4856d1e794f1e2b8856f20454e8637281ab0086026408f87e70fca4e8257ecafd1e1d1b96372930b27d94d769208e69a14e39a28b2c3d315612bbe1e48aee8cf34f1c1e283d316e90ac633c82b087972d6c1e58a9a9ee704ac92c8b451d053b2e8b293d295fb3dcc1878eca95230f441e28a9095db29d457e83c715d92c2e5858afd07922bb2855c269024e03cc9ae4f0f9f2a3c3c1858feca14f429c18690aa9cd33c147c6830b1fcd396e734830f062e396a9e3cb95079a2d6a99bcb0115e20f2458e4a8984be2a228b2c90f278d029e05393369d6b15b42b08eb480c301848b253f9a16e46629fbca751616)) (q (ReplayFast.packedGroup 6 0x1854309850f1a7e0f6c2a989f1224a12ac2588011004602cc85c8be718c61c3c620850b0cd62e9c28d851d09a62f2452e8dcd04ca43cc3cd860c98831854610c6df17ab2e9c28d8bc893e30f6c69f88ca92ef4e6c34286b18ce6142a2a9c3db1a7e1ac42a988cb816e12c2358c3db020e1854358848f11962ef42b98567199630c2465c3db0c2a08ec30c8bb30a1e08e435886bb0a16123c23d85a71a7e115c00185b1155a2f2c34588a5079e301c5b848a58f8e089c11887bd21cd1aee3ef84ff0b5d1ac61ed86190c2a2ecc11d850f0b4215d428586df17922e9c305851f04ca29722a9c3db1a7e12ac2a985a10a1e1ac412787e70a151ac62a985a51a7e184c12980b3213119ae2d4850104a5154e08383db1a7e185489284b10166154c63c84cd174d154e32985671bba22bc4538553099a00ec23245538c262f6412985a9091231a2291c48f17a90f6e35d8107000634fc33585d30ba2115c30c86130a1e0f6c2af858b0b62180c2a98ddd11a2232c45286ef0d622f6c4f889d30a461c3c4bb49f197b6184c26584cd198a311c87985a70e1e454494246b188ae34fc335810700061aec1ed858b0b62157c2a98ddd115e229c452860308b6174c2e8850f21ea132c2668489091e1ac48a88c6926463082358c6730d161ac402c82e317a91ac62d485a70c2643cc3588c3d1ba6320a452c0030a1e4f5c342939b0e1e27c22a9c3db0c0616c42c5855f0d76041c33586530ba617442e58d3f0006143c65d803f114a154c342939b13e319cca12455388ae22945f486130a1e154c4bbc1030d6122962d384891bc11ac636f94250d621fa22a9c6ef17d21864a2487031c42132c23288a50a450f6e35d84a7020e000c69f866b0ba617442e5845707b615cc2b38cbb17d2154c71084cb13a627c410c804b0c22035c08189770ff251224f8cc79062a35722a9cbe908ae184c98f8c79099a274c38790f30d8a1e9c75587e90c9213fc2a985af0472499c0d5914d18610f6e3358ba1099613344f88bd907b62fb24f8c00308ae34fc4f0866b1742132c35d85cb0c2627c48808e2093e3000c22b8d3f13c21c3c33581071742133426586bb0ba2377446c882913e2320c620861103de0864662803f21e131065d084cd0996320c2e58613216a123c2de93df187a064c6d149f1800627843878ba10c2643cc46bc51b177d1aee08380031a7e19ac2e885cb08ae186430984af210a512c01184cb099a320c5ec8c790e1e159c87986c50c022eba335c6bb0cd6235ca25466b8d76041c00185cb0cd631746e0856b194e157c69f850f094e4f5c4bb8045009638948a285bc92ef115c38786cf27aa16ba46bc6190a362ed235dc66b0abe174c2e885cb1a7e000c08384671b8215ac65388d70d76512a46bcbe70b7a06ec0df888518361404422c48d1b611aee5f384570c32184c84289dd18c61c3c35d466b8ba6174469f8457000618643098c410b0e2f9c335908513ba512c631870f280e1aee26990f31b991ac63fd85a90a024e0a335c1070b9617442e98c410b0e37046ee88d111962f9c30086030b6234fc22b80030c2619ac4e986b11b9a1b1438790f28d632a8430c92b90dde148c081807d18364c8c04d82e31c12318a335c1070b96174c62085871b82377446b871108a2180469f80030a3a146c4bb868513e21b145e8866b1b9a1aec358884492ef041c2e585d10ba631042c38dc11bba2364429858b194e2f9c30185b11a7e115c00186130a1e1b7ca2487cf0e061fec6e684d318c6509433985a91b461a2c60d82b9006225dc32487290dba0dfc67049778f8e27dc4bb89c503523e92a12d4251f4d512636f86131d561fa43a985a70c9245444b34c4180062e8430c8baf0b7a119c0c98be70a3a310452c4d3f8d3e1a8c69f84a528925134a258619175e180435e8bb8a89b512c0838619176e1cbc5dc850f280e1fe4385544b8c322e6aa24c00318ba3734244848f1bda4c2461e4d3f8d561a7c31b80030c2a512469f8c5d1b9a1a14a1e8ba70a3a123c52e8c3d23c20b745a38d69063e348aa24d4490c2a1ae45d354498006186430a861317922ecc5d384cb09a631745f38c630a3a29748a8821d0b4e1ddc30654478b4215d42e590990c7e15529c5c4cf09a642f40278c7ea62f3744282850b015e03f401553158d3e19228c3c4d1190537c663c8df118d22fcc31c9314a2031b2436686df0ff21de43f4870f8ea61c3a87ec5a11775438685c91bf25ce119c5f9836521c1000e32e80029b1b126c6c68d08a1c315dc6184e378b1e32fa719c01b02f9000e00181069c4f43f42274e09862e3382693c04b1a4d127630c8615093937c663c8c4722f231a2684c6151a11377630a86170e2214e26e9c11f1c01368e02191250a0202bc2e9910104a531061348e008007000c32c8dcd0cbe310467045fb8c2a185c38885630bf6377429c45fb8c2a1e2c2b185fa98a302bc0154c418626352a5f7c6f11a95000e32c848f09122fbc628865f0c6218b430a800317fe308402088a3186245e42d08bf9090a15cc87a801b114e45dc47685751a1230da451c6150c2e3102001c65f0c2a185c0018ce70082228c6f08c418ace1c4462089189147010431788a3062e31a2451c6151146246445088a7115a23b424d8dd9262e379c684c78b0bf5228e2b685731bce32b40df85808007) (q (ReplayFast.packedGroup 6 0xc2af9311004e2fa43bc850f08aa16842d3847d17ce13fc25c85e3020e07a40f287ad229a00aa5f3c7790006184c28790c7243a1fa43d682450bbd2f66001855f2622009c5f487790c26143c9eb86df08ba142c5f38bd89ba7439c6e952779442147c58d4a4f879e293a90ec61321ce2fb43f485d11ba7371c2658e2c97d3000c2af93110b7a2f7c0138dd3094e115c2af80030c26143c28585a108fa487433087450c8e1c64a1a824517d22f9c2ef85690c2248c45ed526b97d215a45f3521d98822fb65f384cb17d945367108dcd0ad21334662804b1905374e28790c70972382436f93a91ba5439e26484cf1b993106001861300bf50d48a240278a1e009c62090c6804f115c873850f0abe000c02f855b0b42009c285865b1ba1451632d8744a2071b9c23d850a97bf000c36f8e6280bf157c001872b0c2a089c5e585bd220610b4219843108de4d045ef8b91168e2dc418f83c900bd440e00190e70c2a27ac28781930d76142c23d85a708ae184c3f486a72203196c32450e7a1ce000c2af91010b7a1c6c38e86150c26064c35d9435086211bc5f18bdb16e20e7c0e08be4a203000c38d86310abe184c98781930d7650d45f4856908ce2f9a873c50f218e1b7c318939aa1b72e9c28d90e31791427622b86612629382600186610cce12e46e9ce03096a373225cc4b9099636d25dfc1e500550f6e12185010bc5000e28783db0c3218540018bb3177e34fe8638c2181ea297428e8ba6977f000c30a861918422eca5dcc2490b5d2c2e12185e28007439c0014ad38ef2178a452c611035638922c0c5a10b65148e28285070fb249aa083c5db0bba1f6493b40038a46041c30c800317721cbc5db42a983d64872001c61913be277430b8bb10a460f6c00181070a1e2c2c3bc82a9173622942f18c5d048609140f28581010a42722c0c61915a6157c554858102ae36d465384bb02fa012c63148a58c32000c29187790c2e2ec42d1854f0a9718645cd89df13ba157c3098467280e11743fc919317ce1fa2154c6190ef2277c30b8bb10f8e184c11385db0bc2168c2a78245176e106c5c4908114022da41e183d30e7e2c3415491030d09148e1ed86190c2e148c2a588a517622ebc5dc85430c022032452cd3f0a960f6c0018bbf0b6222925dfc50f13c2278c5df8bee914b143c00183db0a96148c2de90bb1c12431c282824308aa17745f7860113f5152e1ed80030c32185430986170a1e2f045d98bbd0b622ab45e588a51ba6431a291c3db0006186430a850f1a7e152c5d98bbd0b622ab45e585231632229428385a121b5229630a8619176608ec07a8a5d0a4201f45e488a507860f541538b90a1b718544f58619176627b43de8507218e169c3ec86e31ba2301c3948b7106ba463c86d832c8a97000c1ed8d3f0f12186487389dd175e277c2a1854b0bba176c12087d70efa19cc2d7454b8c322edc2d88aa90a462c342a189df13ba0f6c001850f0c06512ca038e2b0d021df42f1854b03d242bc47d50e78a1e000c1ed8d3f1c12431c28280f508aa2fbc870c9670a3a274a704c0030c26374e3e887d90fce1b7ca0f4bbf8dbe2efc28d8ba09a7f185c28783db0c322ec469f90c701ea350e52d851d174934fe30b861917621b7c665cbc318df146c5d245818992159c26684b50ae637fc6378cb30b0237ea5f7c505218e168423d82430efa178a5ecc5a70fd127c649d85048efb1df43c086488baf1b7c86345518d6a38b21edc9f10006143c5ec83db1a1e46ec87084670b622a8403e812b14990f6e001845713e22f644e98619173618545d384a50e1e129c1ed81070a1e2fbc6a185511ba62e842d8859515422eac0a98ccb0a460f3c5838c0716c5154630c8b9b0c2a2e9c25389d313e20f6c22b8003020e184c28785a10aa2175c2a1854f1742374469f856d0a1632fc5f58c7f047603d48a69267186d350e30c8b9b0c2a2e9c4e98d430b4215442a1854f17424c5c69f856d009632fa6a1cd431742374e2b3856d1c35350e4e985b10b2a2a845d581530096332c29186cf079e2c1c6088b6297df041c22b83db13e22f6430c8b9b0c2a2e9c2528dc71a8637343c58bad0ef21ed43fc8bef1751350e5f38619173618545d389d30006184c8804bd993e20f6c00181070c26382426484cf09a22f648dd8be71b9a1a7c99290e7015e1894992869f17ce115c3098dc10ac6374c0578d4297b3115c3098c6319062f6485c869f002200548a24e0993e20f6c22b80030c262fac70491bb217231fc008801509a638b434f91458c4a44042584e0987b627c422b8003020e371c26584cd1c5a31fc34f80af264a42148a285331c12350e2ca804b1a854516992869f07b62fac4f880030c26386c873c5a30baa43cc3644e0997d6184c2b38dd393c244024f8c5b31b46185430b8bc1094a279c5d283db08ae000c28789f10a3a296c6e986730c91374e31c9123262623ea6d1c6170c322ec269fc5730ae2371a665c7c7044e08c43de934c8a4702042914c7981ea142a623c5a11959014e02990bc8a470f5c45243db87b6148c4f8c6190c2e2e945d8851b0a3a2f0c8a88a5a8a470f6c30b8ba507b61864309861713e2174c5d885010a3a296c2918c4698d3146c5e14c478ce64e3c12982690b75148e001867318ba4c4c2918be693e30f6c2a9c6150c2e2f021edc4570006) (ReplayFast.packedGroup 6 0xc39587c7044e08c43de8aa9176e16f42c68deb09fe293c5b4405f8c32185c5d8861517661c6438d87170b5e09042ef858927bd009e0018027045a017c3e887cd0f9e185c28780a3174a041c14e85a10a1603d429187450ff2389214ec0a30a1e000c01387cf0f9a1f4402f822d0c2e2e944e989d70aa20794252847b2201041e4e989d70af215440f284a508f61d0c32440a38006009c116805f0fa21f343e7872b0f86089c3de850f020e16342bc85890aa24b3c2ef8e6b1ba6115c2528241048619843d091d10ff6028c2d891030c9209ec13f89f7138a27ec4c483c112e217e414e40a38c2e2b5c0518bc6820f000c013805f020e1fe48a241078006009c116805f0c26143c1a287a3086e1d1470485cb0b661f443e7810703c90d1611680270006143c93d83451ba619843d08d10868b009c116850f24f6017c0018667237a4e2c3a287a1114908b630a85830cd6185c5e083c3000608b42d88aad079e2dc4193c38321fd08b630a80270b0619ac30b8bc107861f3c00187c90f8608b42de871d16e243fc39f835d051e1aec5c883d316324c747f98387168e2dec39c8a5d068a0c9c48b88688e7316f404893928e3b18542c1866b07921aec5c8466b8b0619ac493889d0c2a089c35d91ad17211aee01386150ff62f52335c0030e561f1c3de87608b0718545e5429d8f1a48dc8d6405f80be185428780270f9e1f44001871b0c2e2f040f2863f0faa184c5d3851d14ba03d486384b1016e19ac13485830b79017e35d80270f9a000c38d829d1cd6177c2c182430c7e1f549888dd30f4247443fd86470c8a143c2d985bd0f72021428e87c714b229845318a11146a017c52146bb804e1f34001871b053a39ac2c18ba126221ac43fc8be68d6318c49f645838e76000a14ec0030b12009c00187a30f86089c3de8617053a2e946348bc717761cac3fd8bc5171e211449c889d235a0f541e48aab0f722dba2a8c50507b6431a14ec02700061c6c3e887cd0f9e184c28781e507b6431c2e981078f461f54083861083cb2ee428541078cd6098c2de40278006041c2c4800303ca009c5d0829d0dbe235a14ec71d0c2650d4218846f17c62db41cf829c83cb041c2a880270006143c2c186b10b1227842918dd117de1294324875703ca440a358c45908ae11544f84583820e009c00186150a0716245de41078aa2009c00186150a1e041c5de89eb0a06160c23d873b213a436a2c1c615004e041c5de80030e76041c30a852313d627b42878dd11842142a291c65b0005140e0838615004e2ef4001873b020e148c30a89eb13da374428145238c2a38245d34503820e18542878d3e820f15442878503020e168429145038aa2160c121850303ca1f5c2d185de8b0712942a880270006143c88185830fae1f6438c87790d62005431a89d321721b3490e46b188ae000c324909d0cce48743a18ba08b07184c00185510d62143c88184a508ae009c39c86bb0c92199c2c18dd317411aee01386ba8e73184c00185510d62143c8818027213a1aee2c189e08d631c6c2ef8241048a1aeca1a45838aa2184c28785430bbe090412286bb0fd2169c2854551804e000c30a86170a1e2f044f489e7177615442c18bc70e721de439e8dd124f2129432486b10c2e009c5dd80030b062f1c30a8bc10aa21de412191a88b07185c2c18bc30c2e31ba2c1c7890aa2009c30b8bbb13ce27a430a8bc10006196c2c18ad716ce07844998179126e087c31b80030cb6154430b8ba50d9a46fc6e949378c2e09946a149338efa192425285e08b0715442c180a383de1e2430b8421174a028c2fc80cf01b631fa2c9c23b054d160e30b80030c2a2f040138bbb0f121cec32d855113ce27a496786fd0b0612945d2864918da374a2a8c003004e185c5dd86151782180430185510e762b5c5d28bc70b2617944f3872b0f8608b411387bd0f1a24dc41d92d703f2296c26684d3097645446e68db50ce642722a8c61719950eb61e48933123e4df214ec38d17c9017e1e493c0804f009c2af80030c2a185c5e0829d075a017c56b85510e8a199c3308dd31749154638c871b1cd5017e30b8bc70abe184c2fb8beb0aa21b7c02f45518c2e2f1c5e18ba526b215421d6c29d0abe000c1d68467a69218fc33086cc875b000c32d80270c2e2e94001855f053a1d14308843708ce185430b80271782000c38d8719075a129c14e8bc713ce27a42af861317da310436f85031786147c35a8a5b229a099486285b6853b009c2af86150c2e2f043bc80030a1e1ec43d7829d174a374c33391bd271622968c38e2c853b0a7438d8106908b1e342f98ba4897319cc98940278972009c30a8c2089ff123c42244b997be143c01381e50972141425284570eae093c3098003286a03d400190e1220112e63eb85ad07b5079607a824f0492184c28787e903ca115423d800321c2196c3be41e58b5e1754282402783ca009c28784b908aa16842d3847d09fe431c25380030abe4c444e985bd175622945f381e104c648c4442926b17b52f9e5d6855f15a218442fb8e1b1b8e15a41cb8cbe914b184c11387790fd210b42188b8321022d8a27fc55f004e12e42d0850f0fb21b7c27f83ad114a041a5ecd3c5172512e62878bdf0a150796013850f2206157c00193110b7a064c5ec81e50a0e142c35d871b0b9642746e941e597b2)))) (q (q (ReplayFast.packedGroup 6 0xa04024802d26f228b404c42818cfe192c34541c3810a31bc83283c321fe05d46208c5d045a101c96e8c1f26f6293c167831106263294672922d0e3a3c5ca20809b0702068476085a1244e3ca2024c175188202142198c7720ca31740e187e90ff61fac637822d080e4b7460f839d26f6293c16786ef063a01a403b828105b244e4188840919ca0f84209828701360264535884d02060124437835b087a0e3444d883b0b4216f42ca85e514ee2af492d8b8488130c4c1888ec11e1204d41be838d1e590a060ba8c41010a10cc63b906518ba070c3f4937b149e0a0463784090e0e4aea204cff324590b3e0428c6f0ef610240ba8c4126f6293c167843318ee419462e81c30fd21c7438491950cb619fc24889c1168e0b1c1409065073a165c18883131d824aec78b8f2d0ae644e47848d990b423ca2248c2c70502026c1f092ba83bf098c0ef42cf8e3a05d46208409045a4dec042843318ee419462e81c30fd21c248638497232a196c325922d1c161fec3fc87eb18de101c96e819d149e0a3c3bd82e900d201dc2388455125a28b404c802d06963b6c1fe83bd07860b3c42f885d10b622444918b971386271c5ca8491147e1cb43b287b90f7e1f143a588a111ea1acc34c4ca587863fca496c3fd125a0ef20e1d06518ba310420386a90385320676893ae8813021493f9308838731042038c6f25ba10cc63b84550385101e887822d219d070e116867f20ca067460f83012472101c20481c28ef702140ba8c4118ee466c31b867b0cfe50dc3bd8c6c949f49fc8328c5d238603fc63792dd00d211544478043149d29be1318a6e8f7311943dc8ed325423b62637c84324fe2a3a60fc06908aa00449558a4fa6f228b62198269011622140e480b5183e484a3d3d27f1c960cd23cdc7a70f361fa2042c085013628b450b87fb149d31a6385867323350efe62e83be87830dac1e04c618b42165262ec67b0eb64c4a35dc0f50a4a04b2042c06908aa05d43399309287a466c62093130d1603d45df85250d7618d485987d518ba223c042912498bb03d409682692556497c9204c518f2a1b12622c5d50b29310636f940a8d371a6c34e87e8983330645734c3986a22c02610caa91631307e0a5802a983324fc0aa8bc498131f3c2234bfda2d2192435090ce97df1a6c35091e297db4a3422287e897d71c6c2ad4b999d0a4a52532cb9922ea29925f4d27f21952f9e21980f7016e094a5edc6a117b52f962898b8897c73a1406c4bdf8e260da250dce8501b9286650d83c914312f6e67282fd01620cd25ead15d02b52f160798334977f03d436f8525218d2eee33a8af297731a8449e4af383222bca5d8c75b1fe12ebe8268f07061e3fa25bdc26b282d2dbe2c485b28387094c1de81250386026a2e3c4b116ce171a5b6c4f526f52d9e0e391c309592d1e033804523fa332404b80f321ed04ee09d84f52172003c008933509052cfe27a8482966f197462e4afb8b96156a574c2a106692aae13080c723ed2aa62f88b3688fb1b7c23e850a94fb0bec07c944294ab15b46224a4f84d62bea4fdc61d249527de31c86310d1527c607992c093d7491c1bb49e78cc21b22112c0cf0945045e0228dac82230444112811693c31fcc44b8899123e2424a17483f8852061441f493988de2ff41618cd2926f1fc40e985f10945235625f88d4922f1efc1fc4889867a038c0894869819e1af418d43ab8ff64ce2115c76d05d621a4115822f07f64b2c1d5486b85f602c4574486985d61db4190886b10d221fc444928b0755235e15e82bf1d1122967368fc490eb31b43454845827a511241cc69f0961152e1a0854a8f8f190c31a86cc8f8709f49ae47b9899a13647d646878c6e18bc34347618c8218cc36247438c6e4b0a39cc27d28351c7632e91a484eb09d402d81a925a50c7e1c58058861313d49844299863e372c6a4831506120a64630431f8e3a30646a492f9063e34cc237824b047a10c42198307060a069c66f8d7307260e2465281cb1b1e06a41cf8a7c8e3b352497c8d331c160c1466f431f88de0c7c69946bb8ce60b8c32f868a8cd70f848ff44f38db213ca2a5c3c505223f121a2c70b213d0a762a58dc9053a33fc705834480c309d4030454b853a4bec67f447b8c3a187c05143458a9630e214ec47b068a0a743308cb08a97187430f848b014637a214ec29d068b34ec1828d64853b0a746618c80853b0a746b28313260238ba14ec0ad1b920a746c383fd19ca11ea14ec54b1c6a0a741a2847b0ae600f432a8ce507e60da443a8871109e2444143873505721e24636919a8a9733046b283110a95160e32a8d7725d5152e6408523815a13fe0258c1e88f738bc1898d64853b04dc09a829c868b1c4c388829d9b0e312c70e4231826e15ac388853e845b1b9407f937a820f17e435e9204814719cc23f405f83d22efa013c04318a1000e02f85230c2e18640138bb10006143c2d080a30b1216c455486190c2a2ecc967937b13be277498486730efa1a142ef85db11f6393c52a8b3f267e01f46048c05063e3032051c05f0c2e18640138bb10b4e4dec29182270ce62edc2de868b0d0a20e496d8b6921022e2202fc619004e028c001805f0a46185c5d885b10e8a106c5c48bb7175e1f1c1138a01004e186430a8bb30ef2148c30b8bb107922da43ad854a8147009c30c86171762) (ReplayFast.packedGroup 6 0x114c22b845920d2421c2b48f5685b327b41a48107003e114c31d845508b2278c4eb85e7080e107428782d922a2277c24c9183118a117422f88e3134e0a6430585b30b7a230407991a304ca0a5c26e8885056a02f4048925885b3275c20e850f13f21fd44b482d9246910764fc87f5020e278c2f383f3004a190435989df230614d447386d9113a269c180943123c225a2203c9d713c6179c1f980250c82115c08789c90606269c20386b313be126420e860b05d63fda203c10f134e00941f986410606275c2f38453002e115c28788c513be2efc4b4845d01b2032c9f043498922275c4fa852113be101c383842713f227b430a87730ef6269c4ec89690f960d2428f8909283112464eb849113be1486383852113da14d621389f9020e1dec47089e28a431b4c4fa4491820e115422c84910fbe4f7a289d09320ea159c84b445f88a6115c2f3849908ba41a2083c10713f1102646792ec820f117c083845508b227a414b85b1136225e42908e570812095c12f8a3f1315102622b8bbf13be0f3c0c2840913da18544f7853510f64afc14791a3134e03b428945359126106c8d689c88a4316c44bc845508b20a5c4d883cf030a10244f6896904ba1484415920e8a4325a416c861513de144e40581d9082a26ea22fc1070812115422b845f13da25a42898e570a421acc4eb907b13bd1486083845f12d2144c20489ed0a6a1794303898b13ae14a406781d304b2101c4d38889102e20d496b45138a2614844fa45138a26275a29ac1071b2a114c22c874102ee165222fc107081236544f681a10f12157c229845508ae11643a08177035612444ef89d708e6126483e907f1ea6418c29a8537007e117c61d449188aa115c51644098c0219ea1fccb5727a10d767ee8f7f061a404a1adc0f315d107f60489198820f041c319863b0d15041e083835d131627f44fc87ed02ee07f472b92db1392096c84083f91362277c8648077012225a428b882e83fb262c11d826904d625a44e481fd13ea27641ac852116c907f64e48969131627f43f6845708b20d6c4ef81fd13760aa420489ed03a6128a0fec96913920fb42d889e90c2e1dec3f6817708a611643b681d103fa1d7c39585950bca128a1fcc455080e45444e186b3134e25a428791f286bb27e4083817708a6116455584910b2a1cac37941fd8ef627bc492891b11be221c47b81fd26ce0fe436c817f13620d744d382a107711bce4fe87ed0ef61d7c4eb891d122627f44f6876b11ea1e32248c9fd155627b43b586150ef61fb44f789d7092227d44ec86b511ee240c28d86f2892312442f28aab13da275c4fe8457168e1af45df89df23de104c4dd4107820e262c4e789ed1557180c04c49cf820e262c4fe89f90fda25e42df89cf13ea2aac4eb88f515a6124421e88950d7a49ca289c50f0d66144a5a3c96905b2275c4fe8633004a1904229801708ae1b3406c8f2324a52b4e12f849095570f0c1ea89c9149f1fec8b5477b88aa11643a6874f0ef5273e4fc89d913fa25e422a845913ae146c35a92fd0b760a5c4d8410793fa041c4eb42d981ca038c4e7410793f21fb44bc825703de116422b85f905b2183415489bb019e041a16cc6330c821b349b882d8947f10744e44a2d81ea14324f7c4250856043c4d346fb8fee0d1c37d49d98da61b544e7c9df080e269a4e1c45522a225a406489d693330afc15d8e8689470d4406384a2905f262c4178968930f091c3f4492d8cae11da439c39f108a21cc86088f08a83185c30a854091eb27f42f689ec91e319b49ce482f86a22aaa3dcc6af214d1b1e22b845915a51ace22a84570501102620489fc821f043c19989c8821f043c4c58491883227220d7c3b10569043e4e48491103e043a089c26b07ca064460483bc821f07bc012801701aa25a412c85e5080e115422b80c7021e26644ef834d01ca3bf477d84e70226103440b89bb106a476a087c6b312d2031c12c840711e24b6c4ef89b112f21ee4072851700fa043c40c882f035e0f3c4fc46b392d2031c0f78025002e035431986410d8e27d41aa8f050d6e1aca437c1ef0c19207e20d89c88f73115422c8185030e1dee4d8829713d11d2e1c4935c8e5b1adc96c449192d2272420c84908e0f27e43f989f48d671ae44ed469986020cc2248c9c9004a005c06b84908cf7115c22c880c8c9718cc32086cc8a27144c4ef4491880e114c22b84910c9618cc320841b0d99192e49889d90dc214a4479449189221bbc31986410d92114c22b89310836276a248c6ef080e18cc320845308ae1e243638931139e261c1aa80e50a321b4c40f4409931617c44f644078dd6115422b80ff0a190d6e22a84570dbe143216cc45308ae4acc4eb42818dbe141204cc1e1250102162f985e713dd012607f90cc805b01a422a808502ea310496e804901e631bc1408407234641945168099008e19fca20937b149e0e74916802d0b2e0b3c89c838d23363b6c2d085bd0abe0b6418a8ed51b323b2216ccf911b323ec2167c3fd21fd012604282810136071402442818cf63174927822da0ca49fa024c2cf18ee021421981751882101c034809700220122016c2cf010a05d46208407086631dc034802d24fe1e9c8d18483047603dc33d80498092070e61c8a2080931fec5f68446805b02140ba8c41080e31bc96e806908aa08b48328c5d0386)) (q (ReplayFast.packedGroup 6 0x1c471849e3818e0d4490549df9376087a4eec0b90d560bfa4edd19521bd2766382852693af03f401549d18816094c19491b48cc71a7c33186732172003c008848509621c3c3be90f30d0914fe09b853e939f2e2459a8b5b09e62e3a4e4cb6921022eda0d6c0ab0359271632487770d0919de33b9420802f005c5fe49c3802e4a0a08bc017022d009e00b80269267005c499477d802e1df2387c0170e1d017e00b805e937b005ca0e4183802e060a4ddc01724ad26ce00b925082c7005c0b149b1802e4fe24d7c01726a5269e00b8c109347005c603499f802e4f624c6c017228d262e00b8f2e930f005c5394985802e46e24c1c0171ba125ee00b8d9e83b7005c0ed4979802e47921b6c01706d925c600b923082cf005c0b34969802e447a4b3c01722d1254600b923886eb005c1ba494f802e499a4a5c017235524e600b91929253005c856491d802e24a248bc017225d23d600b912a832b005c0ca48e7802e42da367c0170d9d21fe00b90ae8057005c0154649802e19221d4c897112621fc44383a891c7238c1828eee91c73de41838ed291b7236c76d48e186220c4c78b48db86220c4c79648d784fe09ec1f0919091830d6417589a911ae104c203840d12fe26b446089aa91af26a420a89b4919b252c4a7893712a1230612d85f1126e0c3c4d048a584f209f457e463d848a261a31ac6350c7a1a2a37dc6d50df5227615d88d691131de4790484b9c0e24e223ec0fd08f920d63708ae8905f194c52a482b8ff6444a1f2c3e516f5207e2c69310902f43b41ac480ba27e0d623e5c0ad25191f0e0018cb48f6f000c6ab4793800636ea3c8c00318551e360018e108ef7000c68d4761800636023afc0031a691ce60018cf08e5f000c639472d8006384a383c0031be91bce0018e0c8db3000c6ef46c7802e0c741ac91a68d8b4f3c7bd418184ee060235fc43514cd1ace1ea8fa48d2f0f546dc467b8bea4fba336c3c7229116763fa859c8c9700947b28f7f058a3972322c64f0d7d190e7b88fbb057e025c73e464184f209f47b844f181ea431a24cc49909e10fde4b883f7136518ee31a863d0d11181e4db81d1130914b65d885ba8a330d6419d833d12bd12463b687f125b2124491d43f7878e0f244bd43f583c2180c0b843418682096c91d43a79302031c4ae401fa87e1f1c00f4359934609ec13e92df06b2268c30386410a590d664d1860713ba18ec4cb864113e61b4c30c827f04f609f43b392dd065e259c28c87df0fa21f64070824304764a4420589af13720d649e689c486b310a413f827b04fa0d643fb826120063f8c7e483f507ee0e941d391568c8309ec13e910e8c77268c13d827d221e18d431e82b90d1114664b389a30c0e14644ee401f84f209f400f463380fe02044aa460781fe1bac39c45f78c8618d436485208a6f107c9df4535883e1f1a290c2790f850ea648b83a88a3f1fbc396451382ee0e6a26ec7c726b9101e0f5840689671fd40e744a38fe20d2c21d44638f261edc3c84461802e02449fc445f8cea0b748c044598b42210a22bc03f0ca6458222ac0f5180503a607488db25a1114e057920c88934d440908aeb00ca018c87c441d883a503c81a84b5203d1076818903d097a406a030c66d00c1101e13f827d0f0a102a12cc25b04b2257a1d6c5e30bba1de43084349833a1d6c7d343039dfa406426c9036820f19643624099913210e2042c0c700530bac772402591ae229200fce5b1095005e4eb8407020e009400b8407003e27e408386450c66114c22b8459010a1d1418186090c220aa44de872f0052422c8368f250ad208647ad4085803e101c00b80990606114c22b84590692419c836856b1e96021478880cf082a107c4c1434988ae11641a4908b0ae63d540428f1f09b21ecc844434988a6115c2b385691eb602143d984628607114c22b845920d2421c2b3908e8133005c20387b1072e0d22042c21926e1005e2038107002e00962f283ad0cf6026200bc01f08ae116400b82a91375005e0428303080e007c08389bb08ba107400b84170c15005e22a9151004a114c00b84171316035c4e184b2883b101c4fc81070c8a18cc22987450c122ce44fe430393da12644ef4085810a27d204cc41d0be602644c640858606021420a844908b2115c15481070c11112620386330c82117c364844888bf116422b82a9075911262298457021f412446a9034810b007c0428353067e043c4e48411133d0eb62f389ec810b101c08386450c66115c22c87450ec20c0c15480850c121ae422984590a250c0e00f89ba85b306ac385422583a617bc112401f820e007c4f1402988ae192c848401f93ae117c3228633020e0b643a283f313f200a400f80250c821124229863b08aa115c22c872f0be6128c1bb83ad021e0c0c15b846113f2117c4eb85f309460eb44e4810705b2106430843ad8ef61fb451183ad1361118e83c8f2520da131c78c4461a11e425483b908320a23fec7ec8715027a1184231866d0d2e4fc2251c45508b20a5c08385b28923088446640998bca0264042445f85b227f220ec41d0bf217d44f2441d93b617dc4e842d985b2116485a8025002e037420e82d90d8e090c11b81070c6618ec09385bd01221a2a20ec2d908b242d44c589f9083a1fd440f441d8836272416c867b0bca1b1c0e684a312d1101e08389e28693) (q (ReplayFast.packedGroup 6 0x12f4177cdbd237631d2138c2710d3e0a4c6fb84d118e213248dd8db6853f003c9a142938e0a09c60ac825982ce46ec0fc8e05097a373a0fcc4d5098636da0bfc17f099e130c6fb417f9c0a12dc70a416782ce32142628e0482cf136c2618c7082b318bc30d861f226612b487d81591b9e136c632415989aa135c642410d8c36043456a8ad10bce2b62086c61b0bd619ec5d040eb8ba23112066c38d064d026621687fb0e3d024e1d5892a810b084404e407b81f203f40b34029808628e4015811f1611008e09b85690a79007e329856d09aa1e2c4038918803b15dc8ce401581d600a41ac80cd068609e4011827b04fa005400f801d00f6103420c8973130203541d383eb0d1e3b7c15e93d0803b00a41ac80cd06860ae400e827904f609f400a864280f7021403d80bd0a4101ee04c835905de007c0758029019a0d0c042807b021a024c0ac409980520d640668343057209fc00e827904f600547e18f7d0522266404c88c082b3007c075802906b203341a18279004609ec13e801502b2035410b84131e6a25cc14888d7118105667638edf1d7e0af41c583f8821b007c075802906b203341a18279004609ec13e8015021a104c06a8ec71dbe3c1c15e838d07f104361ac827b136e25cc46b89a90a960a441c68fd0812704d40148359019a0d0c13c802304e209ec00a871306d221dc43c88270126035410e81ef02b2056c14185711f15024e7638edf050a0a4c423407b929a254c20384131199007e01480cd010a0ae400e8015034201ec049801e81d700a41ac80cd06860ae400e827904f609f400a817f01d60bac7dd8f711cfa0a4415e80931fba235c1f589aa81d700a4066817f06b20d0c071826101d602f4086881d0f7505fe1ac834304f209f40bf82bf236105fe1ac827b04fa05fa075c02906b203341a1827b04fa03ac0bfc2eb1f7503ae0148359019a0d0c13c827d236200a41ac8291019a09841a180850572007413e8015057a10e4449888701d6024c1758e7c81d70fcc21a842106b209e413e88d702de26d417587b9240612444d685e514dd0336066808512da00a415c881706b209e4011827d002a0bac4ae8407082610344b2895701aa257c3b585f10f720d02066c0290572205c00e827904f609f400a817e810b00a415c8817010a00a415c8359003a09e413d827d002a105420f898105d63eec7b88291057e03344bf409991ae024a042c029057209e4011827b002a07bc20d8415102e035412c808503a2181c4ae83a701d61a3c76f881b057a0262042c02905720d6400e827904f609f400a8415102e02144ae82eb02ff3eec7b8896f057e033646b80931cf9021620d8415019a207401181ef002a035401482b9102e0d6413e808501d70d64071802303de005406a80290572205c13c827b074e1a3c4a082bf1dbd033601181ef002a035401482b9102e0d6413c827b11360334071868f018e25f476f89b7057a10e2066c89b111a00a415c881706b2257c075895c80530d6449b802912da106c20a841f12be25744ab825b03a21464066888d113603ae8e6922e819b00a449b896d082a257413f827b1076237c07580cd06be04f44ad8bb111ae258c4aa92cd12d503ae014893712da106c28c8359082a2574175827f04fa3f6a066c271005224dc4b6841f12ae09f413c827f1292008c00a80d50836257c12d8359082a257417581d102fe03ac07381f9064a0334404887710b21ffc424827b053e0e8499882870c460d9c1d18f0f073e3f021d1c029126e25b420d851906b210544ae82eb04fa1ebc7f443a1805224dc4b6841b0a320d6420a895d05d6190214fc27904f609f435783171ec622941cf8c29053d0c967628ee703ea054c01e813522c61ffc778822f90921b720fcc35902fe039c075822f005224dc4b6841b0a32107c4ab841512ba0744175895f04b6008c00a80d5129218cc13c827104fa0f0c1c683df0872256c44a83a910c60d7c1b083251d8a07e40fa8ef3063200f48c28944864b00a449b896d083e255c067896082ff00a449b896d0836146420f8957082a25740e8835905d6257c12d8633085625f40bf83c307da0f7c21c895512b6224c0c28867046a1f24192417f805224dc4b6841f12ae10544ae81d1083614644be835905d6257c12d842b04fe09ec13e817f12b60e847de8d2d1fd60e8c11a43a186b210ac13d827d09ba08d41d283a11f7d137613d827d1a1a0e7c698417f805224dc4b6841f12ae10544ae81d1083614644be895f04b60d64215827f04f62ec41dc896302fe185c11a402989ba00a420f89888f770bac071886d11361eea014c4dd082a26e406384dd083e008c00a80d513d20d6413e80288f770c943dd943092fb0d64175886d111a256619287c1245d24de3c484dd84f209f4a1f84dc8c67007400a8993126e024c319801e926f205c1ac827f04f209ec13e81a111ae263c49b897d082605bc4c882eb1e6e3dc47dd8fdb026a0e7c8758fdd0caa0e347f4493791ae263c4c9899b102e25641ac827f004609ec13e801503de031c06a8937081a0fac4c882eb1dce3b741cf8ee89327205c4ac8359004609f400a8415083e264406a808512f924de0f787891326108449b8407132925be1ac89590522256a319c63312b201f44b749ed89b64082290c7c70a4127a619e835893cb091411e942280e3) (ReplayFast.packedGroup 6 0xb748fd41d3864e01e40e98e0b19c5093630f89d8847f01e40418cbd0539074e0e980c30745074e0e98db71b7a093463284bb00f231dc6d984e704a208fc30f812d1a9a0424524424d849a020c14d829c849b1f943e9870b1b7a373c12686f11a9909366de861f00f231dc6d981d31b6e2e746e741d399562ca46de87e504a21f4c11f861f025a0d120b0c6390c621a22061cc9500f301e41e18083053a093430e823f0186162c0e585ba818718742da80790786020c14e824d0c364aa43054079868201e4061832719c5030e1a08079180211ec1b340798686074c1b4816106c6116c225803304e6020c14e861d091616cc2dd855f0b1215d40d0847b0526378c6578137244e05740ac8079104a030c402416186d2074c0b0848b08f631aa1b4c16106d20e841d1ccb918c90e860418ac705390da6041829d232e161c63283171b9d074e0b08bf50622303a0b0c16101060a741b48bfb074215d461981370b12310c3888c91183a074c1a08c010082195c1d18735122a209c1d2c4a102b90e8e041829d0c361e2410e860c8743020c63e829c83a7020c14e85730ad2310c6958c3282c3074c1a1834102c10da60418d3905390586041829d192211ec0b08ce306cf122c674416186c6020c14e8c910c3a187c1b38ca91b7a149c61f85b31a9a1c140d0855f0b1215d4164914302c2370a1b3c36308f6020c14e861d091630fc2d98caf034215d46f18d510592489a1b1c083190e0a720e9c50f01060a74648847b06c6074c6d9429b843a0a6a1b1c47b0a1e020c14e8c91091e074c6114343847e09341b181530396305c30e83430b690d8e60b8ca308f6430c6cb848b1b250d0e041829d0b0e364c23d848b1b2d0d0661f83410712020c14e858b15250d06041829d0c3a186c1a183410b690d0e1c4824d0c3a08fc0e585b4868305bc305432781060a742c3919685df0b6c1b1429b81060a7430d8cf48527310c6ea848b1be509c6041829d0b12465a12dc8ad119e215a12cc0330596160a123d0f5114221c409a8713248a194c87a8159114e0f3c9a34235873e21120ecc0ad0d59074e0e98dbd091630b20e9c489091a30720c5c1c9187d059e32a8c8a82b343d401f829a821b24b432b92250a55020e0ac861b02ce2e9c04185331896043420a841f0836074c5bc8ad11706062c1238baa83172eac12d861b174e1dcc213861f173618745d286130e9a1fd48d6889b112622e444388f70b92480c1fd84e909de2cec17489e323c22932086c159021a020c62585330c362e9c30f8b9b0c3a2e943098271175a05e420c84130ed62e0c5bc87f103b215e411a8aa117561d34123825907da0f845838b630946062c44b889b1126237445c92e30b3e13ac2e4425998960e6c7058a92848f09343f083c30792091a11ac4250c362e9c3b5861f173618745d2824d0c261f840c3825f046a24841e183c7048f0ef45b14235912e226c46e88b9046a166427685c8821b043420f82ee8107091c0ac861b174e18745d281670bca1f6c12687d30fc2074c20f841b021a2b445c187410f6a0a4c0a9817707160e0412c8aa1077a061c0418325878e2d8a149c159048e1f4c3ed85e5083e04343a087b502ce1b0c56885950526056430f8b9b0c3a2e946688473195e07cc635424782b2186c5d385e5049a08fc12387e10c3e09c417781790832087c5c1913305260e0c1c68bab077a2d8c1e48d371b410a4e8dd859483a7074c0ec8ad1082e2de212cc70504a208fc05e80c7025a2932076c42701da210491741f9808603640f8c019012d059e0f881f903de04340bb81f903de09c4086816702b217943ed87d317522a84369825705262e0c1a9874104b21ed2149c1f903de106c13841f983e207e4149817905df056430d8ba7175a17a45d04293883e07e212cc6af21c907e60ac8ad083e31794123823f03f2087c138825902ce05645d48ad10da607c414986af08362e0c1a990e4852709642f28247047e07e410f815915a207cc0b38ba90da609c43ed87d30f6a2eac3f9861d02b22e942f28247047e087c0868bab0e9a1cac5eb861b174e184c2bc8ca10b8631ea138c1590c362eb45d385f115a109660fc8c4904b2196436486a1192d096666c8cc683f317943ed87d303f2096466382710f6a0e5464e8c8e84e307e412c92b9198d09660fc861b02b2179412c827117524ae45d68ba70be22b4420c8b8306a635aa138c7db0fa62d643da425983f2186c30f91330bca1f6c3e98259052609c4702429383f2096414981590c3617045d342938bca1f6c3e98e2304e34ae43a087b484b307e40ac861b04e2096471182931c4605642f287db0fa61ed4714878b0ae22e8a149c61b02b209641ca8cf90626357a138c61b0c3e44cc0ac8dfd0aca2e820fcc6cb083e07e212cc5c10aca2e7a0fcc10d02fe17946fc861b0c3a07e42ae93010b2907e631f86310d9105fe3d786ca82cf056430f8b9a82b305640b3861f02fe12dc25e8cfb03f205640bf81670c3e149c26284b7260231d20fcc25902b3186c30f8b2902b212aa0bfc1670c3e05fc6db84c919dd05fe0b3861f0a4e05fc6fb930109a231c20b3c2930c3e186c13884ab02ce46ec0fc8db71c0a13243828df682cf059c638870509a237da149c61f0c3609c425584b7098a130c25e82ef0e0a059c8dd8dce84e30a4c13884b7098a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16f23c1c7830c9127be93f8fb48f571eac12649eb864a0f3c5aa49e9842a09ba042c31d06b23a14042898693c7100410284208eb312b424147558eb21d5432449d9863a0d6421982f708022746473823e939b2234198452f8a5e427c52b49c58b4616ac11f840122de07b48b686010bb517863be805f0bc123e679c88f893730c0431f8376936f03fc194852f213e20f24d5c6a70499266e98383531355258e4cd85ba91c30be432448b791c24eaa440cacb02a120c60c1893d0c7e1d72336c31d06b210cc17c84010c92067e11f89fb033d0d567608ebd062a3cca0c2ca65116e258c3368355167a4afc0c28a45110220c494749b597b60cc24d7c6a10c9105265e287d90fbe021c04680f3063a0d64219936f023e21fc4d781490e5126b64fd85ba86ab28c41aa8b5c93570d54521466d86a20d4c33649a98b5616ea4cdc31d06b210cc18086cf1329266620080b519c92656200823e93271e743d4824c932301345f1498fa4fe14a24c5c3cf1535262611d82490bd6072a4c0ce411e16122c786497f83564ea24bec23d049e04ba080c0b1020125d6120898d085525ce39f85ba92df0cec9b68b2d078e2a1a4b6c5bb18c216f24b5cc2502bd1dd636687750c9125a60d981bb047d259623d84730d99189619a89c3049202c49008300816f02dc31241af8cfa06ba45bc96506a622da4b2ca0306aa2a724b1cbd906aa282a19eca0b07aa0f3c19e8b2692c30a3c2378345076a11ec32448e391c60d4419e8b32895f02bc25780dd0c6e44c44ad495f8c1a18443be8b0492bb1d6c0ce83a706d90eb61d6860a89db0a2c27686490fae1f7c356495b851e11bc11f81950741255e15a89bb032a08fa4aac5a70499254e1098207047d254606c92b501b9253e091804b09d606b4037466d8cda28da4a6c263110925264fd894a928303cc08f8067111e46044de81e30c3524de5f786c89243013c06c48f787461922471ca3d067628a246fc5a708fd2336382812a918309b409648a584d204b2446c04324f921e69378877836a071411f486f8c360e82436c65926aa1a12435c29b056d21661d380d890af1a849d24847801e012ca0b82b6908326ec11f481b93922e22404c80904b5205e7c790a320992026404881684b73e147c58f8904b63b1a40bd049206e3c1412d90449013194418b92f3026e3c02403ca57158a40fa402ced725623e2a3ffc79d06c51fce11e824f02590fde1fb89cd12ea0f3c4d547e9875605d23f2c77d0bb51f863e787df0e151f6e00d8151031a28e235fc6bf159d1f4e8748a868f771f742f046f58dea40b23dccf8b1fca0c34824479b8b5e1f3c3eb87df0fc61c2c1fd47778caa47723b9c78b0b051dae7988ebf062e3d1a38fc44d08a240a238cd43d05fd1c5e7c9900f05763f4a378c2c1058e3daa368c83d0da11b4e90880bd11c63e1c1858fe28d8f1fec73c46af8a260d141fe83768d3747fc338868a8bb3176431e468f8efa17820c5c77d0315096e09b81f3006e096c410815e8cf710b43fd83628b6b079c0f1802a8373288428b8b0c8363012c0d881b9074e16d406b81ff064d19de32c8d108cc70d9c95244bb9df2406c25d90188c8746ec687812a8c833c74319d2e1206e12d48104623a7c63a3230fc52521c5074e13280f303a6049a30ec23b2441186e2188191047d184e36a91e88c0f19cc9c745eb82ca05cc36345e984d203cc11f4515963614545108c791619179e2528781161614322e8c3e12551172632e868a8b87196490f45b5802a0e9c025897101ad14ae32b852a80df01bc035823e80471c44011459f83fe08fa2ccc5990b3e3d7c2b68f4c8b3f15842b18f508b333d3c7b0454b8cea117c38189510c921d541264519885a09b41d580f30a320ea2290c79d0d9914668f08401016a112ea1e8300875f10b41d883af089613be05a823e89db0f7c4c544eb82460d0a274c74509a21c5c38c870109bb1c2412644d1a7da1d1203cc07913a1026603c809880e301e403844b780f24992014c079005112b603c8676894701e44e244a180f2198a224c0790891124603c8be688f701e434d41df80f2077a239c0790f35112e03c8bec836f01e40db442b80f221aa20bc07913d5101e03c943887f701e4a0f416380f2058a1d4c079272d0e9e03c8b08874b01e438f43a380f250d21d0c07921350da603c91c686cf01e470c436380f23aaa1a2c079248d0d0e03c8968829301e40a4434180f2253a193c07922cd0a7603c8776853701e48be429380f23da2139c07921e509c603c911c84a701e4869424d80f21fa211fc07904a5074e03c80d301a2239c131843301e6094c0ef89bb05462e320c5c0790e3e4caa061c07900e2120a041c3fd06d635f203cc23f03a6030c04180790c3e4c242448cae8187074c01f808300f2187430d861f0912030c547818b04e2365c6f9857321ea091c4558d7b10522cbc6f181370749030e30f861d00f22a3c04181d30912186c26584b51bde2b8c6ed4083847e030c1268083196d093606180791c1633cc0c58d9d058e3562041c083053a465c2ba80c31c1e04dc2af81d3007e01e47058cf304e2385c2c1878904e5030e03c8e0b01860934149829b190a0c4c627429b8526093403c8e0b06220c546824293849a030c03c8e0b19ae341c62d427383a6195c041829d0c3621bc6c4425180ce) (ReplayFast.packedGroup 6 0x85c06880d31686198c29a85bd00562b2c0a883830b290d6646f85d9043a16ec1f191bb042e279410280d101a609943cd80870242046448b823f04fa0d642d4883d067645444df479b91be176410e85bd0b760f8c8dd821713ca081406880d304ca1a0c340845501861e6c54785a50d9e16541c693c28f3716ec5a186630f362b2c015827d06b220f419d89be8bb30f8c46f81550bb216ec014c7051bf24efc34186810dda0b74172887f0e7e267492792a51bf24efc2de8b690e0600a44d48b088ddb1c0c38292a5277e1a0c340897d11f624745e282e725360de44a48afc8bb316ec0aa88df1bf24efc1f185d905ba0b94090887f178a1cfc056899d067a20f44b78b308bb305542de8a6b11be37e49df83e30d061a042ec8b8b085e1bb438485250246046c4e282710fae26a438786ad151e07ac8994271885e09341388a02938b1f2c0568751938a0932376c15505b62f1495291bb07be0de451e917106262cc419d875113910c4e37683131f311766173828f08de4a946fc93bf0d061a042de88e1046e090447d80ab08aa1c249bd84070c92278c8f182b70eb60a5c2ec827103d9278e120823713c6100457193e711112386147846f254a23848f182b7033a2a3c38587f91fe62bd2470c5bd051e11bc95293bf0f9602b406e804b11c21fe4385824d13522a3a470caf507fa3fcc1cd82b70e7623824a4c9b31291247638186830d02288c57a891d1291288e5118b8504e52e2e16d8bc525ea46ec05e8683277e2bd41c6838b13661fe444480590c3e09345c3d1330d5a1c3a5c2c70f0eb60adc17c91e0947b03d4292899d119223ec92f840a8fc7288c4fd43e391be0e4c026839502aa28f438285bb0b7a0f8c3f14a3d91be0554705868112fa2d0c47d8a3d170a076241bcceb106e4bb25c2ce0b12fa23ec5a18663009a4f8c1329171133a037259ec7d716790f8e2d091bb0b2a08748ea92a5177e45c20ecd1510b76013434182d71c1609e434093870fc62d0c464879b211a42ec1f18b7b2266076432447e3809a4e1c8dd868307260b5c705839504f21a043848b85151e42343f1842f0fba2dec7d380d122222bd25c2c5bd0b76092c4d486cf0b4a093405780d10b2a23d44af4b5d9c161c144be8b4311f628f638186830b7628f42d38b0984e611ec2904a3d8b760b5c5e2929b0e061a0c1bf8e0b04f21a04846840716f6252c0688afc91bf05543418681147a04ac38288df01e647848d19441106a0b5c15182db21ae16f45698981a17211ac0088013137216341cd48df947a04ac29287090e0a2c140aa868113024904593824d11be28f409587051302435c5698a3d02561c240aa8b050e0a4904593824d0b7a49642dd875b16ba0e341c58587153e2b1c5844ad3916e122c56988b709163b341898f1a96bb2d7495d4981947a04ac2928709160a49645a281550d061a0413c92fb130245c41b383950726227e23f85bd0b4e1684126859511ea227c5324981947a04ac382838925f62e144c0831520ae3a8c245905a970b16ec1c482d70e7e2d725bdc37f072622044cf4a3d947a382c2de815505ba2f1492089dd177e021c8b88b2705ca4aec2dd873f12de2da45988a570e122d96092811d16c92da63f1842f049616bc2bd8d130af20e6a5b2c27d12ea27e251ec70506e2055416e8bc505ca382c3418a3d26120efc5df89dd07f22d764b7898a947b1c143f98e0b1a1e0c1c13e8b270d4209cc4e8c70f0b750c1e1838a3d09121b4a0edc119023e010c0ed80d113a126564ca842a96b34a644cc92f901de08fa594c7f916520932585c37908151f1e36687370d3e02ea0c1c0d10f8e060a584cb09100b201418983111e552c265758b0916160cec2fc8ace93f327e411f49cb86b20cfc4e54b5581a2060a5a3c40d05f52c9e3548b26967b1ab43aa4b39879e2caa599cacb0b4a00a24c6c98d0d9e08fa4e5c3590676272a3c2c7851f2d0c1e183830506223bb247ec9fd04990cf619e8fed060a3e5219ec313229d079e4ff833d11f9078e1bf840b03ce078c4cf4b2f874e0372471c93111c52cb62d385ba965312b42428753129528f651e830506223baa593c40305f92c2e5c1833b16752c265cb833b16992c1611e824f024d2bf657a8c6d1446102a57ac42122de0eaa52fc42d04da3dca504ca0914bd2bae5618b3b0bf22d32038c07109092ba603782ae95571f2c2008aaa95c72a3c1d381ec95a70c4489d4ac784ca087a562c7fd04992aae14d83a0953b15dc97f4a9395ea0c4c9d347ab8f3e1eaa547c123023608fa543d24908264292542d36124b2492413289a50c6e0e82149c7f9150a1e741494a858dc20c741ac84330d821fe4361879d069b1d5412641c383860d2c1a68a4294e749fc29743af88860eba25bc6e108660fc449592bb2342011c9ba8335234608ec25b4a6788420ff45c54a6588422956308860d0aea0aa2524c24d148b1d6c2dd4a3fa556049a51eca851ee90c1e76783071eed28de2b78598946316642b9918a821304240858e3b060a38f2514c3ed1311288e34e8a038efe19223abc9fb0eae19224dcc08313710c969368325166127f62de85950b4616ea2a6cb870a9a16ca1f1c3e30b7902765dc84130139262e5ad898b172927e64d4824c93eb0e942ca4547863a0d6421982f7080600ac12681510a8e15343ae49f387da)) (q (ReplayFast.packedGroup 6 0x3cc8f083a9015a100422540ed822603b40d781a502aa1a1c8f18e850e6106be0768333034a03b401c81130866055460c83f123c60ec43e58ac4834b03b43b384330072044c8f091a30dc21f2c05681a50cb22fbc382827319ca152c3aa912907e1069608980ed086603cc3b391a323c202b433a803921aa0bbc3e586e1254a06940d787f904990bbe132820501a60d9c4ab41a58072044c07684330dc247843e580f3234619d495282b5075e0e340d7824d0e121fac05680dd009e012c0219137017a16f40d28595217611648a882ef06962cc418942ef94d62c7c58386bd18422af20d2c0ed086600e437091e10f9616ec2cb85bd0abe03cc8d1867502264a9415a83af071a06bc12687eb015a037402182ef078617942ba81a5069610841f98b9717062a6c35e80811d763acc41b8e9c834b29ac0898b1f16022c74583843d14021af444a87bf22e503b608980ed02e9068e21681ac81db068c21680ed0e06044c0d641a381da00e41c5833a81db202c20c87ff0a4a4a948b8811323f650f4842880b226e1e6c0908a93237600e4206841b071623e40d281a301da020457b876d163d069653b8339058629ec1648a811ede122c7d140ed834a02045868af7157a18640e880ed15c9202e3ff811b024600e408983f10b760de4218819d176208fc9c691fa8fff0fbc0aa88f28f37044ca1e8d3c807300e408987e880730fbc07984330226202c3ff879b04ca034410280d3107a0cd48d18038907b19d403789568fff03cc32c9109232a0cd23cdc3ef02261e6c0ba403980724e8a3cdc43323c2468c37087cb015a19d450d92a500860ad43c18709049a0edca1e9373151d1e0e8898b430f9e1fe43cd4487823221da1f7c11305e50cfe9cf88fa8677044c5738703226e02f48dd825380b206b632c943d0d161ffc3664149868a0e6a089c11307160cfa089c14904da0a9c0aa81130f060cfc216874303060e4c206924282270cfc0a4842d00960e4c129809107de4f0c1738333022606cc0d68a8e822709b421691af11f625e41d081430225094e19f838b029209b4153833f06660e041c9842d0e86060c69e833d0b7643fc12980ab07420b9c090883d067649c2129c14904da0a9ca0a842d26721f3c19f83330726094c1738381042e012c2dd90ff090d094e08c825310fd121e36783a12652050496485ae867f121c0a4841b0d96055419f878304da10b43a1941514be382c92089dd134a25d4460823f0a4e181c286478393e24462243c14907cb1fec243433f82920554136842d067e024496d83ef07ca4f0c30e8b5f12f646bc3c1833307411e0e74d82e70d0a01344f1433f82920fa419f468d8ca6195c3468fb88eff102c3bf8782867f0cfc1998148867f052413682a7067e50543a18d3d1c1610b40c18121107a16ec99c87cf02aa25bc4ce90a092df0464046808716661b3c2d7823f0ce626141acc6850cb60e6a19fc96f0292106c13682a714064bd419f86cb06b1280e2068148867f2abc19f8a8292df052413682a702aa197c026841912de046c4f1868486770cec19f8aaf079e2dca4f1c67301ba272e29380af0a1925be0a48419009a09b42168b43165d0cee59c8a82829305244f181c1029225bc90b80ef0676272c07889e3012209a443749ef95a6435a4f1c14912de485c079833b24460b844368743138b2694920496f82920fb40a4809112de0e4c173828f08de085c0258269137f06cc597496f8676052413480910c3a505c0fe818d031e25bc4df82e7054a26fc0aa868523c63a1432d89c492df05240fe818f031a092c0488269282e2d7c30e83a112de0b9a1d0c675074125be19d8149012246bc0aa865f133e1a140578673255d0cee0a4826901221a040aa833b242e04ac5a29259160a03cc07787050e1224dc17083e7248209f459382ff0856093431f83fd0eba070404885a30b6205448ce805712f124de0488269242e03bc07893c3244621be0b989868677052419d87050a270fb428943059f320c1473f451384d202445a1897d074e46bc27f861c867705540a4809104d21a0c340833b086603cc8f0876703a6468c41a91af05ae0b6c151870909d62d7c9d988850bb20e8c1a285128677052404882690d020cec49b884782360fb4173828f108e11bc9c3886e926f0cec0aa8149012209a4340870b12fa46bc47d8b430f9e0e9c078836d87da4f0c17383a1108e0db219dc149012209a422a827907120b5c1bf8393232218749d9897b235e16c428789cf06762d2c56193db16551766324875d053a09c457a435388f61b220c1c659285a4d7c3d4879d07f505260a48659030624dc2ec4149829217640c1896f02aa2f1416d82a125762f641a9898a939306a4913496f9c160b5c4f741498306272c4b782dd0bb22f1401c89671cc605224e2c9b9073526fe16b936f133d25be2ec815523c62f1416d82a505ae03cc2198183137e1a144a7874312dd26fe2ec81551d0a25440258155178a0b6c15282d723c6060c3a1868512df24f44a4c65b1d8524763a18d3c91bf34f4368479b877a0dac21045d983062d020c5c18b04990eee1dc83bb032a1f5c3aa80af0d590f8e056934525e90cae19582e686b32a4c19e81a911f1060e46f83e323761764132821d042e08144f285bb06b21c1429a8087023208fc0c189a90f3a09ca29ac21d040a) (q (ReplayFast.packedGroup 6 0xe40a48174830b092486a833482930614363814883cf02d49b94185807205d40c28311248205240f38039287a0d4420683dd06610d460c2831103ce05242dd8039287a00b404d90d724824aec166835106aa06a453b4351881a0e0487f8331860250dc33a943a862305540a481e700720e2432f913d081a00441888687231a1a62188c2a70476276a0f3c039005a3c520e1c68b0e1e19cc33d9159217616ba0c2c02d2722052601c8085805a070a01cc08500720fa407bc02d1335021607b8185010a00e40168149081a50a4297418582aa0524016818505ba27320c2c0f7005a02141738185081e036a0c2c155029200e40168743136e24f4867408581ee052401c802d010a061416e8a72830b03dc04282e721ae19d401c802d0d0a197445b848f0a62295a042c0f702aa052401c802d030a021416e8b990662104c3a1893c810b3a146c182e7145219d415082a3219e021400989b906b1061607b8155029200e40168185139a0b9a0c2c02d051e0a840c240f79c160e4c0a4815505ae0cd430e814902aa0b5c07b833482e32d7ca0b83a0829300e40168a088073079c01c82dd24fe382c0a4802d02e10b3e17c83fd0c9215340a841598ae605620a4d10f005a2232085c2d70726187486f40838746052201cc1e7005a020c415803905b6263a01cc08303ce42a416b803921ae20ac016831106aa042c86189ef059e2db403e893114990c4604181e721520b5c96d80392576435c153823b238a08dc52786830d0200b400a81a902162014206841b22da1a3c5f842cf8072020c0f390a905ae1a0434192db1056293c153823721ae042c40285bb0ff610cc0aa802d002a27bc25b8b6d07de26cc5f8410b81064b6c2dd81e721520b5c01c85bd21ae0a9c11b8a4f105610cc0aa86830d0200b400a858713de12dc5b689b312bd00e60418a4f0071020e0f3802d0216020c17082db24fe05c6294802d1c56295a041c10b03ce0b3c0b8861d106a020a0b8c1e7086600b400a81bb0726490417382a3065225a405a886e8107042c0f38155059e187419a82d705462d7c2198681005a005418880830e120d442d885870b1a05c419c824d02921d721a8c10b059e4674188408382aa0cd438587f9233a161c2c681710736020c210431183ce055430e833505ae435c2198681005a005445b89ef091e4e3c4218a5722f612dc3848338859f079c0aa85bb059e1d6c93442cf821600b416792bb14160d444c542cf83ce0b5c86f80f7a6ea092407b80fb16f5042e08583ed03ce00b40aa8e851b06042c167868105ce187415091c523761f2c01681551d0a360c2198039042208748bd93b3271e0c44384843d04990c46016929f062110f62d8875d06270e8c4fa410b859e00b40aa81e71d0a360c219868102160b6c86f927f221e2be48dd87cb02aa00b406d821d067a09343848312867b0e344fe4313805a0c42085c683237e00e434081e7059e0b9c150802d087a47148e18a93067a2be4505810b0a520c4a21ec2050b7a16ec016930502aa3a1421987cb06523a0411f89a90b522d9c126850d0e120c467158312859f00b40aa899103cf0d2c21e8e0b2482079c01692db24de2d1a0f3c34b087a382c92082e52576079c0da81bf038a343c18882cf062b104c21542cf9c16490495d81e7038a06fc0da89dd062210ac20a844a83cf00b493781e7059e16ea188c05906220c5468042cf859e0bea25bc8b715a6123c2d384dd14ad10f621e802d25b628ea225c02d14ca238a21ec34b087a112c9208b2702aa0bbc21687fb081e099c12689a90855112e21e802d0712293c51d443d869610f49208b2702aa00b42dd844b13fe10b43fd824d0eb60fa4206932705cd112e1a5843d0b7600b422583e91475112e86b92bb05ce06a41aa90c307022b4c87f9328887b4bec1c4868307260bbc2dd85bd054e08ec11c823702aa1fec385842d05ae1a04016801508360e54294843d13fa165412680990b421924353850c887b257c30684f5094e01d603a8b7a87df1df42f185ad04990ebe356864886970bbc01693908677070417343398d061a043eb89b304e21082179c23d0496072a0c5c18b0b290bbe0168a3a8527299c1f6811387420b9a045cb0b084101e602785948073036c016c02d022605d2016c039022601e421980f30ece468c370802d0cb21c145f791c1025604b42a5829304ca1082016c079234619d48f080f3086600e4089802d04d24854579943d011617a44ec81af816a0c02016c079234619d48f080f3086600e40898519287a1a2c32f865d0b7a06bc25b802d00ce4aac8a88301080216ec7f982970752150c09285c714ae3c4c598834b160d06be01c8079234619d4089868b0cbe197409590d728822b4a03cc039022601e432c870502560dc49dd802d1a1e06bc1348b59060d06be0898039025600b49dd92ab0e320c1a076c3891c160e4c30e921480f300e4089815500f209a4a1e89f701da1c240d78e0b023a490459382fd080210bc1268363110a186c3ae41af84d200e409389a524820e241c9861c81db00e409588a51c16271203cc039022650f417987e904da0e2492082ff134a28fa01cc0ed00f20fac01c41a585920b0c7b6407981da09a401c8113034a2b9c21981550d0e30648f1893d0cea43543e5840107fa01e20d2c0ed04d200e408983ef0866) (ReplayFast.packedGroup 6 0x1b84219827d0d06467c03a826903a646bc1a191bf0e1207f49d98df9049a064c21e8b6f0d5d01d601691a301e620d48cf868300720b7405682a504fa01d488992b50ff22bd417c83fd0c922544025839b0e7616f203ac0390f9602b401691a305460a9407988350dc210cc13e81230e12093403a8413106101d6384802d086600e48d182a301e613ac0918683106a467c3e580ad054a1b846fc866d13722bd49f3839a807300b48d182db075600b4079921723460a8c15288350dc200e409592490a4a432c00b8683233e50442de89810d7e03dc18180cf1e0a12fc77c4039805a0b748d1402d87ca00b401c83ed015a09f403a8393009a118203ad2f5082610542008d3d0c5e18dc68a826901220b9c14987cf00e900e601683ed126d00b601689dd164e0b9401c8d1514f24bd420085bb0b7a104c0418108859f3df47c488371f1d09ae7438e99106e3a4a0b3d007209620dc821410ba082400c41b903a82132d0c5df80170c86198c04cd1711d19020e0568d150e12048c08d8df90ea100e601682e507121a0434183c313ba2efc59382e904fa0ae400b812b168a4964582930b0a1e1c242de824d0abe1d1c2dd85a30eb6178c1c5838d06f200e471c881714d6020c04c8b37153e1c8c5758add1402206c24c8b90813316ec2d1912713fa3204143895f109e1e24480858302ce4012041c74715422e0c3598baa805b00b40418393164e0262041c683005a0e4c29194110d022774593827d002e0b9c0959259160a4c2c04182b70e122a14993801908d6105417f863f0bb24864306888301ef2a844f59332810710c4095930b0e122922016c02d164e020c04cc9dd177e343c04c941126120b742dd85bd0e7e2da407b87090e022d9207bcf13064a201a04cc08d04fa345405692f5023e04644c685ba810700b4340868313ba2efc59382b9002e0b9c9b0937b010604ac9859411150e1c2412685bb0b7a168c3ad855f056e4c9c0078415217229943b58a131012096c18b81a91c7d020e17386810d0629e497a8401082623842dd4075a6c209f453c92f508021c2c1388123151e0edc555402d85ae382c4ee8bbf164e005c1bf802d0ff2105497a82fb168a2c1400c92fb07721d64587805580aa262c1ea83c716e9015654d8a69156100b61ca8e0b13ba2c9c016812b168a2c14985870925f6093401c8a6513f900e61328314805b0a241f14017802e00e4016842d030500b607b8017821201d4016809b002e020c01c870500ea382c3698055085a1bfc381802d05ca111c11d85bb010a0d1404c83a30ea61a94943839a810b1a0437f87050cb20054042864880eb01d4084c03900aa4b6c38181a280eb01d402a842d00721c0c0d6407580aa0fa4340808300aa10b400b80390dfe1c0c3828659005a00542238239047647142dd807505ae1b4c04286490e1e0d1420383bd265101d602a85bb00721c0c223823b047208dc340842d002e1bfc32c802d002a0b9c03a83050c9101d62dd87030cb21b0423d87c70b4e01d2042c69f218e38aa041c03900aa196421680830212266422183a901620214672408380aa0424153826b005a005401c823b21be19d411c86590d42192486f867500aa10b401c86ff0e0600b400a83590105042601c80550cb248f4042c4110e6d0156042803900aa0e4c17780170e0a00b408591c5221e1b4c16d82dd05422d5c08485eb1415042e02a838b0072266402a839305de10cc08581bf12d20ca4173410b805a00e437f82ef00aa005432c86810d42192421987030b7a16ec0bc809c80ab0bbc01c865906aa0154177810b238a443c11d824905b648ca085c2ef00aa042c340843300721bfc3818659005a00543508649068a0e8c1f6839a82170e24705810a80ab0bbc01c865906aa0bbc01682cf1a1e005c01c870500aa443c16b82db05421b4c5ab81091415015634082ef086600e437f87030cb200b400a86a10c920d6402a81850107101c2dd4055805a005401c82ef059e015434086590d42192438184330dfe020a02ac7030dfe10cc32c86810d4219241a2899907120b5c02a92ff136a437c312824901f6151a167c2ef00721964167835586aa465488743558dfe19641aa8403232a26d21aac433060f1c0c1b1919a859f0bbc00b80390e0a0d5416791c31c9e0c1a167c68105de10cc01c86ff0e06196401680150d420b3c324435988661bfc38187050cb2393c07f922d0fc605b21aac68105de00e437f87030cb200b400a82d7136a443c17c89d104e10d2e1c48e0b05e50cf65038420860b14844fd42cfa58a0c4c2de409d867227ea00bc02d2722021401680390dfe0d2c7428d8312424cbc3818659002a1a0404e8017048608ec12480ff060a072c16e8043136a443c16789bc860b1a0421986ff0e06196416d83e7136a443c17c82710e1e052621e85b2802f10cc8e280170f9627ec18985b2813b1a0401680390dfe0d2c7428d83124210cc99787030cb200542de83130c92027419e847a813b00e437f834b005a02749b282e70e0a3a146c1843302924a7c34089210cb2005400b83291c560c121a8c42d01320e8c2ca433b837e0cea188c24b047a01641c48e0b0395062e5af94170c3a05c417393b3110a0e5421e818a82934c04340932f0dfe1c0c32c80150b7a16ec2d385a108f623dc2ca409d85ae013404e910e8073)))) (q (q (ReplayFast.packedGroup 6 0xe241de4093819a0a94014865f287a44f489b91950d1600445a291a30ce20bfc1c480ed06fe00e41de809283030bbc810416b802e44d2066c16b054a149401487090e0246ec0c091e1019a1064952917102f7005c37a8a1305de122c79340cd85b2005c4fb8635237603341f9841508264a948b891fb0dea06741928241015610149c381eb07fe05ec1b1824d02e618341c683e10eba3d142cb85b10b4609ac588848b14f506762dd829d033a1d6c1e042d9802e34a46b3830d19a503360668017287a421431a91bb02460c9412080ab040a4e1c9528df908422b8c0b9917102f61de41c687b505b2173c88d8ba1002e0c5437a4325a87a42148dd811b02462a3c30d8885031e120419281b703a50cc6338875c864b005c37a83cd062b284c17784bf05ef122c74740cd8b7616f414e819d019a10c416cc123151e08146fc842111122b8a14ec92b07e2074a0c0c029287a046c0918d151a7a24f48d19195129e196c0f383fd07520e6a0bdc26910de46620b5d35d054a00a4a1e90ab02d6103428c82fc82d700a438482a5160a4d740c0840306c61a2c32d8701049a0ff42de829d26ba0ff401491a305ee05ac1d883f082d74d7413e9411073624ac0bd816b055600aa14ec029287a4d741528b4505fe00648fd829d148a0fc214ed411077224aa0c0c029287a14949ae90cb054a2d1492c8b05002e0a7417e8301286e0cc42f4809f232a2a1c2de865d0b760d2414b89310af62a9471c941106f22a945358b0717562e0c4ea8aa10102280434b8e870e920602152ce0b02424d74152842f0802049408e823f036a04849ae82a5085e10042068125023a08fc01482d928224e041f842a582424d74014811d024a0a92182d43b05f90a76292944105390b660da938112550a96a1e81e705fa0c04219943725562eec11f429d85fa0bec31b8a2e83fb05bc4bd41e389163bea0ecce5d091e3e020cfd37b1d19062e72e8f8309163e0204ed2f9060900b63ce869d0d9900a604e819f072a09e4014809104d2115496d80bd005a478400b86830d020e241c9834b282e18740fe897b271e46ec09781930a1e1c1438087090b66078c0c58889082a179458789cf03b20a741e487f516a64f74564429d97962edc5bf88c5169507665b18ba5167613cc5cd419f80520274340819f26c6144a0cfc0290122067c8d780f1013a25f41348b43074e23ec340802d23c20c543e7836c833f1a04014809104d2027401691e1108d00a604e829d005200b41bf819f11f6076415286ff16b90a9646482d908162bd20eccb4312fa23ec068836716f5067e14e809d009a1a0c1bf838907560b5c3408279005200b400b87050a4a046c091870123761c249c383bb033e078c10e81d90186351c6b382991ac2135407b41d9813a0a74380870503b1078e1c483ab04f24a9457a833903c5067e9c386810d06005c4d9841f254a37e48ea84830d5a19240cf8c0b0532122c6a7429d853a02749808029054a25f429a829d0052027437f86ed0b750a7601482a5053a1a0404e802d119225f447d80170c860c543fd87f9011609943114315968623ec4be86630c86232400b861f0eb23a32152c29d013a00b42dd85bd07d20a92177c0171eb90a96152870923761c042928705017a0e2c1c6837900b20bbc10e82050b2a169454742ef8d021a0c8b793bf06721e145c38270854b1c04382841f082a2e2a14ec029054a2d0c47d82e7051e11bc9e186810d06027401691e1002e190c33182b7053a1c0c37f896121fe210c746429d80520b9c340802d23c20adc1528b43051e11bc9e1809d119216ec34086830eb643fc14e82ef06d62bd2177c26501a6257214ec7f9053a187c3ac93ca854b00a417393c307561a04341809d005a478438285250236048c38087090b760a9419c80d1040a034c4ad42a5851e11bc126870f0eb61ab4435800f095d00a670582e5005a47841288973011a02749c383150dfe1c0c17283ab0d060464090811f002e00a4366869d0d3e2efc4fc8d47054a3552014c3150dfe027498086810f5e14dc2dd85bd0052085c177431585ca00b48f08251013a0464090811f011a021c0e986d1075616ec39f831485b31fe416c431587ee0a9436f861f133a1f5448b80dc83a7005c1ae409d83a6027404888cc813b074c4668e0b01390c1600b8d29253a315a177c7b3129615142ca409d83a600b48f0801705ca09441d593d1013a0bba17cc4bb099a12d477e409d85ca0eac340936306e21fcc37f87030d0645445df86bb09720efc34f826507ee027432442ef802e0b949e8868126c61b4c4b982a5966249b41e383d501ee14445b542a3802e445a149c27907da0a244c341d383a604ac292802d26ba1a0c340870107120b5c38483ab26ba0e4c911803925f62c1492c8b4504f2005c1bf839505120ee407b888112f2492435f889f019e3be477d848b1c7d074e0168e0b26b9042600b8bae8073005c7ee93b7202500b601680392536042407981d30e0a46ba0e9c039005a4a6c8d182a3054a2ee497c827d0d06288c2dd4109a53603cc05686a10122023408f8962807300b446682e50071020e01f8f3080eb165c8118fff0b4220dc80e4039805a1a8497c827d0d061a049b187030dfe1924095893705ba2f1459389ac805b00b48d182db005a468c01c82dd0f960a8c15280f3106a) (ReplayFast.packedGroup 6 0x3f1a31ac63517050b1e16382cd1cc91bb637084b48dc74e8405142b3897a40da0d1c1a305651b0692e850c8d7700a429446b3802e504418183cc8bbb192419885dc8d5f286451240718ce601c21ddc3bb05f91ab6285864b81fa47ea1accf871d220b2c80740258c960d640128e588d530d8c32446a7819e032c50643378dd60cda352c02901b50cde07f83368b271cfc86f8593125512b612684ad0eb91a1e74b8e5d062e38fa1bbc6871545051e0a383768d473a5c1658f8c8d433b0c49e4699802e10fa34bc6cb2025097e12f93d28d1f014406f46878d6e2a9a33dc0f3134911069e984411cd22f3a336d16d0a11190e59a8291160118d65f28a42842b0854104823e8c4b146c5ec4623805205d20a5c211040a08fa0a3c1470295166601486ca86a70d4c36543d7927e437c50b43b7876e16642b883d68c3f198423d8c508957177425546139e7a15847a145eba13218fc57d45e98bba12c22f3c5e71df227b480f45e78bce135426b8f048bcf412426c8f028ab70ff49ae43038ab60c0a2f1c5690219177635189aa8bb303d446045d1930631e22abc5cb0aad14d629a89dc8b933bfc81884c5207916d617d935c8b5b156c29783028b4b06ac365434d88620d322adc55b249a3c122adc4bf0ab508b6116929e8ab7131c77c454d993235142a5c573048d151e180935c8a8b470c8b680488a6f3f0c7e38f3508ae3f4229ad29f21951456287851481171f640d5808a8a5f27749ae45118a2205d2292c5490fc9148e79a8fc70ad23f2a1e2c3c515d9148604e89928a3319649ab86888a27259c19a43538cc21e841a945118052026a279c03317ed13ae46d881689bb005c3dc44d3802e1bd20b1c26302c507f61f681fc897700a44bf44b7802e184a22bc57308ad089600b8224896b4b744e144af8eb6268a1e4c0171b890f1e23589288633005c18c431b802e0c6a1e0c3c9078d0d2e1e0834a89331b8c2f3448383221742235c767002911862e5857d0c5e12c401086310ab5117e36186c10052005432441a3851e068a13ac03104e908ae00b822a875310cc1d4445580523ed2226c01710d1112e2bc8d2488233cc479b830b1d7d0be617c84bb2062130477f440f9f02408418b8ef88817005c3b54405903a217a15fc029002a0afa1ffc7fb22bd0fde02180d703e300440f843c5a22a0f121f7d00d2016122480743e58e021c2431e43e389aa40f212ac25507c50f5e2b28a3720e50f461e88f0523a63bfa1e8c3d12036136481f43d189a6133481042c99d420b247c9425584aa0f441eb8b9487c72c0458e83d514ed0f7658a8aef15fd052e0a5823e879311bc16282c118150f1e2378d47058630521e2ca99078a2a321e0c46f057a0b0466943bf9ace136462b434b869611ba1ded27512710eee31f86a9066209321d7c3a50fc90afe49c83ae834b069474a8fcd057e3e2a1dbd18b146241c42cc43ab9d5e18320fec091278607f21d0d1af01de03c4437861c87031b0c3fc894b11ea27ea1b8d37b0ce61cfc23f436da2e24c24904435d8eae09321acc0251efe397c1618f66804b009444e82c9058e39c21aac39b082a0dda1a5cd4705763372167c7170de20b3a159c06f056506960d28e770576399a1a4c5cd0c110d160b9816500550a6e3ca86cc84d726ec13541a388de0a6a03ac4ad00e100a601480750346199438293ba868719cc746405f80be177219fc2450f750ce658c85ef15790c961d18744863f17e455e43159f1e0c2c7f4430d9dfe406c8208f412006242c81e42cf9f0e3f2415e900e8347068c03a8659005221d2129ca7b1d15068e03a87030052068c03a82cf061a085c38280bd0e0600a418a87031a1e094a186c0750e0a1c0c014830d062b25f40d6430d859e01d4382833f277e37e495287b3017a1c0c0148017023e04646878027083a223c30d81ad079a0c7c6a342ef802e3be49fd8f80859f01d438287f30e0600a40d642ad95822adc1e48ab8853b18b431b8a7f01bd09ae2da842083b718b431c8744821702d443b92aa81db005c9f5409388420de43c240758052024c076913700ea042c00b86d102d6123424786f50e3a0602085c075005203b489b80930da2343c0c081db0756042a0edc01709121bd40e48069111d060600b8180821701d401480ed226e0b6404988c903b60d8c687810a83b701d401480ed226e024c36880170b92042c871924f0dea12240c0410b81da00a489b81d305b2005c04991e104a2010c31a87cf21ba0a740ed80dd079a02bc3204075805250f40768093002e02b469e893d0dc220ac07991a307e619d48ca865b0cba0ab48d78e8d256a419442185970b7a11642af878306f201d4085848f04d50ab60218940854b1aa417e4061889a018212ad165153504b67208e5f062e3a8a076c2ef012604ac705935d100e01dc3f98371138200a400b943d054a470488980f323460ab415585e90b761fac3fc812d051e46542e492ab04aa099432d83011fe60f0c1868bbf22a24d7418083fd07e616f42af85bb0b2e0a3c00b85c7217601d416780ed05a2217444c843f172e2b3c5c186bd256d03b600b80ed021a1af42668f04861b01dc98482972176071c5988f23087241ac58342ef812604ac705935d0052117c8d182a5825650f417f89a5114a4aaa0cec01718ae359c18b8cd281db105458f40cd86fe)) (q (ReplayFast.packedGroup 6 0x10464dd8150881f005c2084251802e103a0b8c25102e1144e331829e89034c84240446b88d6144a279c65509e513b63f88698833b02740ce427d84fa26ba21ec7cf087909e613c84ec82e30bcc0b84085805202121a8c7fb06a113a632d84e88cf319e499b410b8162042a2f7cadb1586251c56645dda0be41622c9cbe913b9091e123873710710f9e1f3941685570aac753452983221d544d343ff96460ffa283c5c114950ebe12787e7218d063e11d818e867f18e419f83ae89ef431c28386e709090d0e832804906850f1e28486e5078d072617281c8841b0834100832688eb004c23a44ad861a142a240c015221a009a0e4c1c90a2111ce2d485ba83bb40bc0ee8e98888b11143fe43bb8ada04320b6d1c3077503ee0b680fb01fe12021ddc3bb26f618b427b43ff975a17bc5e642c385860aec73243dd82364aba1ebd01d2046158c80f42a7a6d615949d6420384060a9a1e3c5070a0a03f49fa43bba3864dec1e393c7065d0dae1b591d920790dae9fe8ef909923bfa1a1c6e5055e0ac4035850c863f0a445154313863e2c7a186c0f913ad083e2d085ba8407083c101823e855b19c4239425f93c2097a14dc2ad05363e6c7d042ad9f6e3ebc7ce42ab9d6a3a942b18ea8854f003c719429d829a462214dc56d0ac23eca13ac90f0ded091e34f88ca83334a7c832833682c70aac0c8816322f5063e121824f00e906363a38b06829329340638ad0821349fc72740c389fa030a075d01f1d2a122c81540bb81760524954824b05361c24380848300521c140b781930826092486f83bb083e098c1208071276614a4084850d0c6e18e41b1878702f60e540754109834205bc95481930496098c12080710906104c1dd818d082e1d6400b818f049207bc00a93b30a52157c2868199068639540f182a30cbe0e542ba815b0d1617740848827133e1c3448a809f142609d432681c38d7a1cd20ccc015265e02bc21e83130bd209342ee865b01d505260a480bb05361c140b281730dda1a941c982e7287a06cc0dd935d033a11fa0a4c29b061a00a405d87090e0a0ffc30e90df0d4a0d0c1ca837f054e464432f82f316be1c0400a8017053a1a04294814911ea105412683d703c60a8c084819903864ee47ef85730b25070e00b873103850666084801709ea066418183a52772446c7f382471fbd05260148015084209c43bf89dd0a1a0bec2d38148853b005c32f868b0d5e0ab4339829d018e070c1514199849a169c256919106d606621a1c2f305ce50f41a1865b07362b849ae43438d160d8c593935c861b0c341c9830d05361c1400b834287af27741dd83718b4e14321a1c0bb03423cec80586a527ee0e541bf90151ffa04d40ac430d85361c14352941085370a6c1c980bb16be1874179830d04c6253403882c0861b005c05d829b06fe46441a1868107ae187486f82f316be197c1ff8029002a3a3418686ff0e060dc421089930f660e040a44371805200543bf827113ba0cf62d386e2861b0dfc1ca865f005200543f088c9061a1fe425190e30e160dc4394430d91920dfc1ca802908420cf44ee85d71c56295418643d781760d0c34086a525524e3c160c0171d190a9e16082a686870a6c32f80bb0d1e187401483ff07ae0d0c345429b81760a6c0b281730dda05bc17383ff0052285c06d83dc853702ec30e90df05ce0ffc01483d705360f761ee86ff0e0631a474643dd87fe1f848ff852f0d650a6e05d82f30c3a2d7c01480db185e4aa4241894d031e0f7437f86590e061bc41d1833108f60a6c13946f18736104c20b43dd85ce00a405d83ff0c3a0f5c01287e123fe1d5c7468673090a477c2d885a122360f72353c8e722f513be05884ee88ff26944ca40a588fe120431b80a48a6f15b43c582368953287403e8a7488af26cc88842f79426235480c82f72049101e2478e88877b1d0488842cd954a2c3a162c6a71576031c50e42c18de20b3416042a78de214dc16282a68337066c3a843718b42366a160c2c11c9a39bc22b8e7a854f3a6474384571ca1078e00b875281771d2405d85bb0e7e01520e1c1e31df1066639f8371090a13f427a801903323ae459e40bb83863a6c216801701761c1474687670b7508de38c8918817716ec2de875d03860a9c11d8239046e0b9c74d8393149e42a43fd842d0d0200a400a841b06fe0e5444083bd0e1614a43a8899f0e3e02ec27a84a9080e192238fc42d13ba2c9c17d88fc848f005c38f830f1e6e091c7ed471f9d7e091c77a42758e3e164c7e3901d04ea3cf21dec029002a0ef22c9c48b1e7e40bc123900083871d24a1e85bb0e7e164c495841b08321fec223840d04720bf40e1865f0cb21dae352935c838716eca1e8029002a070a3b3c5a7005a09ca3aeca4f0d491d4e7a38f37061e3afa3a4c0170e921c143ab475181fa4a223a4c75d0e021c243a980171a8e16ec3a887488ebb005c3ab475380521d4c1738393072a16f42dd932f0b2a16843acc017161d1d5e8058e89091e403a3a9d43d226e005c0e98d3d0ea349fc7278b0e8e93005c01c8b2712aa2c3a35fc0c70d7d02ce05984b08e8f14745104737816608fa398c0cb019e28421d5c58b0c210bee1d5860d14aa07a417d43ab94aa0a941d5472388a209d609b82748e3344143224717874e035a37ac3a322891bc637882c1059a39ca378ce8b058a) (q (ReplayFast.packedGroup 6 0x1bb632c868104fa4c043768085048608ec10f46eda6021a34367c7050da51b0620f8d408c7b15ec3be80b70bbe18f4121870f0a1616ec421833a875f1bfc382899309620eba1a8c35125d21652138c029002a1a0432c86ff0e0616f42d986bb24361c3c138852108411aee97f819a8c7b1df431e91228bbb005c81e40b78c72448c05b852484ef09dc9ad42b389aa0aca1e0c3c10bba41821e0c3c120ba159c82a43c1a0be158c829434b8002012c0b78632836300040d841bd9ada159c6ad40dd85ca1442000c0010432012c06e80db004201c42c5817c800302f48618299072e06f41c98001002e35b46b0856d021a12f46938d52837b0ae40de838f08e60f020dec2b9109606f41a54093802e024a359c58f24c11abe01f815f22ba1192354ce630cb61c6c49c419781e6065a2f6cb1f0bda2c1a07dc0fb253d1a763888d7e86af1fd41e9835714e11a66147873e88cf1eb42c484668d1b4bec0cd466d8d3a1dd2331c675004918ce03881bb03661c5a2fbc2d72319176616589c88b5f196c34240e98e2204dc412890125d6057439987ed035203a22d6c175232a02ea2d4c65500660b2c14342bd857a47722a6c045037e452a297c2dd0a57019c02180968a4f06ec2d745138cbe0b848d242df85be01e2061c2110186052a282c65b0b1245143d1879707461aa20cdc2e1033513de1c880ba89a300a48ca8487813602ea239c1bf0a2111a632e919480eb169c03a4455a7fe11921ebc3d70d32198a09fc13f151d111e12486c0864b2e0c0678ace8557196c12689b306490a36155828c868f404479d8ef720163ff44859014863b00a406c430b8e2604d44b5425f87aa097a0e7c25d00fa1fd41ea942b039d0b6634f89e6845f1444095419780e214440974125885a10c4495411f868e3fe437d411d802e0c0a045c0171aa9021e2b9810c804f343c014874300e2144416e808705c60ae49d2811d004e0c7493f80f30f4e428400b9027207e3e1c7e4901b1516010442a822e804f04740148743274a343ca0a80710a220b7404382e3011a0b9400b8125214203d4045935d03a60b6408f9387047e16ec0cb830b004e18ca185c73f0d9e03dc953899c811703d403889dd011613dc78994110bb21cfc07b412591be201a08ec0290e864e9468780710a220b7417181210a4e49fc00b85ad00e2144416e802902421d0c9d282e305ca0474a08897301ed047600b80710a220b74014852724fe049408e81210e864e9417182e5085a106c22387d1088a3c147c6830b1fce27744ca84731459111601492b88813196c2684403934a4d721fdc029144d0dde00c8011012f1444038809685f719cc59f42c38ac214aa134c56f09aa0432123c5050a160924123419b85ae0b8c05d41838d76149a0b3c70510d9049e009801b012d041e22189e881e33ac41b28e44815b2d1409380f3085502669f9902081273e2c078904881231b549784079871601e2045c0f524fe02b203cc2e100f20b6c04581ab178a1054014874303060bf49ae407980f2022c8dd81ab00e2005c74685bb012225b203cc12305c20b6c04591bb03562f1420a92f50052060c0bd80710b7606ac20f83e900f21e7c4b6408b80521d0c083837907d20b6c17080710116005c22a80f524fe492422284210e9614bc1f985bd05f616ec201855f0dfa165c1fd83ff02ce19742d080ea811700a43a183e905b646ec0cd88fb1686144c00b8093011634f407987a71d19024e5a188fb04ca38041b68e8c811723ec8dd8093011644942788098833700a408d81230a4e00a417082db0e321d0c083941507d201c42dd819b16aa024c2048728815b02b492f416580e200a455a807100520dda03cc0710052169c56285a90b4e168459787ab00f216f2078c3171e0503be01490a08123169c3d5407182ca05bc048807101de03c405e9261062103c607780911c160672077c09104960594038917b0d6602f4069846907120162048c16502de02440b28205090e059404886af01a2034c38f4091805205d404881650052492407780f104d217dc4b8426982ca024492c812b168a2b1c0b282690052082474142ab858639d214dc2ab05960a6a1eed409160d0e866a3854d1ad905963768164833319b40cc4165805205d413483ed27860e84014868d0cbe1a1433986b302360b5c9cd83dd0366059484689cb133d1a361f682e7051e11bc359826907ba16be02589be87bb0fb40388fe085e71e8c3cb863c85e31a348a1429385e243ba145c27b00e600aa0fec3830efd05c638785ae80e300a40ba81fd00521c340bb86af23322d0c37881770d5e4a942d8862300522d7c179826900e20a2c14980af27360f72038cb5f05e609a403881708e530ffc26e471f805250544d843dd805201c41ee4171805209a429382e70cea05c434291c31292151238cd27f12391c3604881748de31acc376c0910c451ace13480290d6604aa30fc7d70f9a187a373d2cf22da0c043c085da8d672c8409346af8052509a264c24902a20c3218fca35063e288215dc4c92041094e1298a7b1cc20aec739421381b6084c42c4411802a00ac20880d48d3315b42b09046837b06f42884409812618321acc66106490b262cb8408858f0d6416382c883ef17e40fb43ff87fe2b4456f85ed15b11a3e52e8a4d0bda298a331d0430ace412a1e5ca910795) (ReplayFast.packedGroup 6 0x1eaa1fdc00112d106b600081ac879b000457443bf80022532037c00100dd0eb600084a2836f00040db43a78002105a1d2c001074d0e8e00083a4874300041d1436980020da21b6c00111090d9e000836686c700041b1434180020d02193c001064d09ce0008272849b0004126423f800208fa188c57908110bfe00087f90ef20d8a176c9f722890b569b58146855b01c406d91450c7e104c49e408b8ade022a14cc2492579097612e922a84ef2a9433583cc849f3a5c0d48f4684970b54850413f800204fa11ec2db031d07f600082631081029627a80a483af15d457d41cb83fa10820dec6df253e1ab20d3c65f05ae4652045c56d0115067632e921e824b000423f41198dbe0bfc14040e985ae44da073c0f5023608ec1b680e725f6005c08c811b1d19039e01480e70e8619ea073c11902d6046c36880f504760db424684d2813f123c0c0405b87f614c202cc07d143d000600b809f1a8e0e240008d6d00b24b540ce400199a6000464c8655007a027c6a3846f024a4ddc3bb8c0b1092213c42a88cf1202016c6a28d211ab61c4409b856b0b061a7429e92f30fda03a415688f080b7334c0008c99024a1ddc427890110a2209c42488cf10e22154237809f1a8e4ddc605805b0caa00f45f081350e2649140d38d5b0ad6160c13b853f25da43c434e92f30fda075c07482570856039c54541a780b215dc914819c824b0164687884a813f01641e181250002326402c8d0f18160f0c237824b047a054c0d481cb013e2a7497f8d5b0abe1c8a04fc43108de0a3c217824f0866027c75c8d29152a0bb43e9412588de0a3c00081251a1e0b9a092c3c300b2092c11e8d0f0396049202cc01700020a6464c803f037a0e8462b81a700b234546a28395071234a46b68e0b0622351c329857325ee4c0c60543a1853202f426683bf1aaa1c141d641bd8002326421180bd07420a64217842d1a420e0c6ad81bd1ada04dc32990f5114e24043578ccd25d50e860ce83a10531108e14c81a700b20e861ca838907410eb614c84d7098235846a987b30ced00061c9800103390bce2c485b326d2162410885a1030613ec2d382f3075a13f44a687dd0f62108a179c2f3086d11ee2d08c3488cf01fc0408a0480431684010446189ea4212010c5750aae0084a23445f80620c2a228c0e90a790a4e09b8292885720fc493918e8793170c746435187921adc3f79154854b277421582a522a60d4412643e7843a0f9a224c4610afa42f400880130bd5103e32888cf1222103a223c4790c4e251209fc13f247d10f616592f2881f1af497543ff8f4618421f3c7b1261904fe0a0813f2219070e32687110ad608c446789110385065e0cb91b684ef114413b43af8002149a1c0c8d70a510cb631c832c86b3000422443518fbe111a1a6c02910ad0cfe22d864081ab012c06a8289841600042cf4279851209e219ec52126b90cc617d8c68865b18c4292431589aa14da17fc6730dc50bee00c870a85df127c7be9009062e3bd216ac0291c550ab69e4832c853f009c095427d9f0e043480d427184c6277a117c071045d091693f867f253d08e632f85f6842313d40c140df809a197c8dd819b01bd077e14f82fa831f19d48cd4179815e00540218481010a239c4a9417780ce0b5404b40b7a4fe0bfa053c0432761027638285188117005c7a440878cb22c9434282ad26bd021651c932300c601944a9401980320214014932e810b0064042858b0d02022c22f821b0c21021638286590032317c043808481174b1400c4087802e0be434f8d0a810b00643468c5f0cb2021440782ee810b006434682b9010a005c2338ebf1d8e021c783408580321a3438280850cb2203c3694085810a006434686810cb21bfc3828703057200a400a801712ca119c962864904fa1a7c207831521ea228445588ad10a61ddc7c28f71014e139c19e8f82810b1a3404e407589123e0a00cc0750022196434680190d021c143818029002a02142ee80b70c9209f422f869f0bc20ffc045847b0da602a410882170662052a05bc7050dfe01d40088659217200a400a86810cda02146a087030c7e0d34045838104e616ec2d981770879021601480150cb21a04336807500221a3401080190dfe1c147158085133a12b46a0809d165101d634086590dfe1c143818029002a01d433681df0c7e350405b84b102f238ac1d790c705021c3c0c741798c7e12c401480db0e0a005c2e481491dfd02de38186590d02077c31f81791a821a3403a86ff0e0a00a400a833f277a02dc2a492cf0c7a090c122850b09420d420efc02900ea036c34680150cb21a04336870504fa021436941798d1a00a400a86590d0219b403a817904fa077c042c085049e1bc20efc02901b61b3a0bcc02900ea036c31f8270828f407c0868f8a80eb1a0432c86ff0e0600a400a866d0d1a05e42de85b3233a098c0c9823913ca0e041ac89fb04e601d43ad81df028e27cc1cd4239a63605e60bc86810d82196413e868d0052005433687050dda279437885ab047208ec1f345ab8052005432c86810cda1b0434686ed13ca1bc4139827d0e0a01d419883e782961b4a198c5ab135206d41f3833080eb00a400a86590d0219b434689e504e61c14381824300ea087c06c804305811bc61398029002a1a0432c86490d3e1c1438180851c56090c11d80750501))))) (q (q (q (ReplayFast.packedGroup 6 0x17fa0b4c0cd099a373401d8dc702f236d401b8c63027e23bc48a81690387085c2294169819a233c6ee8dc1100205dc2668dcd0076371c0bc8db500be329c0b480a51b6105a630c861700ba111a02fc13f007600dc26680cd00be318c6e68dc7183605a40bc80a71b6905e62618d8c82d3017c60d803b1b8e00dc631813f019a15c42b18ca702d2370202fc13f007603340e1805f0ada159c0d18c371c3605a69a7854d015f0194031828880bf070c09f80150076133402f8e2d186e05e465f839319fa01040238dff015e114c0ff820b02d20d020bcc4cd007638b409f803f008e029c6ff405f838613340668179007e02f461e84cd019a00fc05e852f1a46010c0a98653039236a402f8ded02e622d442982bd1c16340a02fc177027e005401d8615061218ac034859500be2ef20bcc13f038608340bc839306cd05e626680cd1a0632345ff8179269e36bc4748069199e20040b98ce6841b05dc26680cd008202f466283591879070e066813f007600dc2668c8318fe2fcc26a856d0bf6342409d88e9007e01044008c4d1466314c0b98df0827f070c09f8037004e2fca09fc13f02ed070e01d83b9019a13f40e1856d06d9070e01a8177019a011c05e8dff0422122c6f340bd8ca602f20bcc4d51a1105166ff85051bcd04fe0908017181904ee0668653006e13346418c7f017b135422a8d0880a730dc26a8c3c80770ee401d817700a6021602582190b1611bc09f4053807605dc04281450422014c5fc848b1959014e05e84cd019a18542b985270276122c61e8053186104ee0bb8211099a033430a8ded00a604ea0a2c03b010a02f4066861509fa05146138cb3091615cc6ec817900a637ea0bcc6170aea43f20a2c0bd0c2e12fc02388a3174a15cc5fc8cbb0916311a042c1770086048404281b5042504ee26680cd195a37846f685730a4e011c6ec40bd806a00fc5fc40a1824205e427c818280a7070c4514047832e22ec837403b895600de02380cd099a1cb401d86f3017a1e343c5846b0f2600dc3e18585062e1ce43348052806f15c405087070f160c3c3af80b90d5607cc01b864d061620cc3b040bd808e133439680bd062e1ce205ec047019a1334396803b0de615d409d80bd25fe1e4a05ec03b0de615d405e861508b615cc25085cb177904ee02383930f8500ee01d8793093a136c2fd403b807612b2023c0cd09fa04ec01d84d91146083406684fd028a04ec01d864d09b2119418b88a711da13bc4508801079614142748de719fa122c0b98c37008e347a1e5c03b0c9a136423288a711da13bc1e585211bfd04ee27e83b925f604ec1f28519028a14a427e43e58afa467209dc3b9098e13f409d92fb062e33b209dc3b9098e051427e80cd0c2a185c09d84490a7a46741f28ba509b614dc70d81c31c6d14de30b86030c0214da1f2c1830932467497d83e51bba234c47584ef0b0e14621f2cde102e6347413d865d0cea1c3c3be86850b0e0f942ef453d8c2a185c5e0813b0a79112697d88b3115e23b46ee84ef062e112229ec29725f618545d38bbd16e2136c5e585b1155a152429e88b3115e0c5c6ee8cf68a93161c6f3453d8f7a05cc4a14537978e2b5c35a80c9178600a452d452989b614945d045278c2a172c2ba8bbc898f051406684fd098e0ee2292c6150c2e2e942a18ba68a4315d45d044c7898e186417a88bf11da34244578ddd0a42386c18b8a9d19f914862c38ba0895b13644514145a52e0ee406684fd007613644518573041a05141b3420d802e35720b9c6190c2e291a0a2c4fd09b208340a284fd0436452c0288017062e33520a2c18300e200540a2861502e60c341fd85cf174d0836256836c822f00542a681bf24de083408b4519862e33f2256c55f019a15b42b884fd233a329c18b839319c1028605086190c2a131475b84ac8a0b168427a8da289fb133427dc0171ad113be26d8d08889333b467e844919ed13a630a85cb174d139e0658baa89a70e2c6c844cd82ce05da256c615098a17f2255c01718b1128e382808689431cbc38387930ca615cc1e5449d966e1e32235c615105e135c2b694008797130424e88bb18cd02962d080a48773005c6a5436d802e358a1b3c0171935068e2b68573197d05de00b87b6808f011c0bb4197897e126a066c0171add009615c80cd226e033406880d3057201c428883c306da0994331802504f6065c0ca811b029503361b682b900e2144413283c3168a4964924836701e603348fd8024819b03341bf87cf0fae068c1dc436d883201c41e5436983c2098c2a893df090a14041b642078086081c1b441fd80e20054047808903f90f7e0aa82fa86af09841ab432f825600a4365812f81ce04ba195c029004e01e40ba42a181e60a8472983df178a0cbc23580270cbe0caa24fc6bf14150a9615284cd09b23f5a152cee309963b82000c00105491206000882c88ff000443c4179800205e2042c0010109021e000808688df0004319420d80020832061c001018510ce00084ee85bf000416f443180021412183c001060d0aae00082aa80f3000403c42478002091a217c00109d102b600080ac8227000408942138002084a101c001040510b600086f4834700040d1442b800217a210ac0010429108e000861e829700040a54417800212aa1a9c00106a50d76000835c8217000408544098002) (ReplayFast.packedGroup 6 0x395412181fd16bd01f60868f8680ef3cf4811845f1ffd01a600c886c80bb0a9c309936a80a74cbc2c5805680771bfc17d81ac806f052c210402d8cb60e843244005840a030a001c0370006001496a83b8800b00140bb803b000a00dc32d86730d0a00a400a8003010a00b43be8e6b01b500b600280370cb619cc34291df00321c043848029002a000c30a85530b4e0aac2d88069174e2ab452e807d00a5001601b8005005a0e54673402d800a000c01b802d07ce379a016c0050db200b402e8de0805b001436c80a51bda000c8dd8db109aa00dc16188a1119e00b403b8cad070e35e2050c1a9026e15949794085807600dc38d85790b4211ec2828555003605348e781db090901a60348a3880bf02bc943400980160362002c0050012017601b8579085e017403893e680bb00dc2bc842f0006013e20f80da800b002402f8005000600dc6e0848b1862029475680430242388468e8173116222f40cb93b11bf5011e92a800b815202ac23f4009806e196c00286f300be1e4c0058791001222c445e80370af2000c0138d250f5e1cb40cb80a70e0d002e02f848b0f25002601b8173017900160018005009e2d8401b4005800a00dc0048ca70b22002a004c009000a04dc86888d1100605cc68b8793006e196c75680a52866465460d8dcd1b220b5c0d48ce10ca210f2004c005006e000c2af800b001215941f38dc680170014005807711b2234442988030b7a186430b81bf03820e4c60d8d9119c20174165803308f21884143400b806e0e1c6ba4009800600dc6c28ca6800b00142b085690abe002403b88d911a2214c40180c88013122c023800b109222b4004400b819222c445e800a808f000c3c88bf9010a30da005c03701ba00260018c890f8632fc05280a1198a065c6594005800a22844558801119e214c86880c8800b00dc30c86150c2e011c86880770a7614e40058005001218a43138479091622d44588853117a113c06680dd97f20e1c60940cd800603343e18cb3014a0284662800d197d033601b81bf0a220e641c382b9125a336a023c8d911a2214c4018047019305cc01b80c91d5a324c2c88c88819305cc2458c0517f200dc3c8865b014a0e648ca8c3d17fe0ae402086dc808f2344401817309162364429845b006e011c3c88c050cb6029433a9195187a1a1415c819b0c9e47745ff404791a2200c0b98037008e02f6756877a808f00fc468880302e6000c29780a51a46011c0068d19014202f2052c0a5006d02f601b848b02e630dc7568d1e814b1c140bf402d8ad24342001c0a50c2a000c0a2861500062ef430a8003014a12ac5d384d7005a05dc30a861900062ecc27a80a5006e162430a8617178200dc6f58b711bce122c61b85b101ba2f2c55683cf1b4900b630a8003174e05e409f4003817a05dc01b82f3019202f40168177006e000c2bf85cd0c220ffc06681ab00b5033630b81311749000e001861901922e6c30b8ba5005a05dc255893b145a03342984003819218645cd8617174a005c05e802d02ee12ac00187c90f7a172c27a829716c62eac0668ba90a6250640388907270a2a82066c0290291032606680bd014a12ac01b80c9027600a422e858914b104ee0bb853100e202f49b48036819b00b456880a5005a02f401b845d0b122b5205ec02d02ee033409d8ad10e0a02f209dc4ab002e068c0b441318b460932066c61903862e6c0e18ba9005a2b4401b81ff02762e8429285db101a108c09880cc827712ac016814900e22a8456880170276055c64d41ff838605dc255802d029201c45688037094a13d416c80cd257216f430b8ba513a600dc292873d21b209040b841c3806e04fc16c80bc834707cc6b14169802e04ec64d40cd827612ac66281f31c5900b6066813b0006185411382330f7a068c72a802d017a2e9c00b81e114de120410f8aa1149a099c5c1843f1136207412e402d834600dc30a86610f5e1b34016869f23ea05a20d1c1790c0618140bb842f006d05e605280370c2a2e9c22e850282d304fc5d3414588ba2e9a09fc0a50956130426b8dfe82770e5c01b40cd830605da05ec0a50956136426b8e2c814b00dc40f83b880ef1c5409e854080bf207c01b403b85e600de01b84ab237600dc26680cd007604fc02f8077014a318c6e68dc70ae2329c1c98ce1017a21242d484d2817b22b40e18db50986126a052c07700be00ec0bb84cd019a15b42b381a31c5a386c1c98cfd014a2124456848b032e0512052c5a90716369203bc05f027e00ec26680cd02d2194c01a813b00ee0e4c1058179017a070c70184bd08ca029445588530b5105e601d816900be00d409d813f00ee012c2668e2d008e4ec46ff40a5819a133405e838b1b5101de01d816900be00d4066817900ee122c467820d1bba133406680a5017a13ea052c177099a38b470d8047014a37fa03bc03b02d2017c01a813b019a194c03b813f02ee133441088491142119424581ff0416083410c8e2d008e069c28982131bfd086602f8169006a01dc09f8177099a033405e84bd0712380c0d3821381764cea106c4cd019a379c05e8dec841713340668cfd017a340a0ffc777010236ac0ad4179899a033465f80bd198905a609f803b006e1334066861518c637346e3878b02d223a40bc4169806e318c06684cd1b9a00ec6e3878b027e18540b481799b56)) (q (ReplayFast.packedGroup 6 0x3a5c822847100dd03e67479033091601ba06cd04d20de40e2047c053003202f40cd800b0b1215d42c5855f008e005c0418f811f1a3cc47c78f89026e023c7c284bf20de228446780230b2e16ec0d08158811f08440c54053802e014a037c711026e1142029c0bd008e3a3400c80bd0fc2002c2c4802900a61fe444490e31c56105c320808e80a71a0400c80bd0016066c023868300de014c42185bb07da02ea029d38f01f2036402985010429014e01480150bae0404029830c820314244648029185e0dcc15f855b14f903fe6c486af1f01036601485750b16005402980d881f300a42ba88c9271e1b7c87187fb0b62183406ac6030aa20f6c13785d3047d01be3408019017a4e3c014917115f20854715932107a2023a005c0bd00321a04014800b030638ac04780d50ff20f7c03783d081ab060c3f085bd0b6618443048437077e0a642e580170c81002e07f85b30d0600643408029002a1b7c07c870901aa09341ae85a70016126420f860881ff1a0c3408029002a1df44d9860881f31b7c2d985bd0fc22324871847d0ff2184430483690b42172c14040ed8d0600a400a82ab0ff2349206ec1a902b9033601e80ec817b430c023868300321a0415c8029002a1a3485f91bb233a007459b881f1c72157c22b80dd020203fc07c935d019a041405e801714a6411c3c59044820b00a400a935d019a1f942758117020a136c3c58a52822f131428341059f5603b47ac40cd805200540e3877d019903e602390c30d1a46ec00e881f01ba38e407c8019233a157c8dd868d0572041400b8f06820b045c076840a820338e40808e471c8639243b98e3a82030d9400b8e9281ff46ec861868d0032102c06e8019103e46742af91bb2186011c3468e39003a13ac15c80ff0202041408bc0171d8d041608281f31f1a1e2c3268c9e82033e240828ed481ff03b407c8105062e411207cc0171e0103b63bb8851104e21244678583046217c487840dd8d1a2cdc8dd8019012503363478e6b011328449c48a62808f00a40448019008e1f84066934f022e36fa023c047011306fc066404785ba0b94014926f05c6006402380890052011c16e82e50b761cfc68782e30032504407b801726ba164c18140d58b66168c1d183ad06920932066cd0f05ba1a3400c82b9002e02d49ae840b04a2164c181800109d643d42b988a1021a22b47638f851f1a0bd427293091f06060c244808e81932f5449740b580520022047c08f002e006481f868d1f0e46ec374408f802e1a347c38019057200a4076880701b649f4025821d282609f203dcf870bc63d02037c3df0e160dbc320402f85ba1a0ca1990c3005e060c00b80c8805f00bc047834f00520054037807b048607ac0f081e90d021a0c36f802f036602d414e84a502e201cc1a240b58a1a16843f2407b8486078436f858b0756174c2d98371081101be01480150d021a0c3be86df005e06ec1fd806f00f603e407f8971056e16cc3ad824d0ff20eac3be85df0a9e24ca047c02f03761a0ca1986810052005404783fb00de01ec07f82b726fe16ca047c019011e0b5c0a08201016a10049ae40b583da02d49ae408f805e00a40d981bb074a00541d780d500d625c2017c029005e021669785bc805f16f486182d70d0650cc16e80190b22162c00b802e80eb103c976402f8abe1bbca0885e705e200ac128809309d6123c0178465100e22ac42985a91f1a062c18a8b6d0d263e12015c0170d0d002e0c184990c150026021800880033ab40e480010e7e16ec1c19190800300043a0865b005200042bc859100ea006400580cd0d0216240e4846d0056021452780170bce03da042c0290cb6072400080750d0215e42c88019001600ac93780cd05c61624756846d0572157c0148085011342a420685b4810b127c00b82511d8e179c086402b8b2215e42c48029002a023c04481c5036a4b6c042826b047e1cec1c181cb127205442648433137a0402005c0150086002c9ca88e5064e00ac1c187da819b01d400c82e30392504203ac1c9005207c41ca81f900ea50441fc928d060d01d623681c90cb61344756869b0d8e19e2000c0290002477c09382ed0ce219cc17f8beb27bd000634082e31d5a00a400a865b0b6616f40668193011e0cec0008da700ea10b422587cf27be493c98680d98412132410a40cd819a000606c8383000103361718ead0b7a0cec96d8089011e16cc0c986810052196c6d3844b027200049ef8109038a0054066826b024a09c40e540d98d0200a400a865b0ff20eb4155871b18824f7a000c2e31d5a16f419d81c50112023c2d98193003200a43e787df0b4e1f842d1842d082a03340c1854500024d7203ac38d00e902960ec8f8680eb029435d82e71a1e01d2052c65b28661b8409c80a500ea2afc0078b6080eb1b7c0aa865b1a4a369c21780190d760ae41cb80c905ba31041f780d900ea19041b783d081b33ffc80e8fc710e6405a03ac0d900ea3e1a06cc10d125a148c424885501b21224478839f2005036681485691e7d033600584108193067c05d40c39cc61d0c3588430817b131426d9088815f0ed433e82b500360e9a001c00307b102ae3d28799049902a67a3856f2091020e05480831f0102a6020803d1e79029e053903f05764122053c0a72036133c80f40a789960f8a052c4af070216da042c263043e) (q (ReplayFast.packedGroup 6 0x406c06e8659207e3a44339808f20823e1c02091cb26f6116480782c72076011c2b3871104b2007c13e8789207a0cfc1e8858b0436183c25384fe80eb008c746403fa076008c03d80ab0cb240fc74690410712406c011803f057201d201fd0411f0e406c2b4803f04fa1af42c140759f0e15a409b8e91051a020489c884302b2400c2cb80748157008c06e8e8c80f7054c0238f871d1a197c06e402382a6008c81d807b2082406c2b48137004e00fc08280ab0a2207c40d081c5052605642df84b1083a0be410383f68157406c8208653207615a401381530572002c171827d019a3e1c81e92e5244e021c0f781a126460f4203dc027002a406c00080c302ea0ae4171807b02fe029a011c0230cb6023c33786710156112a011ce0b0392008c15c82cf0a5619d4094880680473e1c80d90410ae60724807862b204e054c4968023021a212431686370c7219d442a8fc9026223c4801839d029e344c1aa84130d9a049a011cf87203624b442888a9104e2124467900f011e410487a85730046409c09f903b020206846b88133026a400c3938129014e075c19f4101a0363e1c807808f208224b442488cf0046409c09f903b10a222a487a8855004e054c080851108ea3f2409d800b11e21c9c1ce83550d964d941e8413f925a214445490f50ae6213c480884910aa009c32b92e50d3a489c0f781a1079e4c8c094810111e20a92011c4b90c56165c011903a827700f416e8fc8815300f47e49003026a0ae474881a901523e1c00586750276406c32b92f30ae616bc820413b878602a409cc00b0cba500a054c03d05ae3f2201ed003078604d415c828f073e00f47488e9b05ce002c01881a9015220840ae855f25fe4f9201ed003073e04d415c82e31f0e00f41be904108da04c61cf901b125a212442a887111e22114813862b207504a632c80bc824f0f448eb864082030b7428840fd88ce12a2008d1bb0cba42e497d801102ce03f43848101022f0d8c05e40fd81fa045c40f8125865614c208bc65d017a1c241b190b902ce004497d91bb02034a349ae40fda5f61974973940281e34cf43bb40b3a33a022612581010b0e163c2bb858d01d61b7c94f850b048603f405985df0fae079412185df0fae43648dd823b043e092401480eb1a1e42fc00591fb14da19ac36380f115ba022428e8b83160e2e943a6835681e303c408b874700fe123418f8fd4822f293403f8b06816703ac08086df0a160a0405981058c6e18bc05e41019c4a46ec2bb858701d6092c8838c790fbe1f443ec8d0f217e04a400885df0855033681d90411f0e03347a040ffa55a24aa068c0d1032a052a07cc5ed163103b658f85f3162103ae32e80dd8ce602f206cc41f0d9503264c48334817b1a2c0058684815321544388c292525020e1f980830ab6102c17784ea814b10a42128427169d0286339808f8b5e002c8ef408ba5ea02b2042c55f0b020eda03bd15b0b59019600583c3149e0952031c00b00521974243405f83a20bac4ac405da042235480c4049837e018c0328202808f403c7488f412036176481d402f8a1a0124325402d860a0c0200cd2630ec900360d8805f2645002e00c82b9008e02f40cd800b00ee00b4006802f002e102c049802b2822179c2b7810d03523e3476381f3019100be1c68084801b0034016c085017a011c01784f6801b006405e800d0fc2022c0058017014e01dc15c805d021a00b2045c08500520054354857901d900b603b80bd002e066c00680471f0e123c72e400d802e021403b800b017a066c023868300321a0415c8029002a1bbc3848701072e00b404186910116003472e8f8d1e62193c26a856f08ca08dc45587891052112c7c4838d026e03747bf400d8dde0ae400c8683017a066c0058077010a0e5c3408029002a1c04384802d01161a441d08017008e24b4006884d0abe02a447f914509aa1e24322408b8d22005c26e8f8b20921aac4969035109a12fc47f82d50c8a1e24225408580ee002c05e819b008e006415c8029002e021404984dd2092362c7a28147097e029c07593192069021600b8077001602f40cd804700320ae4014808f011602840068f4507ae00bc19d8084801b24b442888a90082005c086800d0566077c50940a1802e0ae427585e70775022e04780170032002c03b80bd03360ae4053808b077613aa045c0bd0016005c00c80a7011e01dc15c805301160432047c017003200a400a800b00ee02f40cd80470d061a043778e5d1f1a3e3c01a83150d221a4c34a86491f0a3dc405289dd0dc202e438483a30dce2d9a042c57b0b79013e014804e80ef02140a9800b017a066c023868300320ae4014801704a2060406d901f1f02408474581ef083e194403b9433201606a48ee80a110a24074413844b1e8a056a03bcf810ca207bc745901f02a602ec2c99019098601dc225838300ba413c07f40779f0219440f7901f20463d143c5837900ed021605e819b003200a400b82510302362c79e4053817a066c014802f06760212005c019017a066c0058029265e0942005c029003202f40cd800b0b16014c037d32f0815014e0478053001616242ba855f017a066c02380190572005c02082f108ee2124428884f119e209c454818300de13d40ee80d92052122c74940d98e2214fc2c190f10b7e3152037c04108ca036407c84bf1426) (ReplayFast.packedGroup 6 0x2ddc05283c300c2075414a87710dae107c931800280c30fac1f68b0107c22d6c5bb807101261d3c52180170786018400cc41f003101864928927123e224440e88610926044416980bf00c21dc40444095820a0c02049c3ed07c20fac0388b95163a024c03f8a6081270f0c049850f163a005c5308b7516fe145c1308bb7087206644498b4b1bae219c14882eb0641024e00b83c314c2098421c889b103a139c08840899032222c8e4811080ef0d7c0c48e9e80df46ec05d40419c4a003201ac24b0025007e32f838900ed0016002838d024900161c68011005204140e48005012a079c00f832900820ea40db8106803f0e2401480110e0a005c00f8035020a0724002809503ce1c040c2943702120ff404484eb01260e2c03780570ae612d404181a1110102266c5932f0b263d147c581a505ee043201ac251265e407a00fc10503920044002809503ce005c382802907121794020943707fa007c7c08fff04a2408c81082530e26362c0788f3c803f07240088005012a04140f385e50082042400b87050dde0e2401a8a1303ba007c18a4041801627dc38480110e0200a40828329075206dc22185bd0b760fc413780890a860ec420f84130f0e093201ac0350082397204ac705071205b40bd401f8c52007a002c389012a1c149ae81c9002202840bd86070ce60012050c7050ed5025600580170e0a00440148389020a07240f389a513ba34f40db830301fa00aa044c38b071a1652043c7cf015d0206013853080fb002c0de402180421fa203dc647065901d621a844080db01a40d6405f84f6058a02cc1750e0606b2029d313108602ea028c0cb019e2852025c12f0255012628780b28047005c008919d166e022401140478052036201ec531001900ee433888700bd00e634f86cd0d921ea401d403387f20e541fc83930066005c97d837f068d00ce251803880631fbc35a81f680430fa4311401d8dca0ac4285401b8a1e0222009c017001b0034009801b21863a3200dc0330026008c2ba85a116a2173c8bc8639271e4bbc03683fb0405004e0198021153a00cc01185751e82004c006801d201e02a400d85588043003401980230aea3d04009801d201e02a42ac85a11d1a00340098139003b00747a080311f0e008c00982b90066003480d800b125a2144454838d208243d47468087004100c617080128047008c0188f4100260b5c1708fc9201e0dfc01e4023808e41040118047208200cc2bc919c808f011c00ec01d0065011e0188f41207a15c400982b9001a09f40538e8d007f196406e40318026003400583930062410432d8391280500c61c990c3203600cc2bd903d001a15b401881c10b72006e2d08e8c8027003401980130abe006c8ce8e8c80371684977801b13ee45da018c033001a01ec7464013801a004c7a090c300663a344fb9178802700cc00981a1041e003474880130352403c1c4800d1d22004c0198e8d0aee48a4234812b051a0162009c0470066003474880310026209401f815d026a400c393827f026601240258b1106f20b1a025c033001a15dc74640498ce6168490f86490aba028c2528118808f003474880310026209401f8f8702ba04d48018033008e16842ac85770aea406c03d903d0cb244e481f828d04d1011e006865d1d19004e01f8033008e41042bc871b0046199c5b081750e8a004c04782ff17d5011e7c3884f001a00cc3bb828d08d21164746403f80662a74019800d1d1a197c22c85130176487a019c047006641042c8858d1e82028403a4033808e0034024804b1f0e00cc2c78f410eee0ae4234828c8067012c024903b0e221cac0238033007e3d02019c58b207a00347488f870b52403c80d8033125a007c146823d207d012e39592fb007e0202024c04925f6012442488710e5640ec01f80511e81012642888a90e56011c2af800d1d223e1c01986550092406c01f84651e82162c1b58d270839012632a800d1d2200cc427890110a2209c42488cf20761c44023855f0b1e161c7a08a412079011e81d800d1d220124820871100fa3e1c0198655008e3d0409b856b00962124428884f119e209c480853f02be4bac2df81ef0be21e24307903c8097011c7a0807d1f0e0124820800d0eee0ae41468469007d011e0068e9100fa3e1c0198049208240ec861901b0ace011c801813d00963f2414684f306fa21241cf88cf201e4d2c976404b801a40ec024904100fa430c0239003009607042de404ba036159c7c38e91201e16a474688490592210a023d03b00924104861901b0ace01f400680950cea011c025827d06f60b1a025c27f21860f4417c86590d3e1924390872504e64482023c143218600340258e8d008e01cc9bd828b00a647ec375899c812b4104861901b0ace3e1c0068e91051a0dec807827d01760b9c12c8b130d6a0f2481f4051871e403c028913d070a0b5c80182351f9101f603e808187263d0203ec04925fe00fa024c049233a406a024c45b004700340508e8c801b343c00680231e81003601381bf008a025435981bf0a2201f41718f87008a006c0be841f009240f415c901b001a04342b0856d001640ec188904080fb01240df85110abe163c80d800d05c6144415c807c801b00341b540498b16012203dd01b00f609f401084590c56196405d82e7243d01ee31582c680430cfc01080a6808f)))) (q (q (ReplayFast.packedGroup 6 0xa3c4b9407f94d6047a01dc07100522f3c1ea8aae806b00442f280348063106c003402596922ed45c98bdd225a01d2003c6230052001c1f4802704da1034199808b002e002401d802516fa1adc34b86cb00610096004800704da0fa4199840d004e022c00b803b005201fc7ee86cb05d60094809407f8012143c014807f16922b0c35b86f7120a244c996851e80ff009c28780710052251c1758aaf179e39f41e781a90b762dcc9bf8f368077009c287807100522b7c5a68ab317a22f4c5c086d52832095c0e882eb121a240c73e8fdd107600ec0d491b303e900c6004850f005217bc0138e971fce00240388031152e2de412785f907560e4c26e403180e200a41758b4915062cec12b81a90061001e00b82b9001201c4535844500fe00a45e88adb1726060c276889b1172001c44a8863118620ec287802909ca2ea406785f9089a48ec06084e109c624b43b48e2680ff0024222807114d60ae4287818309ca01fc5678b97064a2e0c3f78aa90bf2021437c8351121a24143b4883b1186218c48980c103f6138418d84631c4e1dda042c7ef0f821b543c78b35126a470c43282e9063101fe28787f704ea10fa004c005001101ee0148b1b008f0e3403c40258d6e2d22004c41f0b32005c023841f004a09940f78011004e002420980ad26ba0a8c1c9839503c606a40b29021013201fa004c04700f6002203fc0290206056c41188251022213c7f7892d1f9e08e47c6407b802e0044013807100f6104c10b821d22da093c01a8aa08013034c08d8017008e009413281ef0022009c038810300f63a5c8108217270e08747a3824f20922a8403f82b30012208c36d93c31022478c0688fef02260b5c7e7407b883e1112023c017008d00960028017004a011e0148047083e4ae4809406d85360f02031c8fb2162044a02ec0172015016608282fc80030e3400083950cb60174a014001811e19d4000402d805a19d4094806c805b00b400580630ff20164385406380c6002c014841f23760234005802923f2018c8dd802d27d20b02000c001103e02ea031c06300f601b600b802d0ff200a48718e2b0019018e3fc806d005a1fe438587e11192002c08b865d00c602ec3638c41002e0f4413b83ee805b013c0168005001600a400880bb03e2041438284151c16151a016c029083e036c00591950cbe1c149ae87050cea023c20a80050836002c00b91950cbe00440828301035e45b4852802d010a042c18190ff0736210c1fd82cc810b001420d800b002e465432f8675011e0044082841f0e0a1c040148301035e45b4852802d010e042c18183b3086609bc1fd8183160e00bca08840b0056102422c80850596096a046c3f70175001e00385c50b82268203dc059001601ec00b8167008101ee046866100f6060c07a807105b20d4c9cc8b2d0a19023603d834d00e2016416f8079280a048436581ab067a1ecc1c589fc80f7023402c807b00f1023614f8059011a011c8ea801301de16942784089813a08bc980801700e2144401483c88103063401483dc80d71c0c036401d845a0abc035801c80ff15bc0ad407b801605fa01ac035021d01de00b83d080bb009c71280170102003201ac2b300b9001e003917e803700d400d86e1030a002c01480fb24fe470c94f8509048a11f40c780b90e3a171c04788c910560e2c2de845901aa165200dc00b00360fc41bc8017001a092c030852c80371fec22180350dbe438c198801b04e6091c14085bb0baa0792030c00b0dca01f200dc6710251006631b8af28013006c20f80ed0036106400d80f90c46006412a867907ea00242414019963e2c7403b801b01f207845808623144201ec070806104c6186c20980170031018658e8b0100c229da03dcb0124a6288203bc6230e8d006e1898abd0bca0ce42fa8b11003601dc3bc899701121b0c382807f007206e403d898324f102263bc83bc80ff005c382800c80ef005c93b803c8037106c0388a7704ae00a458d8b01002e47ac06786b9112e226c46e883b118601fc0e681f502a61d0458e8077101a165424b845b0036137a03fc0291636005c8f5889711ba01c453b90d90a66150c58b818707ba166c3e2920680ef14cc2a192cd162d018600b81ce800f3e7c8f840038826005c1f083c300e2024c00187f5000e10ec44b891f0b3a28d2003c00301260fb400b83e107860984003889310ce0064287806116a62bc470f835703321f1459580e323cd01861e1801704c2001c44b891f0b3900661308007112e247c2ce8261000e224c443889b103a225c42d8b5315e201fc1ab84b305a604443df91ec8007024c1f083ed07d60f0c0388019000601c4521807f1601006628786350332107c5ad874f0c862ddc59a822b172d000e04983ed002e0f841f583c316022d6c3a7800305a2217449180188007024c1f583e116b61d3c5bb83c30006028403b400387d60f845ad83ed16020a4459a800300c202c404a4061851e437ca13400387d60f845ad83ed16020a4459a828f0786005c0388a430126028c0448b77066e000c0308b88814703141418111080a0b4a050c87b12360062044c28505a6217c42e889112461254329876280c303941b0876f00c2022408a822310fa3a7a044d10b1029018611482211d3e37948a0400387d60a3c1f08b5b07da2c041488b35066e2e24049874f138e) (ReplayFast.packedGroup 5 0x9c0188e41091e123478580eb1e1900c6012803a804300c40104009a3760022012c027000e09b420d832e804300e40108027000e00941368062804b01c407b80248063008c00440218072009c014803f0206008432e819d281a1a243318514804301140448017007e009c02e80210d4601a42658030808b00fc1258027005218ec022865d002e402c0338e8880d3402c7c082cb1d150176040803e808b00a40b0921f008900de027803680ab005c01a80270079013602882c50196033c1e98a0e8097064401a92a8807b389401e4045800e174201cc039004e001c095841f009a06ac8ea84f100a900e60138007025600e4025805d072a039c0138007168600dc1f9839306fe009c01f80e92376005c034807500ce394474b80451d0d01d601381031ffe3a2c7e38f3d026a2f7c4098fee80d3009c74c902300cf123c01f405d871200960128059a376017401f8027002e101a025c039004e001c136804a807301540038665097600e42784055849600fa018c071078a002600b8007001a00a40ba8069004e001c85080f512ee002432f8031004e027c0b540458996152a01fc007002500d601a81a1005201ac0058e0b1a1e07c405a8105007e019c33a8097011e011400b935d04a2102c27583010ae6020a01fc0b5020a00a400581f11c1601ac01980b726b900d6014800b013500ce1258183002500c6003812b020a34f2012c007053d0026375835a800f188c01f803305d20024038803114d6009401a803f00660d3400381ab01e60a8419a810505b6467c20a893d282100d600b80270a1e01c4014807b0daa00d45ca8a9b1cd20244a0c872b120e240c03c891f10ce463c19185bb0d322d6a01ac0170a1e00a403a8ecb13c21ae45d54025807e005c019834d05d20024038803114d6001c0d5802917262b6c5e78aaf00ea39a4544889b178620ec02a89dd004a28b45d480351fea08945be85a105522f2202ac07100522abc07982a1066a0a3c362403f80e200c401f82a100a900fe019803f00b101ee5a58b3504be2a0a01fc415000d00ce03f807b002e001c0d591e300620044013850f0052021459a8b950daa39a404894190e56241c358810500f2247c0198b0f1f52048c303803f0ce611845ad83a504f2074a042c017001201c40188a6b0a1e00a403a808513c22d2a042c029002e0024038803114d601d444c89090a1e1bea03dc07f002e001c0d591e30572009c014807b1fba2d24175841516f901fe018807f007700a401d8b9280ff001c0d591e3006201c403f8b3515060f545a5407f800e002403880310a1e105403f8b950daa0f0c00b9419120601545bb8867096e)) (q (ReplayFast.packedGroup 4 0xc07f83fb001e0fd49da400f8052010400d83d31705002600b9319006a000c71f8efb0916004477c40038016000c02183770639000e0018031003200e45af8009006e0052004c0310016006401c861d0dc23a1486f8009001e4b1c02f8014801300240124031806246ec05d86750032002c8ca8105011e197c03581d300721a82018c0650d4900662de800b00320d2c5af8037237600c405d40378016012c13183cd00dd00663708e850d8e013c00580c913124714156804501be3b0c01b8019060101163708e85118d00fe01180ba803f015400f400d80d6003201ec06b105500260b78008803700fc56880c7003500c695291fa801b0e2c0058473218602ec33a800d017a197c0188077004e04b4552882b00c200ca018c0390b7a00360058473218607040d981bb017600cc1e3807d00c201cc24880308007005c002800d0006092a003c00700790106003804c807f001c028400980121a9a01dc00700b500e60038d2e806300241a24029800e0b12013c00701f9009600380d68043001c137401b800e2942001c0150832104c916800700062c0c02040038006006a00ac00701b5002600a8007800e009c0238622800f00fc0038027049603d495180090042146c01f4009804200a401f802500e22b6c067803100b200243124031807e) (q (ReplayFast.packedGroup 3 0x14240828402800300d401f800300d600040d3802a800300340048035007e002c019803b005e002c0078027006a003c01f88430066002400583430096008c000802d034e16c422c8b0717421844036400f8012000c035811d00220036004800b001a0f1c019400d802600d402480ba8013002c00f800300d64d740068009219614d48b689dd038e140401e81eb036e181c11f84130041003601a80090006002c006800f0172432c29a916d13ba03ac33980bb00ae014c00e837521fd0026004800b003e003e001806b26b900260048003001601ac002801f2821002600490cb22da071c0f584f92632103400580350786) (ReplayFast.packedGroup 0 0x17000e01ac004800300020e2400280330bae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33882 : (runProg 6 (evenMask 217) (s33882,get4 s33882 0) p33882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h48 h86 h88 h90 h94 h100 h102 h108 h112 h116 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,(R Z7492 u88 88),(R u1 Z3 1)⟩,⟨(R u94 Z703 94),Z4738,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1481 94),Z5964,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2380,Z6622,Z2380,Z2380⟩⟩,⟨⟨(R u36 Z161 36),Z3578,Z7780,(R u36 Z161 36)⟩,⟨Z864,(R Z4957 u102 102),Z864,Z864⟩,⟨(R Z1813 u100 100),Z6088,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2680 116),Z6789,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z349,Z3823,Z349,Z349⟩,⟨(R Z1074 u86 86),(R (R Z5264 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2016,Z6226,Z2016,Z2016⟩,⟨(R u116 Z2891 116),(R Z6953 u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u15 Z513 15),Z4142,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5704 u48 48) u112 112),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2169,Z6423,Z2169,Z2169⟩,⟨(R u127 Z3164 127),(R Z7205 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3412,(R Z7529 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z726 15),(R (R Z4780 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5995,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2509 49),Z6667,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z948,(R (R (R Z5025 u48 48) u102 102) u112 112),Z948,Z948⟩,⟨Z1896,Z6122,Z1896,Z1896⟩,⟨(R u113 Z2733 113),Z6822,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z392,Z3861,Z392,Z392⟩,⟨Z1150,(R Z5310 u124 124),Z1150,Z1150⟩,⟨(R u36 Z2049 36),Z6286,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2953 113),Z7012,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z565,Z4343,Z565,Z565⟩,⟨Z1344,(R (R (R Z5798 u48 48) u102 102) u112 112),Z1344,Z1344⟩,⟨(R u108 Z2217 108),Z6472,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3214,Z7256,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3462,(R Z7551 u88 88),(R u1 Z45 1)⟩,⟨(R u79 Z747 79),Z4852,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1631,Z6027,Z1631,Z1631⟩,⟨(R u113 Z2535 113),Z6719,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z256,Z3675,Z256,Z256⟩,⟨Z975,(R Z5071 u124 124),Z975,Z975⟩,⟨Z1931,Z6156,Z1931,Z1931⟩,⟨Z2781,Z6899,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1187,(R (R Z5490 u48 48) u112 112),Z1187,Z1187⟩,⟨Z2109,Z6346,Z2109,Z2109⟩,⟨(R u90 Z3010 90),(R Z7088 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u108 Z607 108),Z4522,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1393,(R (R Z5853 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2300,Z6547,Z2300,Z2300⟩,⟨(R u63 Z3238 63),Z7305,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3515,Z7684,(R u1 Z104 1)⟩,⟨(R u15 Z766 15),(R (R (R Z4899 u48 48) u112 112) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1729,Z6062,Z1729,Z1729⟩,⟨(R u113 Z2572 113),Z6754,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z300,Z3735,Z300,Z300⟩,⟨(R u116 Z1011 116),Z5211,(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z1948,Z6195,Z1948,Z1948⟩,⟨(R u127 Z2841 127),Z6925,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4014 u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1248,(R Z5620 u102 102),Z1248,Z1248⟩,⟨Z2141,(R Z6386 u88 88),Z2141,Z2141⟩,⟨(R Z3094 u44 44),Z7169,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4658 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1423 90),(R Z5899 u88 88),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2345,Z6579,Z2345,Z2345⟩,⟨(R u127 Z3258 127),(R Z7402 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3325,(R Z7499 u88 88),(R u1 Z9 1)⟩,⟨(R u94 Z707 94),Z4748,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1493,Z5971,Z1493,Z1493⟩,⟨(R (R Z2395 u102 102) u112 112),Z6627,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩⟩,⟨⟨Z175,Z3591,Z7806,Z175⟩,⟨(R u90 Z904 90),Z4979,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1819 36),Z6099,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6794 u88 88),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z369,Z3829,Z369,Z369⟩,⟨(R u22 Z1080 22),(R Z5282 u102 102),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2027,Z6231,Z2027,Z2027⟩,⟨(R u116 Z2902 116),Z6969,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4174 u48 48) u112 112),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5728 u48 48) u112 112),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u108 Z2174 108),Z6442,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3177,(R Z7209 u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,(R Z7533 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z731 15),(R Z4804 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6002,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z6672,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z952,(R (R Z5032 u48 48) u112 112),Z952,Z952⟩,⟨Z1913,Z6132,Z1913,Z1913⟩,⟨(R u113 Z2744 113),Z6847,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z401,Z3866,Z401,Z401⟩,⟨Z1167,Z5436,Z1167,Z1167⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z6294 u88 88),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z2961,Z7025,Z2961,Z2961⟩⟩,⟨⟨Z579,Z4422,Z579,Z579⟩,⟨Z1364,(R (R (R Z5811 u48 48) u102 102) u112 112),Z1364,Z1364⟩,⟨(R u108 Z2224 108),Z6487,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u94 Z3218 94),Z7268,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,(R Z7562 u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z751 79),(R Z4868 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1659,Z6032,Z1659,Z1659⟩,⟨(R u113 Z2540 113),Z6730,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z262,Z3686,Z262,Z262⟩,⟨Z982,(R (R Z5123 u48 48) u112 112),Z982,Z982⟩,⟨Z1935,Z6166,Z1935,Z1935⟩,⟨(R (R Z2802 u86 86) u102 102),Z6904,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3895,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1192,(R (R Z5503 u48 48) u112 112),Z1192,Z1192⟩,⟨Z2115,(R Z6362 u88 88),Z2115,Z2115⟩,⟨(R u63 Z3019 63),(R Z7094 u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4540 u48 48) u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1401,(R (R Z5863 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2321,Z6556,Z2321,Z2321⟩,⟨(R u63 Z3244 63),(R Z7313 u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3538,Z7744,(R u65 Z118 65)⟩,⟨(R u79 Z789 79),Z4910,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6067,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2577 113),Z6762,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3742,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1023,(R Z5220 u124 124),Z1023,Z1023⟩,⟨Z1980,Z6200,Z1980,Z1980⟩,⟨(R u127 Z2850 127),Z6934,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4036 u48 48) u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1260 u26 26),(R (R Z5628 u48 48) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2145,(R Z6395 u88 88),Z2145,Z2145⟩,⟨(R u63 Z3126 63),Z7178,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4680 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1431 90),Z5931,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2354,Z6588,Z2354,Z2354⟩,⟨(R u127 Z3263 127),(R Z7410 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3352,(R Z7508 u88 88),(R u65 Z20 65)⟩,⟨(R u94 Z711 94),(R (R Z4764 u48 48) u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1530 94),Z5978,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2400 u102 102) u112 112),Z6639,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩⟩,⟨⟨Z184,Z3613,Z7817,Z184⟩,⟨Z922,(R (R Z4987 u48 48) u112 112),Z922,Z922⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6106,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨Z2700,(R Z6799 u88 88),Z2700,Z2700⟩⟩,⟨⟨Z376,Z3842,Z376,Z376⟩,⟨(R u22 Z1088 22),(R (R Z5294 u48 48) u112 112),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u36 Z2031 36),Z6242,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u49 Z2920 49),Z6993,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z544 79),Z4206,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1330 90),(R (R Z5743 u48 48) u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u108 Z2178 108),Z6455,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3202 u30 30),Z7225,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3437,(R Z7539 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z737 15),Z4827,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6007,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z6698,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3645,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z965,(R (R (R Z5052 u48 48) u112 112) u124 124),Z965,Z965⟩,⟨(R Z1922 u102 102),Z6138,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2761,Z6870,Z2761,Z2761⟩⟩,⟨⟨(R Z405 u88 88),Z3875,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1177 u88 88),(R (R Z5450 u48 48) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6303,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R Z2987 u26 26),(R Z7039 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z593,(R (R Z4456 u48 48) u112 112),Z593,Z593⟩,⟨Z1376,(R (R Z5824 u48 48) u112 112),Z1376,Z1376⟩,⟨(R u108 Z2272 108),Z6535,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u94 Z3222 94),Z7281,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,Z7629,(R u65 Z69 65)⟩,⟨(R u79 Z755 79),(R (R Z4874 u102 102) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6038,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6734 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z275,Z3699,Z275,Z275⟩,⟨(R Z995 u52 52),(R (R (R Z5161 u48 48) u102 102) u112 112),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1939,Z6174,Z1939,Z1939⟩,⟨Z2806,Z6909,Z2806,Z2806⟩⟩,⟨⟨Z455,Z3955,Z455,Z455⟩,⟨(R u22 Z1196 22),Z5591,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2122,(R Z6368 u88 88),Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z7136,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4596 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1411,(R (R Z5870 u48 48) u112 112),Z1411,Z1411⟩,⟨Z2329,Z6566,Z2329,Z2329⟩,⟨(R u127 Z3250 127),(R Z7319 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3553,Z7755,(R u65 Z129 65)⟩,⟨Z811,Z4924,Z811,Z811⟩,⟨Z1765,Z6072,Z1765,Z1765⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6767,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3756,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u22 Z1031 22),(R (R Z5243 u48 48) u112 112),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2001,Z6207,Z2001,Z2001⟩,⟨Z2875,Z6944,Z2875,Z2875⟩⟩,⟨⟨Z498,Z4070,Z498,Z498⟩,⟨(R u90 Z1268 90),(R (R Z5643 u48 48) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2155,Z6402,Z2155,Z2155⟩,⟨(R u63 Z3139 63),(R Z7188 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z684,(R (R Z4709 u48 48) u112 112),Z684,Z684⟩,⟨(R Z1445 u124 124),Z5954,(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨Z2358,Z6599,Z2358,Z2358⟩,⟨(R u63 Z3268 63),Z7451,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3394,(R Z7523 u88 88),(R u65 Z24 65)⟩,⟨Z715,Z4771,Z715,Z715⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5990,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6658,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R Z191 u100 100),Z3617,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z938,(R Z5003 u102 102),Z938,Z938⟩,⟨Z1873,(R Z6114 u88 88),Z1873,Z1873⟩,⟨Z2724,(R Z6805 u88 88),Z2724,Z2724⟩⟩,⟨⟨Z380,Z3854,Z380,Z380⟩,⟨(R (R u22 Z1100 22) u30 30),(R (R Z5303 u48 48) u112 112),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2040,Z6263,Z2040,Z2040⟩,⟨(R u113 Z2943 113),Z7000,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4240 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1334 90),(R Z5750 u124 124),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2211 u44 44),Z6462,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u94 Z3210 94),Z7250,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3455,(R Z7545 u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z743 79),(R Z4836 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1627 u30 30),Z6016,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2531 113),Z6713,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3658,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z970,Z5062,Z970,Z970⟩,⟨Z1927,Z6146,Z1927,Z1927⟩,⟨(R u22 Z2769 22),Z6880,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u1 Z420 1),Z3879,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u22 Z1183 22),(R Z5462 u124 124),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2104,Z6334,Z2104,Z2104⟩,⟨Z2997,Z7080,Z2997,Z2997⟩⟩,⟨⟨Z602,(R (R Z4498 u48 48) u112 112),Z602,Z602⟩,⟨Z1388,(R (R Z5834 u48 48) u112 112),Z1388,Z1388⟩,⟨(R (R u108 (R Z2292 u100 100) 108) u124 124),Z6542,(R (R u108 (R Z2292 u100 100) 108) u124 124),(R (R u108 (R Z2292 u100 100) 108) u124 124)⟩,⟨(R u63 Z3233 63),Z7292,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z7651,Z88⟩,⟨(R u15 Z760 15),(R (R Z4885 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6047 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6748,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3706,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1004,(R (R Z5183 u48 48) u112 112),Z1004,Z1004⟩,⟨Z1943,Z6182,Z1943,Z1943⟩,⟨(R u63 Z2826 63),Z6915,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3982,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1202,Z5601,Z1202,Z1202⟩,⟨Z2133,(R Z6376 u88 88),Z2133,Z2133⟩,⟨(R u127 Z3062 127),Z7150,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4612 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1415 u26 26),Z5879,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2340,Z6571,Z2340,Z2340⟩,⟨(R u127 Z3254 127),Z7394,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3561,Z7768,(R u36 Z151 36)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4934,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1791,Z6079,Z1791,Z1791⟩,⟨(R u113 Z2633 113),Z6777,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3773,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1064,Z5255,Z1064,Z1064⟩,⟨Z2007,Z6212,Z2007,Z2007⟩,⟨Z2883,(R Z6949 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4108 u48 48) u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5676 u48 48) u102 102) u112 112),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 Z2165 108),Z6415,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3153 127),Z7195,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4716 u48 48) u112 112) u124 124),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1470 u30 30),Z5959,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2368,Z6606,Z2368,Z2368⟩,⟨(R u127 Z3292 127),Z7472,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R Z7494 u88 88),(R u1 Z4 1)⟩,⟨Z704,Z4740,Z704,Z704⟩,⟨(R u94 Z1482 94),Z5966,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2381,Z6623,Z2381,Z2381⟩⟩,⟨⟨Z162,Z3582,Z7793,Z162⟩,⟨(R u22 Z876 22),(R (R Z4962 u48 48) u112 112),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R Z1814 u100 100),Z6095,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2686 116),Z6791,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z353,Z3826,Z353,Z353⟩,⟨Z1075,Z5265,Z1075,Z1075⟩,⟨Z2019,Z6227,Z2019,Z2019⟩,⟨(R u116 Z2896 116),(R Z6955 u88 88),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u15 Z517 15),Z4144,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R (R Z5721 u48 48) u102 102) u112 112),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2170,Z6426,Z2170,Z2170⟩,⟨(R u127 Z3165 127),(R Z7206 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,(R Z7530 u88 88),(R u65 Z29 65)⟩,⟨(R u15 Z727 15),Z4781,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1553,Z5996,Z1553,Z1553⟩,⟨(R u49 Z2511 49),Z6668,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3633,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z949,(R Z5026 u102 102),Z949,Z949⟩,⟨Z1897,Z6124,Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6827,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z394,Z3862,Z394,Z394⟩,⟨Z1151,Z5311,Z1151,Z1151⟩,⟨(R Z2054 u48 48),Z6287,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u113 Z2955 113),Z7014,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z567,(R (R Z4354 u48 48) u112 112),Z567,Z567⟩,⟨Z1349,(R Z5801 u102 102),Z1349,Z1349⟩,⟨(R u108 Z2218 108),Z6478,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3215,Z7257,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R Z7553 u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z748 79),(R (R Z4855 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u94 Z1644 94),Z6028,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2536 113),Z6725,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u22 Z257 22),Z3677,(R u22 Z257 22),(R u22 Z257 22)⟩,⟨Z976,(R (R Z5098 u48 48) u112 112),Z976,Z976⟩,⟨Z1932,Z6162,Z1932,Z1932⟩,⟨Z2790,Z6901,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1188,Z5494,Z1188,Z1188⟩,⟨Z2110,Z6347,Z2110,Z2110⟩,⟨(R u90 Z3011 90),(R Z7089 u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z608,(R (R Z4537 u48 48) u112 112),Z608,Z608⟩,⟨Z1394,(R (R Z5857 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2301,Z6548,Z2301,Z2301⟩,⟨(R u63 Z3239 63),(R Z7307 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,Z7733,(R u65 Z115 65)⟩,⟨(R u79 Z785 79),(R (R Z4900 u48 48) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1730,Z6063,Z1730,Z1730⟩,⟨(R u113 Z2573 113),Z6756,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3738,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u116 Z1012 116),Z5215,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1950,Z6196,Z1950,Z1950⟩,⟨(R u127 Z2846 127),Z6930,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z486,Z4026,Z486,Z486⟩,⟨(R Z1256 u26 26),(R (R (R Z5621 u48 48) u102 102) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2142,(R Z6387 u88 88),Z2142,Z2142⟩,⟨(R (R Z3095 u44 44) u52 52),Z7173,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4660 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1425,Z5903,Z1425,Z1425⟩,⟨Z2347,Z6580,Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R Z7404 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,(R Z7502 u88 88),(R u1 Z12 1)⟩,⟨Z708,(R Z4749 u124 124),Z708,Z708⟩,⟨Z1499,(R Z5974 u88 88),Z1499,Z1499⟩,⟨(R (R Z2396 u102 102) u112 112),Z6630,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩⟩,⟨⟨Z178,Z3593,Z7807,Z178⟩,⟨(R u90 Z905 90),Z4980,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1822 36),Z6102,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),(R Z6796 u88 88),(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨Z372,Z3830,Z372,Z372⟩,⟨(R u22 Z1082 22),(R (R Z5283 u102 102) u124 124),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2028,Z6234,Z2028,Z2028⟩,⟨(R Z2909 u88 88),Z6972,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4176 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5729,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2175 108),Z6446,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3194,(R Z7211 u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,(R Z7535 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z732 15),(R (R Z4809 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6003,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z6694,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3641,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z960,(R (R Z5043 u48 48) u112 112),Z960,Z960⟩,⟨(R Z1918 u102 102),Z6134,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),Z6861,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3868,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1168,(R (R Z5439 u48 48) u112 112),Z1168,Z1168⟩,⟨(R (R Z2079 u100 100) u102 102),Z6298,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2965,Z7032,Z2965,Z2965⟩⟩,⟨⟨Z586,Z4426,Z586,Z586⟩,⟨Z1366,(R (R (R (R Z5812 u48 48) u102 102) u112 112) u124 124),Z1366,Z1366⟩,⟨(R u108 Z2225 108),Z6490,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u94 Z3219 94),Z7270,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R Z7563 u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z752 79),(R Z4871 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6034,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,Z6731,Z2541,Z2541⟩⟩,⟨⟨(R u22 Z263 22),Z3690,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z984,(R Z5125 u124 124),Z984,Z984⟩,⟨Z1936,Z6167,Z1936,Z1936⟩,⟨(R (R Z2803 u86 86) u102 102),Z6905,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z449 65),Z3903,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1193 22),(R (R (R Z5504 u48 48) u112 112) u124 124),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2116,(R Z6363 u88 88),Z2116,Z2116⟩,⟨(R u63 Z3023 63),Z7129,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z612,Z4542,Z612,Z612⟩,⟨Z1402,(R (R (R Z5864 u48 48) u112 112) u124 124),Z1402,Z1402⟩,⟨Z2326,Z6562,Z2326,Z2326⟩,⟨(R u63 Z3247 63),(R Z7314 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3539,Z7746,(R u65 Z126 65)⟩,⟨(R u79 Z790 79),(R (R Z4917 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6068,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2594,Z6763,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z317 15),Z3745,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u22 Z1025 22),Z5236,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1989,Z6202,Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z6936,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4042 u124 124),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1262 90),(R Z5630 u124 124),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2146,(R Z6396 u88 88),Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z7181,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4694 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1432 90),Z5939,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2355,Z6594,Z2355,Z2355⟩,⟨Z3264,Z7411,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R Z7510 u88 88),(R u65 Z21 65)⟩,⟨Z712,Z4765,Z712,Z712⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5979,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨Z2401,Z6647,Z2401,Z2401⟩⟩,⟨⟨Z188,Z3614,Z7838,Z188⟩,⟨Z924,(R Z4989 u124 124),Z924,Z924⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6107,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u49 Z2706 49),(R Z6800 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z377,Z3847,Z377,Z377⟩,⟨(R u22 Z1089 22),Z5295,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2034,Z6246,Z2034,Z2034⟩,⟨(R u49 Z2921 49),Z6994,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z545 79),Z4210,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5747 u48 48) u112 112),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2179,Z6456,Z2179,Z2179⟩,⟨(R Z3203 u30 30),Z7231,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,(R Z7540 u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z739 15),Z4831,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6008,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z6699,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3647,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z966,(R (R Z5053 u48 48) u112 112),Z966,Z966⟩,⟨Z1923,Z6139,Z1923,Z1923⟩,⟨(R u22 Z2762 22),Z6872,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z406,Z3876,Z406,Z406⟩,⟨(R Z1179 u88 88),(R Z5455 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2083,Z6310,Z2083,Z2083⟩,⟨(R Z2989 u26 26),Z7051,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4462 u124 124),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1381,(R (R Z5828 u48 48) u112 112),Z1381,Z1381⟩,⟨(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),Z6536,(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124)⟩,⟨(R u94 Z3223 94),Z7282,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,Z7646,(R u65 Z70 65)⟩,⟨(R u79 Z757 79),(R Z4875 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6039,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),Z6735,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z284,Z3701,Z284,Z284⟩,⟨(R Z996 u52 52),(R (R Z5168 u48 48) u112 112),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1940,(R Z6178 u88 88),Z1940,Z1940⟩,⟨(R u63 Z2814 63),Z6910,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z459,Z3971,Z459,Z459⟩,⟨(R u22 Z1197 22),(R (R Z5594 u48 48) u112 112),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2125,(R Z6370 u88 88),Z2125,Z2125⟩,⟨(R u127 Z3056 127),Z7137,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4606 u48 48) u102 102) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1412,(R (R (R Z5871 u48 48) u112 112) u124 124),Z1412,Z1412⟩,⟨Z2330,Z6567,Z2330,Z2330⟩,⟨(R u127 Z3251 127),Z7336,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3555,Z7758,(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4926,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1770 36),Z6075,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6769,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3763,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u22 Z1032 22),Z5244,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2002,Z6208,Z2002,Z2002⟩,⟨(R Z2880 u52 52),Z6945,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u90 Z499 90),Z4074,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1271 90),(R (R Z5647 u48 48) u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2156,Z6410,Z2156,Z2156⟩,⟨(R u63 Z3140 63),Z7190,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,(R (R Z4710 u48 48) u112 112),Z689,Z689⟩,⟨Z1447,Z5955,Z1447,Z1447⟩,⟨Z2365,Z6600,Z2365,Z2365⟩,⟨(R u63 Z3269 63),Z7454,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R Z7524 u88 88),(R u65 Z25 65)⟩,⟨(R u94 Z716 94),Z4773,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5991,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6659,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R Z192 u100 100),Z3618,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z939,(R (R Z5008 u48 48) u112 112),Z939,Z939⟩,⟨Z1892,(R Z6115 u88 88),Z1892,Z1892⟩,⟨(R u113 Z2727 113),Z6814,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z383,Z3858,Z383,Z383⟩,⟨(R (R u22 Z1102 22) u30 30),(R (R Z5307 u48 48) u112 112),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R u36 Z2042 36),Z6267,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u113 Z2946 113),Z7007,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4250,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1338 90),(R (R (R Z5792 u48 48) u102 102) u112 112),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2212 u44 44),Z6464,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3211,Z7251,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3456,(R Z7546 u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z744 79),(R (R Z4845 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1628 u30 30),Z6022,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2532 113),Z6714,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z244,Z3661,Z244,Z244⟩,⟨Z971,(R Z5064 u102 102),Z971,Z971⟩,⟨Z1928,Z6147,Z1928,Z1928⟩,⟨Z2770,Z6883,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z423 1),Z3880,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u22 Z1184 22),(R (R (R Z5477 u48 48) u102 102) u112 112),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2105,Z6336,Z2105,Z2105⟩,⟨(R u90 Z3001 90),(R Z7083 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4500 u48 48) u112 112),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1389,(R (R Z5839 u48 48) u112 112),Z1389,Z1389⟩,⟨(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),Z6543,(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124)⟩,⟨(R u63 Z3234 63),(R Z7293 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,Z7658,(R u1 Z91 1)⟩,⟨(R u15 Z761 15),(R (R Z4890 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1712,(R Z6048 u88 88),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6749,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3716,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u116 Z1005 116),(R (R Z5187 u48 48) u112 112),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z1944,Z6183,Z1944,Z1944⟩,⟨(R u127 Z2834 127),Z6916,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z482 u26 26),Z3998,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1207,(R (R Z5604 u48 48) u112 112),Z1207,Z1207⟩,⟨Z2134,(R Z6378 u88 88),Z2134,Z2134⟩,⟨(R u127 Z3063 127),Z7151,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4620 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1418 u26 26),Z5883,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2342,Z6572,Z2342,Z2342⟩,⟨(R u127 Z3255 127),(R Z7398 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z158,Z3572,Z7769,Z158⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4935 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,Z6080,Z1808,Z1808⟩,⟨(R u113 Z2634 113),Z6778,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3774,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1070 u86 86),(R Z5256 u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2009,Z6218,Z2009,Z2009⟩,⟨(R Z2884 u52 52),(R Z6950 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4114 u124 124),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1317 90),(R (R Z5698 u48 48) u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 Z2166 108),Z6416,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3154 127),Z7200,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4718 u48 48) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1471 u30 30),Z5960,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2369 u48 48),Z6607,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3299 127),Z7485,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R Z7495 u88 88),(R u1 Z5 1)⟩,⟨(R u94 Z705 94),(R Z4742 u102 102),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1483 94),Z5967,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2384,Z6624,Z2384,Z2384⟩⟩,⟨⟨Z172,Z3587,Z7801,Z172⟩,⟨(R u22 Z877 22),Z4963,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R Z1815 u100 100),Z6096,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z6792,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨Z365,Z3827,Z365,Z365⟩,⟨(R u22 Z1077 22),(R Z5266 u124 124),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2024,Z6228,Z2024,Z2024⟩,⟨(R u116 Z2897 116),(R Z6957 u88 88),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4146,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1322 90),(R Z5722 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2171,Z6434,Z2171,Z2171⟩,⟨(R u127 Z3166 127),(R Z7207 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,(R Z7531 u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z728 15),(R Z4782 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5998,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6670,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3635,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z950,(R (R Z5027 u102 102) u124 124),Z950,Z950⟩,⟨Z1911,Z6130,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6842,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z397,Z3863,Z397,Z397⟩,⟨Z1153,(R Z5312 u124 124),Z1153,Z1153⟩,⟨Z2066,Z6290,Z2066,Z2066⟩,⟨(R u113 Z2956 113),Z7015,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z576,(R (R Z4355 u48 48) u112 112),Z576,Z576⟩,⟨Z1355,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1355,Z1355⟩,⟨(R u108 Z2219 108),Z6479,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u94 Z3216 94),Z7258,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R Z7555 u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z749 79),Z4856,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u94 Z1645 94),Z6030,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2537 113),Z6727,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3682,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z978,Z5099,Z978,Z978⟩,⟨Z1933,Z6163,Z1933,Z1933⟩,⟨(R Z2800 u102 102),Z6902,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z441 65),Z3885,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1190,(R (R Z5495 u48 48) u112 112),Z1190,Z1190⟩,⟨Z2112,(R Z6350 u88 88),Z2112,Z2112⟩,⟨(R Z3012 u124 124),(R Z7091 u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4538 u48 48) u112 112),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1399,(R (R (R Z5858 u48 48) u112 112) u124 124),Z1399,Z1399⟩,⟨Z2318,Z6554,Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R Z7308 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,Z7741,(R u65 Z116 65)⟩,⟨(R u79 Z786 79),(R Z4901 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1737,Z6064,Z1737,Z1737⟩,⟨(R u113 Z2574 113),Z6757,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3739,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u116 Z1016 116),(R (R Z5218 u48 48) u112 112),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z1977,Z6198,Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R Z6932 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4030,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1257 u26 26),(R Z5622 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2143,(R Z6388 u88 88),Z2143,Z2143⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7174 u88 88),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z657 79),Z4672,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1426,Z5907,Z1426,Z1426⟩,⟨Z2348,Z6586,Z2348,Z2348⟩,⟨(R u127 Z3260 127),(R Z7407 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3328,(R Z7503 u88 88),(R u1 Z18 1)⟩,⟨(R u94 Z709 94),Z4751,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 (R u90 Z1527 90) 94),(R Z5975 u88 88),(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6631,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩⟩,⟨⟨Z179,Z3595,Z7813,Z179⟩,⟨(R Z913 u86 86),(R Z4982 u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u36 Z1825 36),Z6103,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),(R Z6797 u88 88),(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨Z374,Z3831,Z374,Z374⟩,⟨(R u22 Z1083 22),(R (R Z5288 u48 48) u112 112),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2029,Z6235,Z2029,Z2029⟩,⟨Z2912,Z6973,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z539 79),Z4188,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5730 u124 124),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u108 Z2176 108),Z6447,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3200 u30 30),(R Z7213 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨Z35,Z3433,(R Z7537 u88 88),Z35⟩,⟨(R u15 Z734 15),Z4810,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6004,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),Z6695,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z961,(R (R Z5047 u48 48) u112 112),Z961,Z961⟩,⟨(R Z1919 u102 102),Z6135,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2750,Z6862,Z2750,Z2750⟩⟩,⟨⟨(R Z403 u88 88),Z3873,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1171,(R Z5441 u124 124),Z1171,Z1171⟩,⟨(R (R Z2080 u102 102) u112 112),Z6299,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2966,Z7036,Z2966,Z2966⟩⟩,⟨⟨(R Z588 u44 44),Z4450,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1369,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1369,Z1369⟩,⟨Z2229,Z6491,Z2229,Z2229⟩,⟨Z3220,Z7276,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R Z7566 u88 88),(R u65 Z67 65)⟩,⟨(R u79 Z753 79),(R (R (R Z4872 u48 48) u102 102) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6035,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6732,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u22 Z264 22),Z3691,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z987,(R (R Z5134 u48 48) u112 112),Z987,Z987⟩,⟨Z1937,Z6170,Z1937,Z1937⟩,⟨(R (R Z2804 u86 86) u102 102),Z6907,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3927,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1194 22),(R (R Z5505 u48 48) u112 112),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2119,(R Z6364 u88 88),Z2119,Z2119⟩,⟨(R u63 Z3024 63),Z7131,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,(R Z4546 u124 124),Z618,Z618⟩,⟨Z1403,(R (R Z5865 u48 48) u112 112),Z1403,Z1403⟩,⟨Z2327,Z6563,Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R Z7316 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,Z7747,(R u65 Z127 65)⟩,⟨(R u79 Z792 79),(R Z4919 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1762 u100 100),Z6070,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6765 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3746,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u22 Z1026 22),(R Z5238 u102 102),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1990,Z6203,Z1990,Z1990⟩,⟨Z2855,Z6937,Z2855,Z2855⟩⟩,⟨⟨Z496,Z4046,Z496,Z496⟩,⟨(R u90 Z1264 90),(R (R Z5634 u48 48) u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2153,(R Z6398 u88 88),Z2153,Z2153⟩,⟨(R u63 Z3128 63),Z7184,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,(R (R Z4696 u48 48) u112 112),Z669,Z669⟩,⟨(R u90 Z1434 90),Z5947,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2356,Z6595,Z2356,Z2356⟩,⟨(R u63 Z3265 63),Z7432,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,(R Z7511 u88 88),(R u65 Z22 65)⟩,⟨(R u94 Z713 94),(R Z4766 u124 124),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5982,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6648,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R Z189 u100 100),Z3615,Z7839,(R Z189 u100 100)⟩,⟨Z925,Z4991,Z925,Z925⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6110,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u49 Z2707 49),(R Z6802 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z378,Z3848,Z378,Z378⟩,⟨(R u22 Z1092 22),(R Z5296 u124 124),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u36 Z2036 36),Z6254,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2932 49),Z6997,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z550 79),Z4234,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R (R (R Z5748 u48 48) u112 112) u124 124),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2187,Z6458,Z2187,Z2187⟩,⟨Z3208,Z7236,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,(R Z7542 u88 88),(R u1 Z39 1)⟩,⟨(R u15 Z741 15),(R (R Z4834 u48 48) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1606,Z6014,Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z6700,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3651,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z967,Z5055,Z967,Z967⟩,⟨Z1925,Z6143,Z1925,Z1925⟩,⟨Z2767,Z6873,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z414 1),Z3877,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1180 u88 88),(R (R Z5460 u48 48) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2095,Z6323,Z2095,Z2095⟩,⟨(R Z2990 u26 26),(R Z7054 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u108 Z600 108),Z4466,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1382,(R (R Z5832 u48 48) u112 112),Z1382,Z1382⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6539,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3224,Z7288,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,Z7648,(R u65 Z71 65)⟩,⟨Z758,(R (R Z4879 u48 48) u112 112),Z758,Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6042,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z6746,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3703,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z999,(R (R Z5174 u48 48) u112 112),Z999,Z999⟩,⟨Z1941,(R Z6179 u88 88),Z1941,Z1941⟩,⟨(R u63 Z2815 63),Z6911,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z470,Z3974,Z470,Z470⟩,⟨(R u22 Z1198 22),(R Z5599 u102 102),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2130,(R Z6374 u88 88),Z2130,Z2130⟩,⟨(R u127 Z3057 127),Z7146,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4607 u48 48) u102 102) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1413,Z5875,Z1413,Z1413⟩,⟨Z2338,Z6568,Z2338,Z2338⟩,⟨(R u127 Z3252 127),Z7366,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z139,Z3559,Z7764,Z139⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4928 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1771 36),Z6076,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6772,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u79 Z335 79),Z3765,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1037,(R Z5245 u124 124),Z1037,Z1037⟩,⟨Z2004,Z6210,Z2004,Z2004⟩,⟨(R Z2881 u52 52),(R Z6946 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z500,Z4078,Z500,Z500⟩,⟨Z1273,(R (R (R Z5648 u48 48) u112 112) u124 124),Z1273,Z1273⟩,⟨(R u108 Z2163 108),Z6411,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3151 127),Z7192,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4712 u48 48) u112 112),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1464,Z5956,Z1464,Z1464⟩,⟨Z2366,Z6603,Z2366,Z2366⟩,⟨(R u63 Z3271 63),Z7459,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3397,(R Z7525 u88 88),(R u65 Z26 65)⟩,⟨(R u94 Z717 94),(R Z4775 u102 102),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1542 94),Z5992,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6660,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R Z193 u100 100),Z3619,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z940,Z5009,Z940,Z940⟩,⟨Z1893,(R Z6116 u88 88),Z1893,Z1893⟩,⟨(R u113 Z2731 113),Z6816,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z386,Z3859,Z386,Z386⟩,⟨Z1129,(R (R (R Z5308 u48 48) u112 112) u124 124),Z1129,Z1129⟩,⟨(R u36 Z2043 36),Z6271,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u113 Z2947 113),Z7009,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4318,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1341,(R Z5793 u102 102),Z1341,Z1341⟩,⟨(R Z2214 u44 44),Z6468,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u94 Z3212 94),Z7253,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3458,(R Z7548 u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z745 79),(R Z4850 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1629 u30 30),Z6023,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2533 113),Z6716,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z247,Z3665,Z247,Z247⟩,⟨Z972,(R (R Z5069 u48 48) u112 112),Z972,Z972⟩,⟨Z1929,Z6154,Z1929,Z1929⟩,⟨(R u22 Z2773 22),Z6884,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u1 Z426 1),Z3881,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u22 Z1185 22),(R Z5478 u102 102),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2107,Z6342,Z2107,Z2107⟩,⟨Z3008,(R Z7085 u88 88),Z3008,Z3008⟩⟩,⟨⟨Z605,Z4512,Z605,Z605⟩,⟨Z1390,(R (R Z5843 u48 48) u112 112),Z1390,Z1390⟩,⟨(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),Z6544,(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124)⟩,⟨(R u63 Z3235 63),Z7294,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,Z7674,(R u1 Z92 1)⟩,⟨(R u15 Z763 15),(R (R Z4894 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1723 36),Z6050,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6750 u88 88),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3719,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u116 Z1006 116),(R (R (R Z5188 u48 48) u112 112) u124 124),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1946,Z6186,Z1946,Z1946⟩,⟨(R u127 Z2837 127),Z6917,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4002,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1235,Z5605,Z1235,Z1235⟩,⟨Z2135,(R Z6379 u88 88),Z2135,Z2135⟩,⟨(R Z3068 u124 124),Z7159,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4634 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1421 90),Z5887,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2343,Z6574,Z2343,Z2343⟩,⟨(R u127 Z3256 127),(R Z7399 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3574,Z7770,(R u36 Z159 36)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4953,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1809,Z6086,Z1809,Z1809⟩,⟨(R u113 Z2635 113),(R Z6779 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3805,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1071 u86 86),(R Z5259 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2010,Z6219,Z2010,Z2010⟩,⟨(R Z2885 u52 52),(R Z6951 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z507,Z4122,Z507,Z507⟩,⟨(R u90 Z1318 90),(R (R Z5702 u48 48) u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2167,Z6418,Z2167,Z2167⟩,⟨(R u127 Z3162 127),(R Z7202 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4720 u48 48) u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 Z1478 94),Z5962,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2370 u48 48),Z6608,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7489 u88 88),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3324,(R Z7497 u88 88),(R u1 Z6 1)⟩,⟨Z706,(R (R Z4747 u48 48) u112 112),Z706,Z706⟩,⟨Z1491,Z5970,Z1491,Z1491⟩,⟨Z2393,Z6626,Z2393,Z2393⟩⟩,⟨⟨Z173,Z3589,Z7804,Z173⟩,⟨(R Z888 u26 26),(R Z4964 u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1817,Z6098,Z1817,Z1817⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z6793 u88 88),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z366,Z3828,Z366,Z366⟩,⟨(R u22 Z1079 22),(R (R (R Z5281 u48 48) u102 102) u112 112),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2025,Z6230,Z2025,Z2025⟩,⟨Z2899,(R Z6958 u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u15 Z519 15),(R Z4156 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1324 90),(R (R Z5723 u102 102) u124 124),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2173 108),Z6436,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3175,(R Z7208 u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,(R Z7532 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z730 15),Z4802,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5999,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6671,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3637,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z951,(R Z5028 u102 102),Z951,Z951⟩,⟨Z1912,Z6131,Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6844,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3864,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1154,Z5432,Z1154,Z1154⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6291,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2958 113),Z7020,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z577,(R (R Z4356 u48 48) u112 112),Z577,Z577⟩,⟨Z1356,(R (R (R Z5807 u48 48) u102 102) u112 112),Z1356,Z1356⟩,⟨(R u108 Z2223 108),Z6486,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3217,Z7263,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R Z7556 u88 88),(R u65 Z64 65)⟩,⟨(R u79 Z750 79),(R Z4857 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1657 u88 88),Z6031,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2538 113),Z6729,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3683,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z981,Z5116,Z981,Z981⟩,⟨Z1934,Z6164,Z1934,Z1934⟩,⟨(R Z2801 u86 86),(R Z6903 u88 88),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z446 65),Z3886,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1191,(R (R Z5499 u48 48) u112 112),Z1191,Z1191⟩,⟨Z2113,(R Z6354 u88 88),Z2113,Z2113⟩,⟨Z3018,(R Z7093 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4539 u48 48) u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1400,(R (R Z5859 u48 48) u112 112),Z1400,Z1400⟩,⟨Z2319,Z6555,Z2319,Z2319⟩,⟨(R u63 Z3242 63),(R Z7310 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3536,Z7742,(R u65 Z117 65)⟩,⟨(R u79 Z787 79),Z4908,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6066,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2575 113),Z6760,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3741,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1017 u88 88),Z5219,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1978,Z6199,Z1978,Z1978⟩,⟨(R u127 Z2849 127),Z6933,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z489,(R (R Z4034 u48 48) u112 112),Z489,Z489⟩,⟨(R Z1259 u26 26),(R (R Z5623 u102 102) u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2144,(R Z6394 u88 88),Z2144,Z2144⟩,⟨(R (R Z3097 u44 44) u52 52),Z7176,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4678 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1428,Z5915,Z1428,Z1428⟩,⟨Z2353,Z6587,Z2353,Z2353⟩,⟨(R u127 Z3261 127),(R Z7409 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3351,(R Z7505 u88 88),(R u65 Z19 65)⟩,⟨Z710,Z4757,Z710,Z710⟩,⟨(R u94 Z1529 94),(R Z5976 u88 88),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2399 u102 102),Z6632,(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z181,Z3596,Z7814,Z181⟩,⟨Z917,Z4984,Z917,Z917⟩,⟨(R u36 Z1831 36),Z6104,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),(R Z6798 u88 88),(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨Z375,Z3832,Z375,Z375⟩,⟨(R u22 Z1086 22),(R Z5290 u124 124),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2030,(R Z6238 u88 88),Z2030,Z2030⟩,⟨(R u49 Z2917 49),Z6980,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z543 79),Z4202,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1328 90),(R (R Z5739 u48 48) u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2177 108),Z6454,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3201 u30 30),(R Z7214 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,(R Z7538 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z735 15),(R Z4811 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6006,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z6696,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z964,(R (R Z5051 u48 48) u112 112),Z964,Z964⟩,⟨(R Z1920 u102 102),Z6136,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2753,Z6867,Z2753,Z2753⟩⟩,⟨⟨(R Z404 u88 88),Z3874,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1176 u88 88),Z5447,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6302,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z2977,Z7038,Z2977,Z2977⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4454 u48 48) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1375,(R (R Z5819 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2241,Z6534,Z2241,Z2241⟩,⟨(R u94 Z3221 94),Z7279,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,Z7591,(R u65 Z68 65)⟩,⟨(R u79 Z754 79),(R Z4873 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6036,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),Z6733,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3697,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z994 u52 52),(R (R Z5144 u48 48) u112 112),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1938,Z6171,Z1938,Z1938⟩,⟨(R (R Z2805 u86 86) u102 102),Z6908,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3931,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1195 22),Z5587,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2121,(R Z6366 u88 88),Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z7133,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4592 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1404,(R (R (R Z5869 u48 48) u112 112) u124 124),Z1404,Z1404⟩,⟨Z2328,Z6564,Z2328,Z2328⟩,⟨(R u127 Z3249 127),(R Z7318 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,Z7752,(R u65 Z128 65)⟩,⟨(R Z810 u112 112),Z4922,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1763 u102 102),Z6071,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6766,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u79 Z328 79),Z3747,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u22 Z1027 22),Z5240,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1993,Z6206,Z1993,Z1993⟩,⟨Z2859,Z6939,Z2859,Z2859⟩⟩,⟨⟨(R u90 Z497 90),Z4054,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1265 90),(R (R Z5639 u48 48) u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2154,(R Z6399 u88 88),Z2154,Z2154⟩,⟨(R u63 Z3137 63),Z7186,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z671,Z4708,Z671,Z671⟩,⟨Z1437,Z5951,Z1437,Z1437⟩,⟨Z2357,Z6596,Z2357,Z2357⟩,⟨(R u63 Z3266 63),Z7446,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3393,(R Z7522 u88 88),(R u65 Z23 65)⟩,⟨(R u94 Z714 94),Z4769,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1536 94),Z5984,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6652,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R Z190 u100 100),Z3616,Z7851,(R Z190 u100 100)⟩,⟨Z926,(R (R Z4998 u48 48) u112 112),Z926,Z926⟩,⟨Z1871,Z6112,Z1871,Z1871⟩,⟨(R u49 Z2719 49),(R Z6804 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z379,Z3849,Z379,Z379⟩,⟨(R u22 Z1095 22),(R (R Z5299 u48 48) u112 112),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u36 Z2037 36),Z6255,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2940 113),Z6999,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4238 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z5749 u48 48) u112 112),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2189,Z6460,Z2189,Z2189⟩,⟨Z3209,Z7249,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3454,(R Z7544 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z742 79),Z4835,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1623,Z6015,Z1623,Z1623⟩,⟨(R u113 Z2530 113),Z6711,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3654,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z969,Z5060,Z969,Z969⟩,⟨Z1926,Z6144,Z1926,Z1926⟩,⟨(R u22 Z2768 22),Z6879,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u1 Z415 1),Z3878,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1181,Z5461,Z1181,Z1181⟩,⟨Z2096,Z6326,Z2096,Z2096⟩,⟨(R Z2991 u26 26),(R Z7068 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u108 Z601 108),Z4470,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1387,(R (R (R Z5833 u48 48) u112 112) u124 124),Z1387,Z1387⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),Z6540,(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,⟨(R u63 Z3232 63),Z7289,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z87,Z3500,Z7650,Z87⟩,⟨(R u15 Z759 15),Z4880,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6046 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z6747,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3704,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u116 Z1000 116),(R (R Z5179 u48 48) u112 112),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1942,(R Z6180 u88 88),Z1942,Z1942⟩,⟨(R u63 Z2820 63),Z6913,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z472,Z3978,Z472,Z472⟩,⟨Z1199,Z5600,Z1199,Z1199⟩,⟨Z2131,(R Z6375 u88 88),Z2131,Z2131⟩,⟨(R u127 Z3061 127),Z7148,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4608 u48 48) u102 102) u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1414,Z5878,Z1414,Z1414⟩,⟨Z2339,Z6570,Z2339,Z2339⟩,⟨(R u127 Z3253 127),Z7381,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z141,Z3560,Z7765,Z141⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4933 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1772 36),Z6078,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2632 113),Z6775,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3771,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1063,(R (R Z5254 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2006,Z6211,Z2006,Z2006⟩,⟨(R Z2882 u52 52),(R Z6947 u88 88),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4106 u48 48) u112 112),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1287,(R (R Z5659 u48 48) u112 112),Z1287,Z1287⟩,⟨(R u108 Z2164 108),Z6414,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3152 127),Z7193,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R (R Z4714 u48 48) u112 112) u124 124),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1465,Z5958,Z1465,Z1465⟩,⟨Z2367,Z6604,Z2367,Z2367⟩,⟨(R u63 Z3273 63),Z7464,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3399,(R Z7527 u88 88),(R u65 Z27 65)⟩,⟨Z719,Z4777,Z719,Z719⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5994,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6666,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨Z194,Z3620,Z194,Z194⟩,⟨Z941,(R Z5010 u124 124),Z941,Z941⟩,⟨Z1894,Z6118,Z1894,Z1894⟩,⟨(R u113 Z2732 113),Z6817,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z390,Z3860,Z390,Z390⟩,⟨Z1130,(R (R Z5309 u48 48) u112 112),Z1130,Z1130⟩,⟨Z2046,Z6279,Z2046,Z2046⟩,⟨(R u113 Z2952 113),Z7010,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z562,Z4324,Z562,Z562⟩,⟨Z1343,(R Z5797 u102 102),Z1343,Z1343⟩,⟨Z2215,Z6470,Z2215,Z2215⟩,⟨(R u94 Z3213 94),Z7255,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,(R Z7550 u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z746 79),Z4851,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1630 u30 30),Z6026,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2534 113),(R Z6717 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3666,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z973,Z5070,Z973,Z973⟩,⟨Z1930,Z6155,Z1930,Z1930⟩,⟨Z2774,(R Z6887 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u22 Z1186 22),(R (R Z5484 u48 48) u112 112),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2108,Z6343,Z2108,Z2108⟩,⟨(R u90 Z3009 90),(R Z7086 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4518 u102 102),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1392,(R (R Z5847 u48 48) u112 112),Z1392,Z1392⟩,⟨Z2295,Z6546,Z2295,Z2295⟩,⟨(R u63 Z3237 63),Z7295,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3514,Z7677,(R u1 Z100 1)⟩,⟨(R u15 Z764 15),(R (R Z4898 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1724 36),Z6054,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6752,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3722,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1010,(R (R Z5189 u48 48) u112 112),Z1010,Z1010⟩,⟨Z1947,Z6194,Z1947,Z1947⟩,⟨(R u127 Z2840 127),(R Z6918 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4006,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1247,(R Z5606 u124 124),Z1247,Z1247⟩,⟨Z2136,(R Z6380 u88 88),Z2136,Z2136⟩,⟨(R (R Z3092 u44 44) u52 52),Z7162,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4636 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1422 90),Z5895,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2344,Z6575,Z2344,Z2344⟩,⟨(R u127 Z3257 127),(R Z7401 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3575,Z7775,(R u36 Z160 36)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4955,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1812 u100 100),Z6087,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2636 113),Z6786,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3813,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1072 u86 86),Z5261,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2015,Z6220,Z2015,Z2015⟩,⟨(R u116 Z2886 116),(R Z6952 u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R (R Z5703 u48 48) u112 112) u124 124),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2168,Z6422,Z2168,Z2168⟩,⟨(R u127 Z3163 127),(R Z7203 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z702,Z4736,Z702,Z702⟩,⟨(R u94 Z1479 94),Z5963,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2371 u48 48),Z6615,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3317,(R Z7491 u88 88),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33882 ok33882)
