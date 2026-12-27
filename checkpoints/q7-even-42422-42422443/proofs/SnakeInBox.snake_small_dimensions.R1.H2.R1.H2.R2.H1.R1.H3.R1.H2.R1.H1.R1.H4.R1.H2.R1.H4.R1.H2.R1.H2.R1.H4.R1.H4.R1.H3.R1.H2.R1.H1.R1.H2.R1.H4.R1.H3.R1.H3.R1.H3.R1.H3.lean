import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s35666 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473755) (lf 1062926485121531916) (lf 57349)) (node (lf 128105521160359) (lf 8855256889685120040976) (lf 9003074078436385194076) (lf 128105521160359)) (node (lf 7852433429) (lf 100063880249398) (lf 7852433429) (lf 7852433429)) (node (lf 7718199347) (lf 1004411579695415334) (lf 7718199347) (lf 7718199347))) (node (node (lf 11342520453) (lf 819744752043212816) (lf 8117369114535909539860) (lf 11342520453)) (node (lf 1515669) (lf 95661806960668) (lf 1515669) (lf 1515669)) (node (lf 68725718605853) (lf 954876376337989708) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775456441) (lf 945860937054306354) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 720655664502898824) (lf 963877534318641198) (lf 9002920928561263624234) (lf 720655664502898824)) (node (lf 1613893) (lf 95668786921518) (lf 1613893) (lf 1613893)) (node (lf 958565) (lf 1117015861212676192) (lf 958565) (lf 958565)) (node (lf 8657969249) (lf 1004423676739420234) (lf 8657969249) (lf 8657969249))) (node (node (lf 10478164982626875818004) (lf 963886881576763476) (lf 8707908135768241799218) (lf 10478164982626875818004)) (node (lf 12249124504285601153092) (lf 7822239238048180518958) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726091) (lf 891817738975625228) (lf 15906726091) (lf 15906726091)) (node (lf 3244337) (lf 8707628889501600137224) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3342691) (lf 8560172032700990390284) (lf 1204363)) (node (lf 129204361715851) (lf 1116971880478670864) (lf 129204361715851) (lf 129204361715851)) (node (lf 990909030104334484) (lf 131948912050234) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727597867109) (lf 1004400584847409194) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13624500363) (lf 1116982327450206224) (lf 8707745989688981749780) (lf 13624500363)) (node (lf 135802102669479) (lf 136347495383068) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034196186) (lf 1008926169741606988) (lf 15034196186) (lf 15034196186)) (node (lf 8255332411) (lf 1044940129259290680) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161207443) (lf 1080971125167358006) (lf 1098979471933243440) (lf 14161207443)) (node (lf 98531217821735768159698950) (lf 136350717116474) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798663) (lf 1004396184519131144) (lf 7986798663) (lf 7986798663)) (node (lf 3178761) (lf 1062964968028889170) (lf 3178761) (lf 3178761))) (node (node (lf 1269903) (lf 1080987066810892384) (lf 8560280143281303289912) (lf 1269903)) (node (lf 1695889) (lf 1116988373153087534) (lf 1695889) (lf 1695889)) (node (lf 13429788193594314408012) (lf 1098955282677751820) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3375425) (lf 7748434226463977652232) (lf 3375425) (lf 3375425)))) (node (node (node (lf 565253) (lf 3539313) (lf 8560280119092047478796) (lf 565253)) (node (lf 91277957943850287122169870) (lf 8043735258429244735504) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8120967255) (lf 136347764326458) (lf 8120967255) (lf 8120967255)) (node (lf 2023543) (lf 1098971775352168490) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 117660831105052) (lf 8707908119275567382548) (lf 3154255887)) (node (lf 16711622839) (lf 136347495530524) (lf 16711622839) (lf 16711622839)) (node (lf 1153045214564941984) (lf 8265123242996786741326) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056879) (lf 990899676537126980) (lf 1056879) (lf 1056879))) (node (node (lf 450583) (lf 123156241842240) (lf 1098989367538040880) (lf 450583)) (node (lf 1908873) (lf 131952670539852) (lf 1908873) (lf 1908873)) (node (lf 13282196226605860044900) (lf 945860934235734024) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293461) (lf 1062977070374420584) (lf 3293461) (lf 3293461))) (node (node (lf 4362346513) (lf 1116971880478375952) (lf 8560235113882099269700) (lf 4362346513)) (node (lf 102158438002440724053245970) (lf 8265096203806836424750) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 882786897200971796) (lf 16175194287) (lf 16175194287)) (node (lf 3260743) (lf 8117450172732132589576) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10134560903) (lf 3506557) (lf 8707628896098669903892) (lf 10134560903)) (node (lf 1466419) (lf 1080943083728535568) (lf 1466419) (lf 1466419)) (node (lf 138003542139083) (lf 1080980466318344256) (lf 138003542139083) (lf 138003542139083)) (node (lf 9150697582724241866934) (lf 120959097602096) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 26939175854093) (lf 123156577935456) (lf 9002893904764476096550) (lf 26939175854093)) (node (lf 1564847) (lf 119855089664028) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 9150593983432754987092) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 1004418178912763974) (lf 2056415) (lf 2056415))) (node (node (lf 270345) (lf 123158389325900) (lf 8560172053591711318066) (lf 270345)) (node (lf 129207314768011) (lf 1008923975550238806) (lf 129207314768011) (lf 129207314768011)) (node (lf 15638241449) (lf 860268902083624972) (lf 15638241449) (lf 15638241449)) (node (lf 3195173) (lf 6272559592575707807752) (lf 3195173) (lf 3195173))) (node (node (lf 1324114369164197927) (lf 783705503892357136) (lf 9003002008747719229510) (lf 1324114369164197927)) (node (lf 1744981) (lf 100060658876470) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323209264) (lf 1044957719029415956) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3490127) (lf 7231790286609372577804) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155655) (lf 3244381) (lf 9002812825677532119052) (lf 155655)) (node (lf 127555698237606) (lf 79169937948688) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327135043605) (lf 9150539923744552026166) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 1004418176765280294) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885787659) (lf 107212047908880) (lf 7305739396888977145876) (lf 2885787659)) (node (lf 134152768077972) (lf 963865983540641820) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725987057741) (lf 1080977167783411788) (lf 68725987057741) (lf 68725987057741)) (node (lf 141303956185273) (lf 1062954527366152242) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3422724115) (lf 1080959579020197934) (lf 945853783786012720) (lf 3422724115)) (node (lf 11953940565910645915652) (lf 927841590071377974) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 107764958093380) (lf 15638241477) (lf 15638241477)) (node (lf 17249018081) (lf 1062960575552520266) (lf 17249018081) (lf 17249018081))) (node (node (lf 270363) (lf 1080980471888609364) (lf 7453367412465659838520) (lf 270363)) (node (lf 1695823) (lf 95661807058990) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 1004413776973873164) (lf 16846250187) (lf 16846250187)) (node (lf 3309875) (lf 882780298319101960) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1597587) (lf 3260777) (lf 8117459182130410602508) (lf 1597587)) (node (lf 15906201741) (lf 963849490866470928) (lf 15906201741) (lf 15906201741)) (node (lf 1761367) (lf 117653516156986) (lf 1761367) (lf 1761367)) (node (lf 13724936103172250681428) (lf 1004410480452206634) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 42332338626571) (lf 11275624476) (lf 8707754996888236507156) (lf 42332338626571)) (node (lf 7010591510958326464662) (lf 117653516058652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 1080987063388209228) (lf 794719) (lf 794719)) (node (lf 138004951548122) (lf 1098983324787834936) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 7748434236364146507923) (lf 13086752826) (lf 990899676335603760) (lf 7748434236364146507923)) (node (lf 15503909063) (lf 116559507521600) (lf 15503909063) (lf 15503909063)) (node (lf 15638257863) (lf 860285394489851912) (lf 15638257863) (lf 15638257863)) (node (lf 3178765) (lf 1099000918718709842) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 123158389555296) (lf 9003074058645175894072) (lf 1826967)) (node (lf 1974497) (lf 963865983540887598) (lf 1974497) (lf 1974497)) (node (lf 16175177957) (lf 860280997248581652) (lf 16175177957) (lf 16175177957)) (node (lf 3506497) (lf 9002812823478508863496) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000375941) (lf 3309941) (lf 9003074034455920082956) (lf 10000375941)) (node (lf 131403384938639) (lf 954842294161932304) (lf 131403384938639) (lf 131403384938639)) (node (lf 794709) (lf 119852807848000) (lf 794709) (lf 794709)) (node (lf 7986896951) (lf 107756703440944) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301985295) (lf 131952334995484) (lf 828753594659766310) (lf 5301985295)) (node (lf 32439015923739) (lf 1080977167783411740) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 9150666037728258162766) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 1044957722250641476) (lf 1007711) (lf 1007711))) (node (node (lf 12282159251) (lf 131954482479168) (lf 1044956066809086000) (lf 12282159251)) (node (lf 58829174317131) (lf 963883581229940814) (lf 58829174317131) (lf 58829174317131)) (node (lf 1621361844068098148) (lf 990866691188293640) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391773) (lf 1099008059235991647) (lf 3391773) (lf 3391773))) (node (node (lf 15033704592) (lf 92368640884752) (lf 8707854102468317904964) (lf 15033704592)) (node (lf 133605092925651) (lf 8043744282121173909550) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040911023) (lf 1004411578487455764) (lf 16040911023) (lf 16040911023)) (node (lf 3195211) (lf 8560181037701221892104) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 891794094777827348) (lf 13355835527)) (node (lf 1378164161762451474) (lf 11274764316) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 9224371956933029675210) (lf 1080981565829988416) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8121147497) (lf 127550328922160) (lf 8121147497) (lf 8121147497))) (node (node (lf 26940249612301) (lf 819750800632234030) (lf 8117369126630537445418) (lf 26940249612301)) (node (lf 11806492703664705568800) (lf 1117024657037197340) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990851) (lf 8265123247394833252438) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 1044943978019749958) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 136352529055820) (lf 7748524321546269409330) (lf 3959660571)) (node (lf 1053962173196812426) (lf 1008926174573494362) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712016041) (lf 1004393985764278284) (lf 16712016041) (lf 16712016041)) (node (lf 3326245) (lf 7231790284410349322248) (lf 3326245) (lf 3326245))) (node (node (lf 96218610196615) (lf 7822203192758487072784) (lf 8707809069770579001418) (lf 96218610196615)) (node (lf 5704933397) (lf 100060658925622) (lf 5704933397) (lf 5704933397)) (node (lf 141303419347177) (lf 1098983322371915796) (lf 141303419347177) (lf 141303419347177)) (node (lf 3227987) (lf 9002677717688710758412) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 8117396131735627300876) (lf 1138821)) (node (lf 127555698237576) (lf 79173159174160) (lf 127555698237576) (lf 127555698237576)) (node (lf 134704470319301) (lf 9150666024534118629430) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315731) (lf 1044926379995160614) (lf 16846315731) (lf 16846315731))) (node (node (lf 9597722763) (lf 927848735286345744) (lf 8560117993903508357140) (lf 9597722763)) (node (lf 65424767508531) (lf 95665833492508) (lf 65424767508531) (lf 65424767508531)) (node (lf 51132995575837) (lf 1008922871206674508) (lf 51132995575837) (lf 51132995575837)) (node (lf 1121531563521933496) (lf 882806688410271800) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5570256915) (lf 1116988373153112110) (lf 1098976173398310960) (lf 5570256915)) (node (lf 15369543813) (lf 1116992774421282870) (lf 15369543813) (lf 15369543813)) (node (lf 1099008067021611204) (lf 630578720997998600) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3187075) (lf 1098989367538212938) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 1008923977362178134) (lf 8707746009480191049784) (lf 188431)) (node (lf 13893198023) (lf 1080959575597203502) (lf 13893198023) (lf 13893198023)) (node (lf 1941613) (lf 1044912086343737356) (lf 1941613) (lf 1941613)) (node (lf 3506487) (lf 990866690986606600) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 7748542315054057996300) (lf 1409359877)) (node (lf 26941189349415) (lf 1116971880478769168) (lf 26941189349415) (lf 26941189349415)) (node (lf 118211661586583) (lf 954876376337989690) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320661) (lf 1004413778987139114) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9887797105876965343236) (lf 10939269148) (lf 8707773011286746021908) (lf 9887797105876965343236)) (node (lf 9076653868811560468630) (lf 136347495432220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 131949717749836) (lf 1843423) (lf 1843423)) (node (lf 68727329366109) (lf 891820484734795844) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5704491029) (lf 123158389325882) (lf 909835981346619440) (lf 5704491029)) (node (lf 15637995717) (lf 131952670539840) (lf 15637995717) (lf 15637995717)) (node (lf 16577781959) (lf 882780300131205128) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 1062970471157170268) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 92368640638992) (lf 8707755023276515573828) (lf 1318945)) (node (lf 131956429406352) (lf 1116988373153185838) (lf 131956429406352) (lf 131956429406352)) (node (lf 7584211047) (lf 122605479002132) (lf 7584211047) (lf 7584211047)) (node (lf 3195205) (lf 7748461248061741924360) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3449251) (lf 9002758786880050085908) (lf 1105927)) (node (lf 1071961176664227982) (lf 963849493416689680) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794139) (lf 8322121792) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 108864469516336) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 13087244316) (lf 1062940778772693030) (lf 11745222795)) (node (lf 11585104751532957909018) (lf 1008922871206674460) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892581) (lf 8265105231896812109908) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 1098986074036666436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429905047) (lf 8322048064) (lf 1099005860212703280) (lf 14429905047)) (node (lf 99740291233317385855918146) (lf 1117005968560816206) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712016103) (lf 1044909887320743944) (lf 16712016103) (lf 16712016103)) (node (lf 3522845) (lf 6567671468958578475016) (lf 3522845) (lf 3522845))) (node (node (lf 2392068) (lf 954855489643642896) (lf 9003074065242245660740) (lf 2392068)) (node (lf 133605361377491) (lf 8855419035764380090414) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129856946281) (lf 945860935041040404) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342667) (lf 8560280116893024223240) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 3539327) (lf 1044916484390125588) (lf 1122313)) (node (lf 16308920467) (lf 116559507521564) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956382669815962) (lf 1117012562409111616) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528306077753) (lf 882803388063408178) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035244966473436872716) (lf 95662008434734) (lf 7453313361573549899818) (lf 10035244966473436872716)) (node (lf 565315) (lf 95668786429998) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 8855446079352376918102) (lf 7315726437) (lf 7315726437)) (node (lf 2105473) (lf 1062972120894373958) (lf 2105473) (lf 2105473))) (node (node (lf 6107389979) (lf 963883583041880142) (lf 9002902918560800620594) (lf 6107389979)) (node (lf 42336231399437) (lf 1080987067146436704) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 860285394758287372) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 8707529810309797806088) (lf 3162411) (lf 3162411))) (node (node (lf 100617059360903) (lf 8855220860888101011472) (lf 8707908148962381332554) (lf 100617059360903)) (node (lf 64327135158341) (lf 1080963973643763766) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731837160) (lf 122606686961702) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3178841) (lf 801717702841729036) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 7305793435686459179020) (lf 1138823)) (node (lf 1342130966965346314) (lf 963849490866372624) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 121510330671253) (lf 113254932676666) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 1099000915765919782) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 1008895936393117712) (lf 7453367392674450538516) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 963870381587218460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 105180088500219139439820828) (lf 981902372551442508) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8389615731) (lf 909828286174543928) (lf 8389615731) (lf 8389615731))) (node (node (lf 10403094675) (lf 107214598144054) (lf 945857082320945200) (lf 10403094675)) (node (lf 12027736550504854511682) (lf 116559507521594) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274567) (lf 1004384089891045384) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 1044950575089516626) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 1008926176385433690) (lf 8560199078488010473528) (lf 1319063)) (node (lf 16040714383) (lf 954858784151830574) (lf 16040714383) (lf 16040714383)) (node (lf 68727060930661) (lf 1062954524816015372) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391803) (lf 6789203534629336137736) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106501) (lf 3408241) (lf 9002920912068589207564) (lf 106501)) (node (lf 61026184060967) (lf 8855364976076177129488) (lf 61026184060967) (lf 61026184060967)) (node (lf 1108007568553853078) (lf 1080980466318344250) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114405) (lf 1004423674591936554) (lf 16712114405) (lf 16712114405))) (node (node (lf 79174300680324) (lf 13086851100) (lf 9002956945263654748180) (lf 79174300680324)) (node (lf 8120639543) (lf 117653516156956) (lf 8120639543) (lf 8120639543)) (node (lf 1843297) (lf 9150539936938691559502) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227553884) (lf 1004413780731969604) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 116558232961156) (lf 13086851136) (lf 1098987168514752560) (lf 116558232961156)) (node (lf 15637995657) (lf 116559507521612) (lf 15637995657) (lf 15637995657)) (node (lf 1908841) (lf 1004411577682149384) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 1098999263142862940) (lf 3490065) (lf 3490065))) (node (node (lf 6509830173) (lf 79169937702928) (lf 8560199085085080240196) (lf 6509830173)) (node (lf 63228026216531) (lf 8265069182209072152622) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449731119) (lf 1004400583371014164) (lf 7449731119) (lf 7449731119)) (node (lf 3342661) (lf 9002839845076273135624) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 7231889370199221420052) (lf 2617368583)) (node (lf 62126769446929) (lf 8855446040869469945872) (lf 62126769446929) (lf 62126769446929)) (node (lf 104576584825608357357895706) (lf 113258019799104) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880247) (lf 111057050353712) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 11275624524) (lf 7305793449980110340134) (lf 13892968591)) (node (lf 516155) (lf 981902372551442460) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 8265123246295321624660) (lf 1876131) (lf 1876131)) (node (lf 2105567) (lf 909835982755938374) (lf 2105567) (lf 2105567))) (node (node (lf 188425) (lf 116561319460940) (lf 7305793456577180106802) (lf 188425)) (node (lf 99740291233317385788735498) (lf 1080980470076670036) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145189) (lf 1062972116733624328) (lf 16175145189) (lf 16175145189)) (node (lf 3473695) (lf 8117197971152999383048) (lf 3473695) (lf 3473695))) (node (node (lf 19596607492) (lf 1080956279210246160) (lf 9002920943954426413126) (lf 19596607492)) (node (lf 8043744303020015894674) (lf 9150666020136072118318) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161132323242088) (lf 990873288258060308) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490125) (lf 9003056017858387312648) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9731907719) (lf 107212047613968) (lf 7231925398996240449556) (lf 9731907719)) (node (lf 16443187379) (lf 131952670539804) (lf 16443187379) (lf 16443187379)) (node (lf 53332555816989) (lf 123153624596544) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121032761) (lf 891817741525762098) (lf 8121032761) (lf 8121032761))) (node (node (lf 9731956873) (lf 107214061273134) (lf 7453367404769078444074) (lf 9731956873)) (node (lf 1614019) (lf 963865989043896366) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1117010363654537302) (lf 7852630117) (lf 7852630117)) (node (lf 8658067521) (lf 945866985240674378) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944730714125) (lf 1080977173353726030) (lf 8560235103986494619698) (lf 15944730714125)) (node (lf 59929625468997) (lf 131952670638192) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255266859) (lf 1004403881369075724) (lf 8255266859) (lf 8255266859)) (node (lf 3326251) (lf 765686706665242632) (lf 3326251) (lf 3326251))) (node (node (lf 8486285992611741450374) (lf 819734302119346192) (lf 9003056058540317540434) (lf 8486285992611741450374)) (node (lf 7852499029) (lf 963870381587398710) (lf 7852499029) (lf 7852499029)) (node (lf 7986896979) (lf 1004403883113906214) (lf 7986896979) (lf 7986896979)) (node (lf 3342681) (lf 909804095509233676) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 90117) (lf 3490139) (lf 1098955282677366796) (lf 90117)) (node (lf 128104447402121) (lf 9150404794865009737744) (lf 9003074085033454960744) (lf 128104447402121)) (node (lf 64327672045637) (lf 8855364996966898057270) (lf 64327672045637) (lf 64327672045637)) (node (lf 111830139851395719213236274) (lf 909832139229970470) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11342585993) (lf 878301992559493136) (lf 8560090972305744085012) (lf 11342585993)) (node (lf 2007225) (lf 95662612267036) (lf 2007225) (lf 2007225)) (node (lf 53332555767885) (lf 963883575726948428) (lf 53332555767885) (lf 53332555767885)) (node (lf 141303956283625) (lf 990896933328093234) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1204243) (lf 981891932828155950) (lf 8560280135584721895466) (lf 1204243)) (node (lf 11953940565911115702338) (lf 100066832891958) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 827461) (lf 1117024657305698416) (lf 827461) (lf 827461)) (node (lf 8657969217) (lf 1044946177043005514) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164982626875817996) (lf 981901280086278228) (lf 9003056040948131495986) (lf 10478164982626875817996)) (node (lf 12249052438445024641036) (lf 8264961095818015064110) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726059) (lf 891789698409218060) (lf 15906726059) (lf 15906726059)) (node (lf 3162419) (lf 9002776794681489833992) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335435) (lf 3178857) (lf 8707745985290935238668) (lf 1335435)) (node (lf 1053937981793255562) (lf 79173159223312) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1098999269653364884) (lf 136347495432250) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727597867093) (lf 860288695306485802) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7453250302387237781643) (lf 1116999919636250640) (lf 9002893894868871446548) (lf 7453250302387237781643)) (node (lf 100617327796375) (lf 5100797980) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832845012) (lf 1080983764853276748) (lf 14832845012) (lf 14832845012)) (node (lf 8255135803) (lf 1044936275599810616) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 1116999922186387510) (lf 891820483057057840) (lf 12013756563)) (node (lf 14430101703) (lf 11275305018) (lf 14430101703) (lf 14430101703)) (node (lf 6912794663) (lf 105012487651336) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 1062972121699680338) (lf 3211529) (lf 3211529))) (node (node (lf 1564827) (lf 1080987068958376032) (lf 8707854095871248138296) (lf 1564827)) (node (lf 16175079631) (lf 95665833639982) (lf 16175079631) (lf 16175079631)) (node (lf 13429788191944845590604) (lf 1099000914021089292) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3408193) (lf 8117369107938839773192) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 8707854071681992327180) (lf 9463472261)) (node (lf 91277957943850287122137102) (lf 8265096187314162008080) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 794711) (lf 113254932774976) (lf 794711) (lf 794711)) (node (lf 8121147479) (lf 105015306240048) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 119859854393372) (lf 9003056024455457079316) (lf 5301739535)) (node (lf 136901614297257) (lf 8322121756) (lf 136901614297257) (lf 136901614297257)) (node (lf 843877) (lf 9150566958536455831630) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 1004423676336767044) (lf 1056863) (lf 1056863))) (node (node (lf 712727) (lf 123158389325888) (lf 990907372917112880) (lf 712727)) (node (lf 127556637982856) (lf 136350717116492) (lf 127556637982856) (lf 127556637982856)) (node (lf 1621357445551800420) (lf 945830694914506760) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375385) (lf 1099005865245966440) (lf 3375385) (lf 3375385))) (node (node (lf 6509830161) (lf 79173158928400) (lf 8707809066472044118084) (lf 6509830161)) (node (lf 102158438020455122562727954) (lf 8855392014166615818286) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 1004410478975811604) (lf 16040943823) (lf 16040943823)) (node (lf 3293511) (lf 8560172030501967134728) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208302727) (lf 3539325) (lf 9002776801278559600660) (lf 11208302727)) (node (lf 32439284424723) (lf 1116971880747565072) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733373595) (lf 1117009263874179136) (lf 121510733373595) (lf 121510733373595)) (node (lf 2039929) (lf 120952655151152) (lf 2039929) (lf 2039929))) (node (node (lf 26939175854089) (lf 131952670957680) (lf 882798990016774186) (lf 26939175854089)) (node (lf 70922862534705) (lf 1080987063388209180) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990891) (lf 1008922873085821012) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 990900782491205702) (lf 2056383) (lf 2056383))) (node (node (lf 466953) (lf 131952334995532) (lf 8707746006181656166450) (lf 466953)) (node (lf 1053962173398212802) (lf 1080981569588297814) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712081641) (lf 666609717040283660) (lf 16712081641) (lf 16712081641)) (node (lf 3227941) (lf 666607514862911496) (lf 3227941) (lf 3227941))) (node (node (lf 1324114368627269638) (lf 783705504295010320) (lf 9003056051943247773766) (lf 1324114368627269638)) (node (lf 6241820755) (lf 954863182198292534) (lf 6241820755) (lf 6241820755)) (node (lf 13577380161132188991536) (lf 1062954525352886292) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3539279) (lf 7453151215494289850380) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 155659) (lf 3277149) (lf 7231952416195958210572) (lf 155659)) (node (lf 127554691580040) (lf 1008885487811117072) (lf 127554691580040) (lf 127554691580040)) (node (lf 121510330785989) (lf 954863184882860086) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662515) (lf 990896932522786854) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033271307) (lf 89619861962768) (lf 7453313349478921994260) (lf 5033271307)) (node (lf 1499191) (lf 1008901980485435420) (lf 1499191) (lf 1499191)) (node (lf 53332555702301) (lf 1117005965339246668) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153058410315284712) (lf 1062972119552196658) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570207763) (lf 1080959575597277230) (lf 990889780730806320) (lf 5570207763)) (node (lf 97926681115943859833552900) (lf 954863187835650102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 127556167467103) (lf 16443613413) (lf 16443613413)) (node (lf 17248952545) (lf 1062960569982378058) (lf 17248952545) (lf 17248952545))) (node (node (lf 270351) (lf 1117009268907638868) (lf 7748515317645549535288) (lf 270351)) (node (lf 12322920488879339946054) (lf 95662612365358) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846250155) (lf 1004418175020449804) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 891787497708060680) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 8560181039900245147660) (lf 7158066364012550996100)) (node (lf 1941645) (lf 981863889644388368) (lf 1941645) (lf 1941645)) (node (lf 5839151175) (lf 123151745384506) (lf 5839151175) (lf 5839151175)) (node (lf 13724918087124272316500) (lf 891817740988891178) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 42333143932939) (lf 95668450738204) (lf 9002902902068126203924) (lf 42333143932939)) (node (lf 9076653869361651925158) (lf 119852807749660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 1117015860944044108) (lf 778331) (lf 778331)) (node (lf 68727732084845) (lf 1098979471933562936) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1220629) (lf 10939367482) (lf 1044942872669356080) (lf 1220629)) (node (lf 14430036103) (lf 117659019165760) (lf 14430036103) (lf 14430036103)) (node (lf 15638257831) (lf 1004400582565707784) (lf 15638257831) (lf 15638257831)) (node (lf 3195149) (lf 1044956072647655516) (lf 3195149) (lf 3195149))) (node (node (lf 1564815) (lf 1117024662070427760) (lf 7453376426261984362564) (lf 1564815)) (node (lf 1843345) (lf 981880382318805038) (lf 1843345) (lf 1843345)) (node (lf 131957302051044) (lf 1004396185324437524) (lf 131957302051044) (lf 131957302051044)) (node (lf 3522881) (lf 7231952413996934955016) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 3342709) (lf 747678905225494548) (lf 13221601413)) (node (lf 855780147877691534) (lf 8265105194513416765456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 991317) (lf 123151745384512) (lf 991317) (lf 991317)) (node (lf 7986798647) (lf 107764957872176) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956875) (lf 131954482479132) (lf 882796790993518630) (lf 9731956875)) (node (lf 67623924949035) (lf 1117005965339246620) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 1080977168588996686) (lf 942183) (lf 942183)) (node (lf 974959) (lf 1062957277017636932) (lf 974959) (lf 974959))) (node (node (lf 14429642899) (lf 136347495456832) (lf 1062970465587003440) (lf 14429642899)) (node (lf 43435877294091) (lf 981897979739455566) (lf 43435877294091) (lf 43435877294091)) (node (lf 136905372803303) (lf 1004423672310235144) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440925) (lf 5460866824533992112136) (lf 3440925) (lf 3440925))) (node (node (lf 1368227) (lf 92368640933904) (lf 9003002007648207601732) (lf 1368227)) (node (lf 118211795902611) (lf 8265105211006091182126) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040714415) (lf 909832138022010900) (lf 16040714415) (lf 16040714415)) (node (lf 3244363) (lf 8560199052099731406856) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 909808493555744788) (lf 11208417415)) (node (lf 1378164162030886930) (lf 11274813468) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 8191345281055680184474) (lf 1117010363385823296) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034805) (lf 129755190755376) (lf 8658034805) (lf 8658034805))) (node (node (lf 26940249612297) (lf 878301994572759086) (lf 9002812842170206535722) (lf 26940249612297)) (node (lf 11806492703664705503264) (lf 136347764326428) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1990819) (lf 8855419057754612645974) (lf 1990819) (lf 1990819)) (node (lf 1958111) (lf 1044943972181205062) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 10939760716) (lf 8117459203021131530290) (lf 6107144219)) (node (lf 8634058124478159274122) (lf 1080983768611553370) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052579048063144) (lf 860280996711710732) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162407) (lf 7748299118475156291592) (lf 3162407) (lf 3162407))) (node (node (lf 127005338443943) (lf 7895990169053459496976) (lf 9002956974950468698186) (lf 127005338443943)) (node (lf 51132995625029) (lf 954863182198341686) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175177961) (lf 1099000914557960212) (lf 16175177961) (lf 16175177961)) (node (lf 3277139) (lf 7231871351402665394188) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 8560117989505461846028) (lf 1204357)) (node (lf 1400875) (lf 79169937997840) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 1080963974449463350) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315699) (lf 1062954526560845862) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403029131) (lf 954870333050617872) (lf 8707691946493453205524) (lf 10403029131)) (node (lf 30239992635415) (lf 100059853537308) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718556701) (lf 1080980466318344268) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315186360) (lf 1004410481391730744) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570453523) (lf 1116999921649516590) (lf 882806686598234160) (lf 5570453523)) (node (lf 1026937276495052932) (lf 100066833432630) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 1004379691844468744) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 1099000918181838922) (lf 3219847) (lf 3219847))) (node (node (lf 778255) (lf 1080981571400237142) (lf 9002893914660080746552) (lf 778255)) (node (lf 16040714443) (lf 1116988373153038382) (lf 16040714443) (lf 16040714443)) (node (lf 68727060930667) (lf 1044940126306500620) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522871) (lf 1044909887320358920) (lf 3522871) (lf 3522871)))) (node (node (node (lf 73733) (lf 3342701) (lf 8117477196528920117260) (lf 73733)) (node (lf 26941189349391) (lf 79173159321616) (lf 26941189349391) (lf 26941189349391)) (node (lf 1108007568553951430) (lf 1008919572671742010) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114419) (lf 945860936517435434) (lf 16712114419) (lf 16712114419))) (node (node (lf 9887797112474035109892) (lf 13086752796) (lf 9002920916466635718676) (lf 9887797112474035109892)) (node (lf 1515577) (lf 8322023452) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 136347764326476) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419804) (lf 1004411581708681284) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182981046450943836164) (lf 131952334995514) (lf 945864778902454320) (lf 10182981046450943836164)) (node (lf 13356277897) (lf 136350717116480) (lf 13356277897) (lf 13356277897)) (node (lf 16577781927) (lf 1004410478170505224) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 1062970465587028060) (lf 3375377) (lf 3375377))) (node (node (lf 270365) (lf 783705503086903312) (lf 9002902928456405270596) (lf 270365)) (node (lf 1728595) (lf 95665833738286) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 801722101760671764) (lf 7584211023) (lf 7584211023)) (node (lf 3227973) (lf 8117396129536604045320) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1543577607) (lf 3187075) (lf 765693303735009300) (lf 1543577607)) (node (lf 35737416622097) (lf 8265123208911926280208) (lf 35737416622097) (lf 35737416622097)) (node (lf 51133398278219) (lf 1008919572671742016) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130775) (lf 108858027065392) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 95668787241006) (lf 7231925408891845099558) (lf 13892706443)) (node (lf 11585104751532957843482) (lf 1080980466318344220) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925349) (lf 8855401042256591503444) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 1098986069003329604) (lf 2105595) (lf 2105595))) (node (node (lf 963870385950048390) (lf 13087244352) (lf 1099008059235991600) (lf 963870385950048390)) (node (lf 99739700883462732043010058) (lf 113260972965966) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915945) (lf 1044957718224109576) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359007) (lf 6789032397843495747592) (lf 3359007) (lf 3359007))) (node (node (lf 2392164) (lf 963862688898400272) (lf 8117477228414757322822) (lf 2392164)) (node (lf 120410953375891) (lf 8855446057362144362542) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129856946225) (lf 945837291984273428) (lf 62129856946225) (lf 62129856946225)) (node (lf 3375437) (lf 8707854069482969071624) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1140924423) (lf 95668450910254) (lf 1062930883168043028) (lf 1140924423)) (node (lf 1089971177395601554) (lf 117659019165724) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810525) (lf 119855089664064) (lf 1810525) (lf 1810525)) (node (lf 8121131065) (lf 882810542271004722) (lf 8121131065) (lf 8121131065))) (node (node (lf 10035244966473436872712) (lf 107214061174830) (lf 8560118005998136262698) (lf 10035244966473436872712)) (node (lf 581699) (lf 95668786528302) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 9150593984532266614870) (lf 7852597349) (lf 7852597349)) (node (lf 8658067577) (lf 1098987173548294214) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 1008919577168183374) (lf 8560199075189475590194) (lf 14698111123)) (node (lf 59929625469003) (lf 1117015864165466208) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449960523) (lf 1004400582834143244) (lf 7449960523) (lf 7449960523)) (node (lf 3195179) (lf 9002677715489687502856) (lf 3195179) (lf 3195179))) (node (node (lf 127005875364007) (lf 9150368766067990708240) (lf 9003056054142271029322) (lf 127005875364007)) (node (lf 46734814781461) (lf 1116992771199598646) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 860285396503117862) (lf 1990771) (lf 1990771)) (node (lf 3227993) (lf 828739301008605196) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 7453367388276404027404) (lf 1204359)) (node (lf 11745452171) (lf 981863889644290064) (lf 11745452171) (lf 11745452171)) (node (lf 134705007206549) (lf 116553870213178) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867123) (lf 105014769352746) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624270987) (lf 1008913528579162128) (lf 7748515297854340235284) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 1080963973643681820) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890978005) (lf 1008923970718318668) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615707) (lf 945857083193573432) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013707411) (lf 1008906383028650038) (lf 990893079265738800) (lf 12013707411)) (node (lf 12027664488512300269574) (lf 119858042454074) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274535) (lf 860278797419986952) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 1044950569250971730) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 1080983770423492698) (lf 8707773031077955321912) (lf 1319055)) (node (lf 8781650092016033906830) (lf 963865983540789294) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930637) (lf 1062926485121916940) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440955) (lf 7231925392399170682888) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 8560235083095773691916) (lf 4630618117)) (node (lf 25841409253391) (lf 9150512881256066826256) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 1080983764853276730) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114389) (lf 1044940128319766570) (lf 16712114389) (lf 16712114389))) (node (node (lf 1171471) (lf 113260637044764) (lf 8560280123490093989908) (lf 1171471)) (node (lf 8120705081) (lf 119852807847964) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695200) (lf 954876379022393422) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14020088513050675347548) (lf 945863686705791044) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1237015) (lf 113260637044800) (lf 990902974870536240) (lf 1237015)) (node (lf 1908933) (lf 117659019165772) (lf 1908933) (lf 1908933)) (node (lf 66528037642343) (lf 909832137216704520) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 1099000919389798492) (lf 3522833) (lf 3522833))) (node (node (lf 270353) (lf 954842291477118992) (lf 8707773037675025088580) (lf 270353)) (node (lf 50033618214931) (lf 8855364992568851546158) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194347) (lf 860288693830090772) (lf 16175194347) (lf 16175194347)) (node (lf 3162439) (lf 7305793433487435923464) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 3416479) (lf 7305676346494193844244) (lf 2617434119)) (node (lf 1369155863667154990) (lf 9150593946049359642640) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 121510733439179) (lf 963886874261880896) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781975) (lf 122609103093808) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 11274911811) (lf 7453367402570055188518) (lf 7600842263877932630150)) (node (lf 516151) (lf 1008923970718318620) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 8855419056655101018196) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 1004413780866187334) (lf 2105535) (lf 2105535))) (node (node (lf 3825377289) (lf 117660831105100) (lf 7453367409167124955186) (lf 3825377289)) (node (lf 129207314800843) (lf 1117009267095699540) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789388457) (lf 1098983321566609416) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490079) (lf 8559919828922833928200) (lf 3490079) (lf 3490079))) (node (node (lf 1368103) (lf 1116985076229275664) (lf 8560235114981610897478) (lf 1368103)) (node (lf 8929188018558074372242) (lf 1080959576402952238) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279995991999184944) (lf 1004423673115541524) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3359055) (lf 9003074032256896827400) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11342520455) (lf 92369916657680) (lf 7305712375291212873748) (lf 11342520455)) (node (lf 1466517) (lf 136350717116444) (lf 1466517) (lf 1466517)) (node (lf 51133398294605) (lf 1117024657037197376) (lf 51133398294605) (lf 51133398294605)) (node (lf 113643749955258445950943288) (lf 1004411580500721714) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9731940489) (lf 927848737299611694) (lf 8560172049193664806954) (lf 9731940489)) (node (lf 1630403) (lf 1008901985317683246) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 9150593986731289870426) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 1004418179181199434) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237020685) (lf 1117005970372755534) (lf 9002956961756329164850) (lf 51129237020685)) (node (lf 51132458639373) (lf 136350717149304) (lf 51132458639373) (lf 51132458639373)) (node (lf 7181262891) (lf 882810539720867852) (lf 7181262891) (lf 7181262891)) (node (lf 3359023) (lf 6789167505832317108232) (lf 3359023) (lf 3359023))) (node (node (lf 8486322021408760414342) (lf 7822239221555506102288) (lf 9003074072938827055186) (lf 8486322021408760414342)) (node (lf 6241820693) (lf 1008906378532192310) (lf 6241820693) (lf 6241820693)) (node (lf 7986896947) (lf 882810541465698342) (lf 7986896947) (lf 7986896947)) (node (lf 3359067) (lf 945832893065068556) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 7231925394598193938444) (lf 155653)) (node (lf 128105521160329) (lf 819734305340571664) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995510293) (lf 8265096208204882935862) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 1004413778718703654) (lf 16577896691) (lf 16577896691))) (node (node (lf 756683911430455428) (lf 89619861815312) (lf 9002812830075578630164) (lf 756683911430455428)) (node (lf 16443187349) (lf 927837185984806940) (lf 16443187349) (lf 16443187349)) (node (lf 68725987057749) (lf 981897974504865868) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283577) (lf 1004423675128807474) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1543675923) (lf 1008901984982138926) (lf 9003001993354556440618) (lf 1543675923)) (node (lf 11953868503918561476612) (lf 100066832941110) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906709733) (lf 105012756471820) (lf 15906709733) (lf 15906709733)) (node (lf 8657838145) (lf 1044946171204460618) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164980977407000588) (lf 1008922877850550356) (lf 9003074055346641010738) (lf 10478164980977407000588)) (node (lf 12249124504285601153036) (lf 8855256906177794457646) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943819) (lf 1004411577950584844) (lf 16040943819) (lf 16040943819)) (node (lf 3195187) (lf 801715503818473480) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597579) (lf 3211625) (lf 9002893890470824935436) (lf 1597579)) (node (lf 1400973) (lf 927820693310636048) (lf 1400973) (lf 1400973)) (node (lf 1098995421161226388) (lf 8322023482) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 112434676557187077582389332) (lf 882810541734133802) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1155085) (lf 89619862355984) (lf 8117459186528457113620) (lf 1155085)) (node (lf 135801968418983) (lf 113254932676636) (lf 135801968418983) (lf 135801968418983)) (node (lf 15034196180) (lf 1117012562409111628) (lf 15034196180) (lf 15034196180)) (node (lf 16846315739) (lf 1044957721445335096) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 107214598537270) (lf 909834881834975280) (lf 14161240211)) (node (lf 15503843527) (lf 11274911808) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 74773166424072) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 1098993770618060882) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 1117015865977405536) (lf 9003002001051137835064) (lf 1237135)) (node (lf 15101190289) (lf 927837185985052718) (lf 15101190289) (lf 15101190289)) (node (lf 13429788193594314358860) (lf 860278798225293332) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3440961) (lf 8560090965708674318344) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 3178869) (lf 8707908114877520871436) (lf 10000343173)) (node (lf 96218744414351) (lf 8855391997673941401616) (lf 96218744414351) (lf 96218744414351)) (node (lf 991319) (lf 116553870311488) (lf 991319) (lf 991319)) (node (lf 8121147447) (lf 105015708942384) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723147) (lf 123156241842204) (lf 9003074038853966594068) (lf 5301723147)) (node (lf 16711622825) (lf 954876376337989660) (lf 16711622825) (lf 16711622825)) (node (lf 876645) (lf 9150593980134220103758) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 1044942878508122180) (lf 1007735) (lf 1007735))) (node (node (lf 5838659603) (lf 131952334995520) (lf 1044950569250865200) (lf 5838659603)) (node (lf 1663051) (lf 11275305036) (lf 1663051) (lf 1663051)) (node (lf 1621361843598311524) (lf 1004418174752014344) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3424537) (lf 1099005860212703327) (lf 3424537) (lf 3424537))) (node (node (lf 6510092321) (lf 783718703803252752) (lf 9002956971651933814852) (lf 6510092321)) (node (lf 102158438020456222074355730) (lf 9150539919346505515054) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943791) (lf 891817739512496148) (lf 16040943791) (lf 16040943791)) (node (lf 3342663) (lf 8707745983091911983112) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 828743699055116308) (lf 13355786375)) (node (lf 63225878470707) (lf 95668786282524) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003407855819) (lf 116556554731584) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528440393833) (lf 122610311200816) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 18143082815497) (lf 136350717468792) (lf 891806189405732906) (lf 18143082815497)) (node (lf 11806208975238511067168) (lf 1117015860944044060) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925315) (lf 9150666041026793046100) (lf 1925315) (lf 1925315)) (node (lf 2023663) (lf 990900776048754758) (lf 2023663) (lf 2023663))) (node (node (lf 10330428900450144256008) (lf 131954482479180) (lf 9002893911361545863218) (lf 10330428900450144256008)) (node (lf 981897982089117834) (lf 1117010366607327318) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803241) (lf 1004384090159480844) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260709) (lf 6567707497755597504520) (lf 3260709) (lf 3260709))) (node (node (lf 1324114369164140550) (lf 783705505100316688) (lf 9003074066341757288518) (lf 1324114369164140550)) (node (lf 5704933445) (lf 981884780365168694) (lf 5704933445) (lf 5704933445)) (node (lf 16175194349) (lf 1062930883168428052) (lf 16175194349) (lf 16175194349)) (node (lf 3162451) (lf 8559955859918876213260) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 9518817189505810874372) (lf 3318163) (lf 7453313345080875483148) (lf 9518817189505810874372)) (node (lf 1044936279962468488) (lf 1080943082922786832) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134705007206611) (lf 8855446061760190873654) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880275) (lf 1004423674323501094) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885902347) (lf 107212048007184) (lf 7748461254658811691028) (lf 2885902347)) (node (lf 31339772796967) (lf 1080959575597105180) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 963886874261880908) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 1098983324385181746) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3422740499) (lf 1080971124630487086) (lf 1044932977064558640) (lf 3422740499)) (node (lf 15369674949) (lf 1008906383364194358) (lf 15369674949) (lf 15369674949)) (node (lf 15906676933) (lf 134155384815679) (lf 15906676933) (lf 15906676933)) (node (lf 141303889133792) (lf 1062972121162809418) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 778273) (lf 116561319788628) (lf 8117450199120411656248) (lf 778273)) (node (lf 12322920488879339945998) (lf 954858784151781422) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15772246187) (lf 990868890211549196) (lf 15772246187) (lf 15772246187)) (node (lf 3408183) (lf 909801896485978120) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3342697) (lf 8707754992490189996044) (lf 1089541)) (node (lf 15839084684) (lf 1008885487811264528) (lf 15839084684) (lf 15839084684)) (node (lf 7986667603) (lf 131948912148538) (lf 7986667603) (lf 7986667603)) (node (lf 13724936101522781798484) (lf 1004411579963850794) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 42333143965709) (lf 107214597963804) (lf 8117477200926966628372) (lf 42333143965709)) (node (lf 9076653869361651925142) (lf 123151745286172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 123153624596556) (lf 778327) (lf 778327)) (node (lf 68727732019293) (lf 1099000916973879352) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1946329107) (lf 116561319460922) (lf 1062957271447273520) (lf 1946329107)) (node (lf 8486466157489704943750) (lf 119858042454080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 860288693024784392) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 1044956066809110620) (lf 3244301) (lf 3244301))) (node (node (lf 1826959) (lf 131952335093872) (lf 8117459212916736180292) (lf 1826959)) (node (lf 1974417) (lf 1008901980485681198) (lf 1974417) (lf 1974417)) (node (lf 1957999) (lf 105013292957716) (lf 1957999) (lf 1957999)) (node (lf 3547567) (lf 7305739390291907379208) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 7231871355800711905300) (lf 13221666949)) (node (lf 1071961176664260774) (lf 8855401004873196158992) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 991329) (lf 131948912148544) (lf 991329) (lf 991329)) (node (lf 7986667575) (lf 107758515421232) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 136352529055772) (lf 891803990382477350) (lf 9731956871)) (node (lf 11584834533905444192282) (lf 113258019799068) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 942187) (lf 1117005965608026190) (lf 942187) (lf 942187)) (node (lf 974943) (lf 1062957271447494724) (lf 974943) (lf 974943))) (node (node (lf 12282159239) (lf 136352529055808) (lf 1098999263142838320) (lf 12282159239)) (node (lf 58829979623499) (lf 1008919577503727694) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175145191) (lf 1044909887320481800) (lf 16175145191) (lf 16175145191)) (node (lf 3473693) (lf 6272523563778688778248) (lf 3473693) (lf 3473693))) (node (node (lf 1400995) (lf 92368641032208) (lf 8707908145663846449220) (lf 1400995)) (node (lf 133605361361107) (lf 8855401021365870575662) (lf 133605361361107) (lf 133605361361107)) (node (lf 8855513644349823500462) (lf 909808494965243924) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260747) (lf 8707773004689676255240) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13356032135) (lf 3473791) (lf 945837291111579668) (lf 13356032135)) (node (lf 12282388627) (lf 11274911772) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 117656066375744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926621122617) (lf 134153237332016) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10035172900632860393480) (lf 95668450836526) (lf 7231952432688632627242) (lf 10035172900632860393480)) (node (lf 96718788228421268019740704) (lf 819750800967778350) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8929278100447367282850) (lf 9150566962934502342742) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958079) (lf 1062958376529264710) (lf 1958079) (lf 1958079))) (node (node (lf 3959644179) (lf 13087244364) (lf 8560181060790966075442) (lf 3959644179)) (node (lf 51132458688581) (lf 1117012565630582874) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925227) (lf 105012756086796) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 8117233999950018412552) (lf 3211559) (lf 3211559))) (node (node (lf 100616656707719) (lf 8043564121643404345360) (lf 8560280153176907939914) (lf 100616656707719)) (node (lf 64327672045651) (lf 981884780365217846) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248952557) (lf 860280998456541222) (lf 17248952557) (lf 17248952557)) (node (lf 3293523) (lf 7231889365801174908940) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 8707691942095406694412) (lf 1335429)) (node (lf 32438747488267) (lf 927820693310537744) (lf 32438747488267) (lf 32438747488267)) (node (lf 134704470319253) (lf 1116992771468492854) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 1062972118746890278) (lf 16309182643) (lf 16309182643))) (node (node (lf 11476770955) (lf 963877532305375248) (lf 9002839851673342902292) (lf 11476770955)) (node (lf 65424633258023) (lf 100060658843676) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718491165) (lf 1117009263874179148) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153058410180968632) (lf 891817741928415288) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 82814444134824463330082835) (lf 95668451377198) (lf 891813885987192880) (lf 82814444134824463330082835)) (node (lf 1630279) (lf 11274813498) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 860268901815189512) (lf 7449944167) (lf 7449944167)) (node (lf 3227907) (lf 990907373118521426) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614215221262) (lf 1117010368419266646) (lf 8707755016679445807160) (lf 86441664369572614215221262)) (node (lf 13893197967) (lf 95665833590830) (lf 13893197967) (lf 13893197967)) (node (lf 62129722712141) (lf 1044912086343999500) (lf 62129722712141) (lf 62129722712141)) (node (lf 3277113) (lf 1062924286098276360) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 8560199054298754662412) (lf 4630585349)) (node (lf 61026184060971) (lf 7822347307946563190800) (lf 61026184060971) (lf 61026184060971)) (node (lf 999917328870719638) (lf 1117005965339246650) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662549) (lf 1004418177033715754) (lf 16443662549) (lf 16443662549))) (node (node (lf 9731940491) (lf 10939367452) (lf 8117513229723985657876) (lf 9731940491)) (node (lf 4362543159) (lf 113254932774940) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 8043735292514105196622) (lf 1827031) (lf 1827031)) (node (lf 14020102025499227619436) (lf 909834889686761540) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14295408787) (lf 10939367488) (lf 990900775847247920) (lf 14295408787)) (node (lf 1908935) (lf 11275305024) (lf 1908935) (lf 1908935)) (node (lf 15503777959) (lf 891817738707189768) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 1062972122370768988) (lf 3408145) (lf 3408145))) (node (node (lf 2214830097) (lf 819734300642738192) (lf 7748542345840383574084) (lf 2214830097)) (node (lf 63227757764691) (lf 7822347324439237607470) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584210991) (lf 860285395295158292) (lf 7584210991) (lf 7584210991)) (node (lf 3260741) (lf 8560117987306438590472) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 6567806583544469602324) (lf 2617319431)) (node (lf 62126769446959) (lf 8855419019271705673744) (lf 62126769446959) (lf 62126769446959)) (node (lf 104575551798932480008470554) (lf 1080977167783411776) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130743) (lf 122608834625584) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 100066833752118) (lf 9002812839971183280166) (lf 11745222791)) (node (lf 1564735) (lf 1117009263874179100) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 9150548947436481200212) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 1099000917779185732) (lf 2105591) (lf 2105591))) (node (node (lf 1543675913) (lf 113262784528460) (lf 7231952437086679138354) (lf 1543675913)) (node (lf 99740291179273090748661770) (lf 963886879764824148) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257833) (lf 1062954524547579912) (lf 15638257833) (lf 15638257833)) (node (lf 3408159) (lf 7231754255613330292744) (lf 3408159) (lf 3408159))) (node (node (lf 19596607492) (lf 981877087407915024) (lf 8560199086184591867974) (lf 19596607492)) (node (lf 133605092909203) (lf 9150593962542034059310) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926084186217) (lf 1004418175557320724) (lf 70926084186217) (lf 70926084186217)) (node (lf 3391821) (lf 9003001974662858768392) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1188959098322862084) (lf 10939293760) (lf 1098959680723877908) (lf 1188959098322862084)) (node (lf 1515699) (lf 119858042454044) (lf 1515699) (lf 1515699)) (node (lf 53332555817037) (lf 1080987063388209216) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658034793) (lf 882803389875388466) (lf 8658034793) (lf 8658034793))) (node (node (lf 10035244966473436856328) (lf 95668450983982) (lf 8707691958588081111082) (lf 10035244966473436856328)) (node (lf 614467) (lf 927837192024866862) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1008923972597448790) (lf 7047258181) (lf 7047258181)) (node (lf 8658067569) (lf 1098987168514957382) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 1008919579315667022) (lf 9002920932959310135346) (lf 14698111115)) (node (lf 51132458688525) (lf 123156577615968) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960491) (lf 860288693293219852) (lf 7449960491) (lf 7449960491)) (node (lf 3260715) (lf 6789149491433807593480) (lf 3260715) (lf 3260715))) (node (node (lf 6715398561535624495238) (lf 783705508321542160) (lf 9003074068540780544074) (lf 6715398561535624495238)) (node (lf 64327135158293) (lf 100063880151094) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679251) (lf 1004400584578973734) (lf 7852679251) (lf 7852679251)) (node (lf 3277145) (lf 882782497342357516) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 7748515293456293724172) (lf 1335431)) (node (lf 15772016811) (lf 1008885487811166224) (lf 15772016811) (lf 15772016811)) (node (lf 134704470204565) (lf 119852807749690) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306159701) (lf 93464864096298) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11476885643) (lf 1080953530431176720) (lf 8117450179329202356244) (lf 11476885643)) (node (lf 101717107957927) (lf 1116992771199516700) (lf 101717107957927) (lf 101717107957927)) (node (lf 123160135155924) (lf 1080981565829988428) (lf 123160135155924) (lf 123160135155924)) (node (lf 8389615675) (lf 990896933730746424) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 1008913531129298998) (lf 1044936275599491120) (lf 14161191059)) (node (lf 12027736546106338197510) (lf 123156577386554) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449927751) (lf 1004393985495842824) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 1044957723190165586) (lf 3318163) (lf 3318163))) (node (node (lf 1564833) (lf 1117012567442522202) (lf 8707809059874974351416) (lf 1564833)) (node (lf 1843407) (lf 1008901980485582894) (lf 1843407) (lf 1843407)) (node (lf 13429788193594314408036) (lf 1062972117002059788) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506491) (lf 7305712368694143107080) (lf 3506491) (lf 3506491)))) (node (node (node (lf 172037) (lf 3482023) (lf 8707809035685718540300) (lf 172037)) (node (lf 61026049810471) (lf 927820696397660176) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510272597) (lf 1117012562409111610) (lf 6510272597) (lf 6510272597)) (node (lf 16443547861) (lf 1062954526829281322) (lf 16443547861) (lf 16443547861))) (node (node (lf 1140973579) (lf 113262784528412) (lf 8707854076080038838292) (lf 1140973579)) (node (lf 1405189058732695606) (lf 123151745384476) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 17248821469) (lf 8265105228598277226574) (lf 17248821469) (lf 17248821469)) (node (lf 14020102025498824900700) (lf 945863680263340100) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 188435) (lf 113262784528448) (lf 1044946171204288560) (lf 188435)) (node (lf 1613961) (lf 119858042454092) (lf 1613961) (lf 1613961)) (node (lf 66528037642341) (lf 909801897895477256) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391763) (lf 1062977068226936936) (lf 3391763) (lf 3391763))) (node (node (lf 532513) (lf 1008885487810871312) (lf 9002920942854914785348) (lf 532513)) (node (lf 102158438020456222141603906) (lf 9150512897748741242926) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 828743701672427540) (lf 16175194343) (lf 16175194343)) (node (lf 3211591) (lf 7453367386077380771848) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 8117333085738890510356) (lf 4765048839)) (node (lf 1369155862660497424) (lf 1008885489690476560) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 138003542139091) (lf 981901273039798336) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781943) (lf 115461539381296) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 116559507521603) (lf 8560172046994641551398) (lf 1187857)) (node (lf 516143) (lf 117656066375708) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 9150566961834990714964) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 945864786217418822) (lf 2056439) (lf 2056439))) (node (node (lf 172041) (lf 119859854393420) (lf 7748515314347014651954) (lf 172041)) (node (lf 120410416439435) (lf 116559507849300) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712016101) (lf 1098953083654496264) (lf 16712016101) (lf 16712016101)) (node (lf 3522847) (lf 8707493781512778776584) (lf 3522847) (lf 3522847))) (node (node (lf 56628540137479) (lf 92368641425424) (lf 8560280150977884684358) (lf 56628540137479)) (node (lf 8929206032956583854226) (lf 1116988373421981742) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577312605488510992432) (lf 1044940126843371540) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3408207) (lf 666609713886167052) (lf 3408207) (lf 3408207)))) (node (node (node (lf 92918464454789) (lf 783715955024183312) (lf 7453286327881157722132) (lf 92918464454789)) (node (lf 2007219) (lf 11275304988) (lf 2007219) (lf 2007219)) (node (lf 68725718605901) (lf 131949717749824) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775554793) (lf 909832140035276850) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805715085) (lf 954870335063883822) (lf 8707746001783609655338) (lf 10805715085)) (node (lf 1663171) (lf 1080959579355742254) (lf 1663171) (lf 1663171)) (node (lf 893029) (lf 1008926171620704346) (lf 893029) (lf 893029)) (node (lf 8658034785) (lf 990902981514461258) (lf 8658034785) (lf 8658034785))) (node (node (lf 10477894764999764770828) (lf 113260637421646) (lf 8560280139982768406578) (lf 10477894764999764770828)) (node (lf 59928551661581) (lf 819750793988456494) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 882782499154460684) (lf 16040960235) (lf 16040960235)) (node (lf 3522863) (lf 7231889363602151653384) (lf 3522863) (lf 3522863))) (node (node (lf 8486322024707295297670) (lf 7896026197850478526480) (lf 8707908158857985982556) (lf 8486322024707295297670)) (node (lf 7852433477) (lf 1080963973643862070) (lf 7852433477) (lf 7852433477)) (node (lf 8255332435) (lf 1004410480183771174) (lf 8255332435) (lf 8255332435)) (node (lf 3391835) (lf 990868890009862156) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90119) (lf 3178845) (lf 8560090967907697573900) (lf 90119)) (node (lf 101166412513416) (lf 79169132642320) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045589) (lf 8855392018564662329398) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 945860936248999974) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 89619861864464) (lf 7231952420594004721684) (lf 1138699)) (node (lf 2007189) (lf 954858784151683100) (lf 2007189) (lf 2007189)) (node (lf 53332555767837) (lf 1008919572671742028) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905641238713) (lf 1044940128856637490) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1812111379) (lf 1008913530592428078) (lf 882803388063301680) (lf 1812111379)) (node (lf 11953940561512599404548) (lf 100066833039414) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443580645) (lf 105014501302310) (lf 16443580645) (lf 16443580645)) (node (lf 17249018097) (lf 1044957722653294666) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164982626875768844) (lf 1080980469741125716) (lf 7305793459875714990136) (lf 10478164982626875768844)) (node (lf 12249124504285601103884) (lf 9150404811357684154414) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943787) (lf 909832137485139980) (lf 16040943787) (lf 16040943787)) (node (lf 3277107) (lf 828737101985349640) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335443) (lf 3228009) (lf 7453376395475658784780) (lf 1335443)) (node (lf 1941675) (lf 954842291477512208) (lf 1941675) (lf 1941675)) (node (lf 1098999269653250196) (lf 116553870311482) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13724936103172250681444) (lf 882798991828877354) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944059559947) (lf 107212048400400) (lf 8560181044298291658772) (lf 15944059559947)) (node (lf 135801968320663) (lf 116553870213148) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 119855089664076) (lf 1826911) (lf 1826911)) (node (lf 16846250203) (lf 1062954527768805432) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161436819) (lf 10939269178) (lf 945863679390810160) (lf 14161436819)) (node (lf 13893165191) (lf 113260972589120) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 122604673695752) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 1098993765584724050) (lf 3326217) (lf 3326217))) (node (node (lf 1564823) (lf 123156242071648) (lf 8707908139066776682552) (lf 1564823)) (node (lf 16174932113) (lf 954858784151928878) (lf 16174932113) (lf 16174932113)) (node (lf 16175177963) (lf 1004393986301149204) (lf 16175177963) (lf 16175177963)) (node (lf 3473729) (lf 8707664918298619166728) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 9003056020057410568204) (lf 13221568645)) (node (lf 131403384971431) (lf 9150539902853831098384) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120967253) (lf 117653516156992) (lf 8120967253) (lf 8120967253)) (node (lf 7986896983) (lf 101161445556272) (lf 7986896983) (lf 7986896983))) (node (node (lf 5301723143) (lf 123158389325852) (lf 7231889380094826070054) (lf 5301723143)) (node (lf 136351858475176) (lf 1008919572671741980) (lf 136351858475176) (lf 136351858475176)) (node (lf 942181) (lf 1008919574550937678) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 1044942872669577284) (lf 1007727) (lf 1007727))) (node (node (lf 5838921751) (lf 131948912074816) (lf 1098993765584617520) (lf 5838921751)) (node (lf 50033081294923) (lf 954876381975183438) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098150) (lf 990896930509520904) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375389) (lf 1099008064269221996) (lf 3375389) (lf 3375389))) (node (node (lf 15100813457) (lf 819747500822282256) (lf 8560280149878373056580) (lf 15100813457)) (node (lf 120410953392339) (lf 954858786836348974) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911055) (lf 891794096455729172) (lf 16040911055) (lf 16040911055)) (node (lf 3162443) (lf 9002893888271801679880) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 882786895388868628) (lf 11208351879)) (node (lf 1378133375436873746) (lf 100066832859164) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 120410684874907) (lf 1008923970718318656) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147509) (lf 127556167467056) (lf 8121147509) (lf 8121147509))) (node (node (lf 26939175837705) (lf 11275624572) (lf 7231925411090868355114) (lf 26939175837705)) (node (lf 11806492703664705568816) (lf 123153624596508) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925283) (lf 1080980467123880020) (lf 1925283) (lf 1925283)) (node (lf 2023647) (lf 1004423676470984774) (lf 2023647) (lf 2023647))) (node (node (lf 1269787) (lf 136347495530563) (lf 7453376416366379712562) (lf 1269787)) (node (lf 1053955576127045770) (lf 117659019477078) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175145129) (lf 860278797688422412) (lf 16175145129) (lf 16175145129)) (node (lf 3309861) (lf 6789068426640514777096) (lf 3309861) (lf 3309861))) (node (node (lf 100617059377319) (lf 7600842263873569800208) (lf 8560235117180634153034) (lf 100617059377319)) (node (lf 7852433491) (lf 1116992771199549494) (lf 7852433491) (lf 7852433491)) (node (lf 16175194345) (lf 1062972117538930708) (lf 16175194345) (lf 16175194345)) (node (lf 3195219) (lf 8707529812508821061644) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 7748461250260765179916) (lf 1106053)) (node (lf 1044936279962468488) (lf 1116971880478621712) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510330785941) (lf 9150593966940080570422) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880243) (lf 1044940128051331110) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033517067) (lf 927831143100301328) (lf 8117396136133673811988) (lf 5033517067)) (node (lf 31339772796951) (lf 1116988373152940060) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718556749) (lf 981901273039798348) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153058410315284664) (lf 882810542673657912) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570224147) (lf 1116988376039227438) (lf 1062947375842476080) (lf 5570224147)) (node (lf 14295801989) (lf 1080963977402253366) (lf 14295801989) (lf 14295801989)) (node (lf 16443547845) (lf 860264503768612872) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 1098989372571549770) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 981902379597906006) (lf 8560172056890246201400) (lf 221199)) (node (lf 12322920488879339913230) (lf 1008901980485533742) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224444023324234301610) (lf 1004423672578670604) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 945830694041813000) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3178861) (lf 9002902897670079692812) (lf 872488965)) (node (lf 1433647) (lf 1080943082922934288) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 136347495530554) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936103172250566740) (lf 909832139498405930) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9887580933094851559428) (lf 10939219996) (lf 8560199058696801173524) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 131948912050204) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 1117024657037197388) (lf 778319) (lf 778319)) (node (lf 70926889558125) (lf 891820491177246788) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1946329093) (lf 123156241842234) (lf 1098986069003108400) (lf 1946329093)) (node (lf 1630405) (lf 123156577386560) (lf 1630405) (lf 1630405)) (node (lf 16040911015) (lf 882810539452432392) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 1044957723861254236) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 136352529088632) (lf 8560181070686570725444) (lf 8191210140627507527822)) (node (lf 16175079569) (lf 1080959575597350958) (lf 16175079569) (lf 16175079569)) (node (lf 7584211051) (lf 81370236190740) (lf 7584211051) (lf 7584211051)) (node (lf 3178821) (lf 7453313342881852227592) (lf 3178821) (lf 3178821)))) (node (node (node (lf 882786900221427845) (lf 3424633) (lf 8560036929110215540756) (lf 882786900221427845)) (node (lf 1071961176664260750) (lf 9150548910053085855760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549304248956272724) (lf 136347495530560) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16712130803) (lf 122608700391472) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745239183) (lf 10939760668) (lf 945847186716229670) (lf 11745239183)) (node (lf 11585104751532957909034) (lf 981901273039798300) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13060808272824844976194) (lf 8043744303011894837332) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 909407) (lf 1062972120760156228) (lf 909407) (lf 909407))) (node (node (lf 14429642887) (lf 10939760704) (lf 1062977062656868400) (lf 14429642887)) (node (lf 58829979639883) (lf 1080977171541786702) (lf 58829979639883) (lf 58829979639883)) (node (lf 132506789404841) (lf 1044940126038065160) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490077) (lf 630578717843881992) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 927833891879370768) (lf 9003056050843736145988) (lf 1466531)) (node (lf 120410819158163) (lf 9150548926545760272430) (lf 120410819158163) (lf 120410819158163)) (node (lf 1974385) (lf 1004413777510744084) (lf 1974385) (lf 1974385)) (node (lf 3293515) (lf 8560235080896750436360) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 990873288056373268) (lf 7305658333200028598407)) (node (lf 16308953267) (lf 113260972589084) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029609626) (lf 1080983764853276736) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121131113) (lf 134148203995184) (lf 8121131113) (lf 8121131113))) (node (node (lf 10035244958226898321416) (lf 95668450885678) (lf 7305739408983605051434) (lf 10035244958226898321416)) (node (lf 1597507) (lf 95668786380846) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 981902374833176662) (lf 1876069) (lf 1876069)) (node (lf 9445859000902036996286) (lf 1062958370959122502) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959644171) (lf 954876383787122766) (lf 8707755013380910923826) (lf 3959644171)) (node (lf 59928551710789) (lf 119858042732634) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 76972189679628) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 8559955857719852957704) (lf 3309863) (lf 3309863))) (node (node (lf 127005875314855) (lf 8264925050528321617936) (lf 8707854105766852788298) (lf 127005875314855)) (node (lf 51132995624981) (lf 1008906378532094006) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248952553) (lf 105014500917286) (lf 17248952553) (lf 17248952553)) (node (lf 3342675) (lf 8560054939110678544396) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 9002839847275296391180) (lf 1597573)) (node (lf 1342130966160039946) (lf 954842291477413904) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 134705007206597) (lf 5100798010) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 1098983323579875366) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624254603) (lf 981891930814890000) (lf 7305793440084505690132) (lf 13624254603)) (node (lf 65424633159703) (lf 954863182198259740) (lf 65424633159703) (lf 65424633159703)) (node (lf 105181121531399715726983244) (lf 116556554731596) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056315) (lf 1004411580903374904) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 107214598045750) (lf 909828284765110320) (lf 10134659219)) (node (lf 47834057990151) (lf 11274911802) (lf 47834057990151) (lf 47834057990151)) (node (lf 7986815079) (lf 666607518017028104) (lf 7986815079) (lf 7986815079)) (node (lf 3260675) (lf 1004423677276291154) (lf 3260675) (lf 3260675))) (node (node (lf 1319067) (lf 117660831416406) (lf 8117477220718175928376) (lf 1319067)) (node (lf 16040714439) (lf 95662612414510) (lf 16040714439) (lf 16040714439)) (node (lf 68726792478797) (lf 1044957718492545036) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359035) (lf 1098953083654111240) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 8707773006888699510796) (lf 1409392645)) (node (lf 26941189316623) (lf 8265069165716397735952) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108007568553951382) (lf 1008922871206674490) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641205973) (lf 990896932791222314) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731940485) (lf 5100822556) (lf 8560235087493820203028) (lf 9731940485)) (node (lf 66524816023607) (lf 116553870311452) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 8265096221399022469198) (lf 1827023) (lf 1827023)) (node (lf 14020102025499227619420) (lf 909834883244310596) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14295408773) (lf 5100822592) (lf 1062958370958917680) (lf 14295408773)) (node (lf 1630345) (lf 113260972589132) (lf 1630345) (lf 1630345)) (node (lf 9076870068535266164902) (lf 891787499385962504) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 1098999268176199772) (lf 3457297) (lf 3457297))) (node (node (lf 4362346525) (lf 79169132396560) (lf 8117477227315245695044) (lf 4362346525)) (node (lf 63227623530515) (lf 8043708253324154880046) (lf 63227623530515) (lf 63227623530515)) (node (lf 7449927727) (lf 801722103908155412) (lf 7449927727) (lf 7449927727)) (node (lf 3293509) (lf 8707691939896383438856) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 6789167512429386874900) (lf 4764803079)) (node (lf 62125695688721) (lf 981863891926204432) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357961242) (lf 1117005965339246656) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880279) (lf 111063492804656) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 11275624512) (lf 7231952430489609371686) (lf 13892706439)) (node (lf 532543) (lf 116556554731548) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 963886876812034132) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 909835989198389318) (lf 2105583) (lf 2105583))) (node (node (lf 188437) (lf 116559171977292) (lf 9002839868166017318962) (lf 188437)) (node (lf 99740291233316286277107722) (lf 1008922876038611028) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905372803301) (lf 1062924286098661384) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440927) (lf 7453115184498247565320) (lf 3440927) (lf 3440927))) (node (node (lf 19596607492) (lf 1008898685172187152) (lf 8707773038774536716358) (lf 19596607492)) (node (lf 8929206034056162730178) (lf 1008901982364893230) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129722695729) (lf 990896931314827284) (lf 62129722695729) (lf 62129722695729)) (node (lf 3457357) (lf 8707908112678497615880) (lf 3457357) (lf 3457357)))) (node (node (node (lf 92918464454791) (lf 89619861569552) (lf 6789203541226405904404) (lf 92918464454791)) (node (lf 12416606357) (lf 123156577386524) (lf 12416606357) (lf 12416606357)) (node (lf 68725987057755) (lf 1117015860944044096) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034745) (lf 1004410480989077554) (lf 8658034745) (lf 8658034745))) (node (node (lf 9731956877) (lf 95662612439086) (lf 7305793452179133595690) (lf 9731956877)) (node (lf 680003) (lf 954858789789138990) (lf 680003) (lf 680003)) (node (lf 860261) (lf 9150666042126304673878) (lf 860261) (lf 860261)) (node (lf 8658067553) (lf 1099000917913403462) (lf 8658067553) (lf 8658067553))) (node (node (lf 119857170497674) (lf 1080977171206242382) (lf 8117513246216660074546) (lf 119857170497674)) (node (lf 59928551710733) (lf 1117024660258488432) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255266891) (lf 828739303625916428) (lf 8255266891) (lf 8255266891)) (node (lf 3309867) (lf 7231871349203642138632) (lf 3309867) (lf 3309867))) (node (node (lf 8486322024707362447522) (lf 819734301314039824) (lf 9003002015344788996178) (lf 8486322024707362447522)) (node (lf 6241820741) (lf 954863182198439990) (lf 6241820741) (lf 6241820741)) (node (lf 7852679219) (lf 860288695038050342) (lf 7852679219) (lf 7852679219)) (node (lf 3293529) (lf 891789696731316236) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 8117450174931155845132) (lf 1597575)) (node (lf 15771984011) (lf 1080943082922835984) (lf 15771984011) (lf 15771984011)) (node (lf 1098999269653364932) (lf 123151745286202) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329415253) (lf 860285396771553322) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13624369291) (lf 1080971122617221136) (lf 8560172037099036901396) (lf 13624369291)) (node (lf 101717107859607) (lf 4295442460) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160135155924) (lf 1117010363385823308) (lf 123160135155924) (lf 123160135155924)) (node (lf 8255332443) (lf 990893079467360312) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013723795) (lf 1080963977066709046) (lf 1062950674377408560) (lf 12013723795)) (node (lf 12027736550504384708614) (lf 131952670539834) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927719) (lf 860280996443275272) (lf 7449927719) (lf 7449927719)) (node (lf 3326211) (lf 1062964973599031378) (lf 3326211) (lf 3326211))) (node (node (lf 1269911) (lf 119859854671962) (lf 9002956965054864048184) (lf 1269911)) (node (lf 1974479) (lf 1080959575597252654) (lf 1974479) (lf 1974479)) (node (lf 13429734148749317144652) (lf 1098983321835044876) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3350935) (lf 7453286321284087955464) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3506545) (lf 9002956940865608237068) (lf 4630683653)) (node (lf 91277957943850287122169894) (lf 7896161305839299887120) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 712789) (lf 1117024657037197370) (lf 712789) (lf 712789)) (node (lf 1117027414004498644) (lf 1098983323848310826) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1140973575) (lf 116561319460892) (lf 9003001981259928535060) (lf 1140973575)) (node (lf 12416639145) (lf 131948912148508) (lf 12416639145) (lf 12416639145)) (node (lf 15101304993) (lf 9150548944137946316878) (lf 15101304993) (lf 15101304993)) (node (lf 1056891) (lf 1004418178778546244) (lf 1056891) (lf 1056891))) (node (node (lf 188423) (lf 119859854393408) (lf 1062960569982206000) (lf 188423)) (node (lf 15637979273) (lf 123156577386572) (lf 15637979273) (lf 15637979273)) (node (lf 13282196226605860044900) (lf 1004413776705437704) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277077) (lf 1062977062656868447) (lf 3277077) (lf 3277077))) (node (node (lf 794657) (lf 1080943082922541072) (lf 8117513256112264724548) (lf 794657)) (node (lf 102157552558725185994768402) (lf 927837189072076846) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194319) (lf 882810540257738772) (lf 16175194319) (lf 16175194319)) (node (lf 3227975) (lf 7748515291257270468616) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597689991) (lf 3473789) (lf 8560054943508725055508) (lf 9597689991)) (node (lf 1369155863667154960) (lf 9150666003643397701648) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 121510733439131) (lf 1008922871206674496) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577650871) (lf 122609640030256) (lf 16577650871) (lf 16577650871))) (node (node (lf 9346855575561) (lf 117660831776854) (lf 8707745999584586399782) (lf 9346855575561)) (node (lf 1564855) (lf 1008926169741606940) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 8855446078252865290324) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 945864779774967878) (lf 2056431) (lf 2056431))) (node (node (lf 466965) (lf 123156241842252) (lf 8117450195821876772914) (lf 466965)) (node (lf 129206509461643) (lf 981902377785966678) (lf 129206509461643) (lf 129206509461643)) (node (lf 136904835899561) (lf 1099000913752653832) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178789) (lf 9002641686692668473352) (lf 3178789) (lf 3178789))) (node (node (lf 1324087980348203014) (lf 6715398548333900709904) (lf 8707854103567829532742) (lf 1324087980348203014)) (node (lf 8929206034056095482002) (lf 100059853570102) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242032) (lf 1044916484390510612) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3457359) (lf 6789068428839538032652) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9731907717) (lf 878297594512916496) (lf 7748434233061047418900) (lf 9731907717)) (node (lf 16443138197) (lf 95661404307484) (lf 16443138197) (lf 16443138197)) (node (lf 51133398229021) (lf 136347764326464) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905775554745) (lf 1004413779524010034) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805715081) (lf 963865988708352046) (lf 9002893906963499352106) (lf 10805715081)) (node (lf 1728707) (lf 1116988376374771758) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 9150666047623862812768) (lf 7852564549) (lf 7852564549)) (node (lf 8658034753) (lf 990902975072010314) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127537679366701088780) (lf 113262784905294) (lf 9003001997752602951730) (lf 85837127537679366701088780)) (node (lf 59929625468941) (lf 819750794793762862) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846266603) (lf 1004410478438940684) (lf 16846266603) (lf 16846266603)) (node (lf 3211569) (lf 7453250292487068925960) (lf 3211569) (lf 3211569))) (node (node (lf 101716168335497) (lf 8264961079325340647440) (lf 9003056064037875679324) (lf 101716168335497)) (node (lf 5704818709) (lf 1116992771199696950) (lf 5704818709) (lf 5704818709)) (node (lf 8255332403) (lf 891817740720455718) (lf 8255332403) (lf 8255332403)) (node (lf 3440987) (lf 1044912086343614476) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p35666 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c6e38d800c8e2f1c5c00647158e2a0032387c70f0019076627c81d8a647013420c8312859b0b6416642d185b20b42169c2d905a5115e2558456871712bc1c5438f895e0e3a1a9c2f506a50d5e17a835686a30bd41a843c385ee0f0a905c3ff24154c4e17c9312a5c3072c970520d85f24832976c1cd25d94ba617f92e8a643070c95a52838e0a4a0a960c57b25814a7617e929ca5431854950528b85fa4a2a933c2f124cd4c7e27e9270a5270bf4949528185e64a02932c04b24c94a262599288849b0b84126439b896e0e6a234c4b308d10c4e17c831286d70bf41b5436585fa0d921b1c2fd06c50aae16f82aa855f0b7c15742b185be0ac20fdc1cb03f507de0e581f683fb072c0fe43df85fe0f7a1ecc2ff07b107d60e581f4887712d421d4439896a10e221bc4b5086d0aa616f82a8855b0b7c156521b81a2486a139c1cf04e5088e0e68222865b0bec196436785fa0d9a1b4c2fd06d10f7617f83dc886712d42194435896a10d2260c4b1098111c6259847088db12cc236446b896611aa237c4b308dd4c3e17d930e87af0bfc1eb5261896a4982935c2df24d516960e585a4a45b0134916531d908a18aa3a2c8510e89093e0fa81fb0a5e093a98dc24b01aa033c04247558eaa065298cc03f06111e3e428878ea4a349441344849909218aa98bc5c10be14c56315830910931edc42453138a1a0c4a988c06300da0d0a124c6ef049206ba987c06d0a6a0cb2986c0d501a200aa184c2f106114c2e1f3840107fa426a1edc2ff07b54c2620083fd2099496617080cf24b14c1e0db930582d20602981c1b910324c060c087518f5a1d4297fc5bd0b7613b2427c851109d4bf615d82b916094bee295856aa5f3018c0228084a0730dbc1be9038a38b428c1f491c487b718541ed52f785fe0be421252f5896a196c1948438a5e712d490f92e10cb610e2978d12f20ea0fcc8a343db824e0f6a977c34307220cb2976c2fd0b1a13b2975c5710112133c10b88210ef31e7c3bc4b1196660ad458852e9823a0f7200fc017003e0212973d2df25c14b96022813925c7006c04252e180c607ea1ebc4b3096a0f5a96fc5330a5e1bba96ec25717414b6e17f811d07b54b6617f83daa5af20ac392c80d0e4949160e5852b03ed1dee922877aa5ab0304121425185c20942969c4f50a894b4612692cd8b921714276430585e20c12821c08904310e5e1a18397065940de0b1815d1fbd408e81b9023203e0dbc8215023a06e4b341b69022a59f13d418452cd86e640de81b903306f2406a965d06502ba3e1a964c6dd0da61a4a963c6f50d6d4b161ba837123914b0e01d92bea583023c10c52bf89f60c2a3dbc80d0f6d1d064068740a57b0de41bd8f5ca43f14d490f52bb8b6a0b7412b80c104814ae642c885b10714ade37c82e8a56b12a438084baa56713e4958c03303a94abe3b8875ea55b0bec25b84b506594aae0b1815d210d4aa634086890ddd4a9e04782168f07214c3c152a582ba419a951c50109fa4742950c12707bd0a6616d8298a5070b5c941529f806a0c1a034c2fb00d20364196529d812e0d9294dc7a12533219c3bd417f895212ec0bf929790221d2642d8748a52b49143ed41f9839607e2949c09706cd487e0e5921ea52316241b3836300461a94276528f831e03c2946c16b08b14a2e04b8368a5131a941e6846ca50f12a40e2928309764a163d48815902e2052941c1c505d94a06291805d063d49fe0ea872380ea1d8442a8722a4fb03ec05c527b88a2128a0ebc75f03ad1a561d9841e8d231a5436a86908b43168493cc8310ec549de358837f0b4549d638887aea4e71ac4203862ca4e300e40ec526f8ade167a936c7b31063213441847198e32211c316526b8cbe054415647c78f8e214c3d752698f8e214c3af526789fe00fc204830aa4cb13a426a8312a4c714040ec52618cbe054421b473581e6216442d87348e7f04cc3b288350e7d497e0ca87fd10b61d52394c7c710a61ca292ec67d0d061bba92dc19b0332094437282aea4b31704128525785fa495a2d2c52b04020a7c03581fa8b43169426285a0a4af16340508366a4ab132c2a252538232045c0d752518f06214c422524f85c2093a926c4b70b960e6a925c8230a894926197905aa48f17dc13447c3901a1f0a922c867106d1eee42987c68e231c443dd52438002490628d81e2a47f1eec42988228faf20f43eb522d85f248b23b8c8530ee11c763e185450e3a20aa91ec7bd0f9148ee2b8856f21f11fae38c87eaa473146418e48258a8a1c4e3898824a46f151426586248f0f1c643c347bd8e261ef291ac66f200548ce33785448edb1db442a87848f9f1f3c3bb52318dea1782917c8550ed948b6287841d0625092e170824a8f9f1c743e7522b8eda21543b9476b90a61daa914c51b0a89489e4098737907a1cda912c14b029e00aa911c14d029200aa910c0c104a603ca90fc06d03f548763cb886710ad0bae16b82ea80fb01dc03e802aa4371b6c36b821b049d486690c918d06e2465a90cc37506f6462290bccab0886327a909d21323360df48c4521386ee0dc48c8490d921a2524444825711e52436909890d04a6227a90ac25504b22782909c25504b221fa908c06700d606ba907c25504b227ca906c04b0625482e1f283f72169482617883ff0609481e019803d00723d2a902c1c505d1) (ReplayFast.packedGroup 6 0x5066244848b08ea2b82a0bc3c7086550565a28b17272e29b256bc4890916120c56b54138282050c5fc54119956112c6484c3b8d3a1a6c61d540f8df21a6c23e9392a81b0ccc198820aa8171e643d1534b838a4d2aa04c79705a504fe0da86f5015a04fa947c1b50e721d3c947539b815a4e6aa03c0c3273706d49cd9405a44e03c2a01c0d503e20942a00c1c3095203cc39981570e3d4ffe1e38436a7fb05a416c81b527fa05f407080e70e7a1d140b253fd8e961d1c3a2871f01c605929fdc05503c94f8e2e593e2a7f306e49cd53f78d361ae29fac2570bbd4fce9ed8180a7e34fc4572849519554fc6246848915814fbe0a482a8a7db1f7c40953eb82a210e25dec0c301822ef2993c6f7264d4fa69868250a7cf0bfc17e846aa7cb16b42f153e381b209429f0c7530fc54f7e03880f2987b1a7434d8c3ca7a31b5436b93d0a7bb4da40c153db8e9e1e729b5c1690d3a4dac0c153d9a6d21ada9ebc21b249d4f5616c87970e3e0b4409d826105594f4e38984cea79f079c126824b0dca4f3a9e8c1e704a24f3e0d282aea79b0f1c930416f816605bc04482d2a66f036499b53cb8e361dda9e4c7130f614f1e0259312a78b1d240c15349838a4d2299dd33b07194f0e3fe8810a7830bac0c193bf8e9e1ea29dec0c301e14e8e9c58308827f166c9d1413d827e04f413487870e2d4eee30492da8fbb1ff43ee53b98df24dd29dbcffd1fea0db47fc53b586e244b29d9c6570ddd4ec61a393af8b720e32307c60f0ddd09062dc8240a75b15149d5c7130ec14ea69d4837b06ea44929d4d12906e244ea9d3c3c708da1b7421b53a58e1e075a9d1c0c10b6a4b9a9d0c16903054e7e37c82eaa6774cec078539d836a20bc9cdc48d27331bdc25d539782d21a7416953958df24e4e17593918d72211c3d1472b81661514389872a8bc702ec0c785e2a71f076c105538d831e4dd29c5c7690f714e26351834708b14e1e91182aea70b03241c7538383b60a6a9c0c5a909d94dfe05b80b500554df6238846f078e1292417c69d02d20b6424686f7037212a440788110f2e1d2442382d305a206040c186b90d6e4a3404485710bee0424056859f105e1dc43c1875d042e09a432585b710354dee12c93488b631e0c3ae82690c9616c440d53478b664d1a9bcc25301824dd29bbc04901714dd6175934f01e14dce2da825526aa4dc642085dea6df166c37a849502d61a6c1a386b926b611629b6c7490ea94dae35c93698ea2218a9b3c21304594d9603181f8a64f4c9c25d528fa51e060a9b1c52b03f14d862d9838ca6bf05ac240935d8d3611629adc79f10c14d6693c85a2a6af04c40c046c18dca10e22f1c2d30426493a2eec5e30d8217729aac1b726a71c0c17553518d721b1c2ef534f8e721ea29a6c0cf249d4d2e38282eaa6931c141759285a50a12ea9a3c0c307194d1641d85e0a687060c94b84ba90831eac4205341838e130299fc4bb267b205441f533b8fb61cca99cc5c1249d4cde2e5924ea66b16e412152f1a6164bc2999cf8907fa3e5a998c0ed265a060a997c0f325aa1782996c7370e994cae3f587b4a6531a6c22b53278d724c964238810a5fb4c8491380f2a5e71de43ad405f80be01840d752ef832a207a973c0f10bbe4b5639d8840a5a3006404252cf89fe4c52962c32308714b0e34d8854a57f030c07952b781a2092a953c03f26294a7e2e0824ca523084c169528d8d6e13e435c528789fe075a124c2e1049149de17e92eea46f13cc91b424f8396093a939c2e125a1496e0e592e682ff06e40bf5239806649fa910c1cb25e5471698591c4a41313e4939520589f249da588c2d7250d21c61bb92c490df0df4961486d806a4b3a435c2dd25a921a697e8b1090cf0b5c95b486585e24afa42dc2f1253d21662bd92a690ab12ac9464853833a496a428c2f32471213601e9262907b0bf4948481789ee0752176c2d705d9090616e824086b30bd41ac480d8382488225dc4a909750c661798318863f0bcc18f429b85b60a6a121c2dd04850d5617a8354859f0b64167423f85ba08fa401c2d724090ba616b82e885cf0b5c17342e585ae0b92183c2f1060d1eb601f920886070bc4181430b85e20c2a1e0c2f707810c6e179831a863b0bcc18e432185e60c821dec2f707790f1617b83c4877f0bdc1df44558956115222cc4ab08b10e36257838c8ea71eb43a947ab8f5a1eaa3c9c7ad0f251df63d6877c8e771eb439d4195902e06523a7c8170e9d1f6640b87d88fc3205c3f0479f902e200a39cc8170e7100363cf800c8ed31e7c3b447318f3e1cc2393c79f0e4d1c6e406871a8fef20343fb472f901a1cba3f6c80d0fd920ee41e883a8fbf20f43ef460390a2180a08ac85b0229211e42d88588ffb216c3fe47d590b61f523ccc85b0f31206e433881a8e3f219c38f47fb90ce1fea3edc8670fb51e5e43387968f17219c3c54835906a211a405c83510151fd641a87f48f2b20d43ca4809909a20223e5c84d0f951e0642687808e5b2134396477f90aa1dfa3aec8530eb91c3e429870e8fcb214c3f246d190da1b42421c8710da1208643486d0903f21bc368481d90d61b4240dc8650da1180e4218602899f2074267475d9036133a3adc821099d1d6640f84ce832b1d6c0ca47578eb206523a9c75d03291cf63ab81948e3f1d4c0ca41158e7a0452006c71f0019)) (q (ReplayFast.packedGroup 6 0xcec70784f71bde382c1fc866f0c56212c3b4881700660cf468d4dff803202e26b3cdef1c1605bc6d2949706f60db46b38e030092025c05c8def1c16525c1b68e0306f6359c1bc8e130b0201040e887670e4a4a4c1c88dff01ba03ec68d805700e9525e6f78e0b02de3694a2f84032939517e020850328bd4eee3b481d49c0f4efc0c04def82de36946f78e0f292e37ec281804103aa1d9c3db949b0082140c0b78da5034e1ba421c830907c20f941fe8e072776385aa4ec2871c2d526e6f783351c1d525e2849322a4cf0e4492b4def9bde381c29c816f1b4a069c36d86e9086e499c6fd922d0832385c345832f0cde0f9c6ff842b19a9499e27b804107ca37de9d181d49bdf13dc29c816f1b4a1b6c374840f1bde4c8c6fd804103aa1d9c3db830907fa385c14286090d2618fa6f9c519063137be0b78da5081e13dc26a92db25d2116c7018def1bf601040ea87670f6e010427b8309060e0ff41b78e170a16384a6f7c1a70dd20cbc21c416f82de527493345d388b64a2a12fc08f0af60d5a0b7d49b007a514c3af87670eca1e0c3a088350266097c0b7949d1c2d05be0b781b7057a18b431586f905760ba46fb87a504ea1e3c6f9942d04d1097e28184f71bf6383c19f949682df05bc70784f70ba600f40ea8765106a528412f816f1c1e1bb436d82830456384c2f88def0412175c59852678802385a12fc25f1bf605bc70784f70ba600f40ea8765106a499ca50ce17057a521e33784010c555206337862aa4cf05bc70784f70ba600f40ea87610e260a0c6fb86792901097e6b39487045a05bc70784f70ba600f40ea87670f6e097c9338e1705060824592425fa94205bc7078def09ee174c01e81d50ec61e043b387b706e2380c2c080ad04be173c2d5850b1c2e102418454a182de383c27b85d3007a07543b38741293604cc535840904120a0c70b548782de383c27b85d3007a07543b18831044e384c6f7948706fa5232a48c50f2921174e6d282810ba5189e3b288350c4d527e15c8b7c8ba70a1c0b78e0f1bee1b6c3748e170d1a19c41048b3282df05bc28185d28f2b182431f416f8f2a385c0b7949d8506057c6fb5491882e48323cac2bd02de00f40ea8765106a1e542009490857b17dc15e8df2a92305bc16f949117d1526e08581091c0e4d646f954918c56526c15c8df68f2b05bc01e81d50eca20d43ca94911be617dc200949b85be18ac33182c7040a525e0ae8d1aa92305bc01e81d50eca20d43af87e5057a4d6470383f50216522e3158951888a0f023cac16f1bee056c68d89510f2a359a9acc2df1bdb049c30a827292a325447098505067e37ec1b88e030bd6341e2c085aa92a30df42e9479582de00f43ca81d51bee1d9441a861902560a2415e949a8f2b0f842048dfb0b6f142490642bd85be17cc2fa8273024e381a0b7cd0705aa0b7c1708da505020a1c13d8df71c2e37cc28085f7292e384ca43816f1ace08946f681d30eca1d8c41a8831057a25446128bf517462acc313862d0b460b2416582910b6e12443a38184857b36941438e170a020a040b78d671bde074c3b187810092525c70982bd0b36097c06e80b9012e380c1b785d3867637ea15ecdef03a61d8c418948705c2167c5928b97040e095c07d8a1282df3694a4b8e13290e0a1c70b850104f637cc1408df71a0e0b540528039263e522c9ac875f0ece1d943b186af0d561e0c39788350f2a20c42cf866d1bde52442e98673008a17dc31583e1057a0a4409c882102061e64135939702dd19b605293668b6f1404336881b03a616dca1d5497a92e09ec6f982871c2e17dc280828103aa1d9441a949d0c560f841159491008a04e408e83e71c0d52466f78207292152761438e17050219cc6fb549b8ce618aaa4bc0330082525c68d5359a90e4c7ca459358a90f15c4a438deca93320c42ce5497867e37eaa45c37f06fa382c6fd85092915525663d82b917e108fe2da823f29271df442154919ace06ac0ce8d1b0202039c4e5548f89e252362eb859ea9170df49918dfaa9130224059548785c215b42b782230142380aa42c5712085520e3968762a903151428c832f1bfd51fe3b087130ec620c427b85d70b3e13242a0547d8a32015c18f547b8db61ba434954798a324b4aa3bc60102260f02a3ac1d50c5651ce41a8764a8e317dc315546f8c124ba2a36c6db0dd21a2aa35c2df05c251a603181f4a7eb16d49fa546785b21a7440d54658e06070412c9374a8c71eac42154618082517e181945da7160752a2dc1cd03960932a2cc3d50875515e38385650be1183e309860ea8ab1a7435c427184e204a43048288a7af00ac98693d6a8a700f40e85451815a06d40c1544fa49e094410e81eb09d94ebe06493aea89b1b5437285f0a8971c243475449819603340155447a69e0bb2a22c1690d3a0b42a21c6f708ee12eaa20c48d030550fe3c7879aa87b12549b5543b8ed21d6aa1cc50306114c9699286bca86f11342218cf8a86b488c015826d055950ce9128438a863191415c867aa85f111467a542d85720504a15c645053550a62068470a84f509c8d386732405509e337867923513346222844b19a150260b4869d2811509616c869d0b66206aa11c151087547be34d9326a36f408c43891b706fa47baa10c44d242d507e0928121035d50761e784a0a8372c7c5bc939714f1) (q (ReplayFast.packedGroup 6 0x30c2eb85d1267552e6019875f102d3a061708e3f8b1a02841114e1f83aa1d8472b87131c2f175c2a14d1fa95e1ee238ec1d50ebe1d843888713063e11142a246e382de37ec16f82e10dc6134427784d309aa1424287850d03fa014400c801b00c6088c1398d1f061a1c747798f431d1a3d1c71f82f30a3200cc2b881d50ebe1c443ae831f0c0210a496c8f248e3b0b7c13982e104461c7473c8e871c3e3a241798519006615c40ea875f0e221d7418f85f51d011c7616f8273034e1ba421c92d91c2e52e438e83e71db952e633794209c2f17dc7748f19006610ac1f3811303aa385c1e04d298ebe074a68fcd5b1aaa34d46a78d1f1a5215c41798519296f19bc2fb93d3a7a61512a5ac81729674eac2a154ab8ae21d72a10c5190a8a33eea55882c8e3b3ba473c8ef3006617dc337862b28e6205a371c16f0dc61c7467d86e91bf6069c21c82df05c20c4c0078013009a011c0fe8d151a6a137496c8d4108560fa46464cfb82de0b7c17094b703ea0cec38e86e329660cf467d4e039c06508464d54b3867a1ba46fd81a7087252cc69182c5296952de19d871d0dc605bc028806319f637ec69a8d4f0a321ba40d384390db6348c27b8545296a208c3458711082252dc18f4cfb8dc61c7419d94b3056633eaa5bc42b1a8133ee374816f1bf6069c21c8445188e06f467d54b585c2485c6278bb10756094c51854b39a9e1b6c16f86e90d2634b433c8d3aa963113464d4ee38af60d5238ec6e302de3b8c38e53ad84b2095c5cb4d3b9a762ffa771c33b0db606743748ee3245a4c8c34584c11c053b8e0198dfb06763b8c0ae8ddd0a3213dc22293aca95f1da440b4ef980260c4a719c2c50d25384e50989e504aa28ba701c429088a485a69dc2b50572313a38ec6e302de37ec0d382df0dd20b8421c8c4717f21c7492281bd056a15a467d8c9e8e3b0b7c37186e902de37ec0d3843905c205840ae81630e3a380c1898c8d001e112c69d81f49c071ba40b78dfb034e10e438e8e7d19f634ee1628c9e99f70b7c374816f1bf6069c21c8bf9188e1bfc414d42d0f161e84174471d8db61ba43498dbb193e48b46d246e382de384c19e871d06761ba46fd81a708720f8436d819d19f63be43718d151a9e20a46ad8411082e380c6a084c10c763454085842b1a8e146413e8d290c020f043f387bd06320e2468d8d3b08a633b4715c44d19d120a628c84f30cde151441188290fca20d46eb8d2926b23504215810b0bea0f026ebc4f31c551b8e1798e13067633ec1f086e30db606740d180571c6652bc0ae8ddd1ac237a428c84f30cde1514411871110a20c7c1c4842b1ba24d642058db50982375c2fb8f2b0eba11bc2b69292a95f0cec208815d00ae37746e88519295d38ce36d86e91c65528618f83c1293b1fac3e0549b89ee4eb69d688169df305bc6fd8d3502de37ec771c15d1b8933ee709833d07c237ec37186db033a068c374922d2646104c345846d0982528477c8ee91de63b8c76e84f30cde17d467d94ab10953cae2798545105220d467dc625091211f467d4ef9833a1b6c26081a30dc611b4374868b1bf6069c21c8ef91e563c64215949b29393be602b86db0dd21a2c28c8ef91e4a52be215831f295b1f14a55c769295300cc40b4ef98a3213cc337854510461c44428831f071210ac68d8ef9068e529e2218cfaa943067436d84c103461b8c23686e90d16069c21c94a0a94b13dc2a294a3905a3b5e3b481d28e3b05bc76b833d245a384c19d841326461b6c374868b033a13040d186e308da37ec0d384390e3a528669a8d4f1ab6351c6a0866f08565276679847519d91c760528dfb03560674080949d01ce39447338e5d1cda015c28c842b09e619bc38e831ea93b1b6c374868b033a13046fd81a708724a2ca4dc2811b49525e222844d14954a2e527844314b53b5e19d816f1bf63b5c6ee8dc5067a345401780571b5a13dc073927e9cfb1b6c16f86e91cf93b5e19e816f02ba353c0af8d2d1bf634d428c803709ee07543b087130a8a19bc1418d5a9d5312bc06481949cfb0b1c719c63b0d1538ae2fb94869c2737ec16f82e10626003c0088013005a0134023804b03ea07f426d84dd0a2615541118e1306ce0da41c483a108a238ac6b0815d1a1d38ae37481a708724b6416f82731c560bcc7198ddd1a2a36a46da8dd109ee015c0448113274938ce96c8ea905e64b6468f8e331cfa10ac1f480a9147d3aa6179808903a239f43af8d410e2210ac18c4e2b9dd2371473c8edd09ee042430083e903aa0f0c70bc7ed0ecd384e16f8273034e1ba47098e1705ea022c76b8ea91cfa3ba47158e7909ee15ec0ea84390ebe4b643ae86011db93aa617a82df04e6069c3748d1f1a9e34a42bd84f70872075496c875f1d52350276bc2f505be09cc0d386e91bba36a46da84f70af610e40ea92d90ebe3744754c6010eb939f602b82df04e639f4388870f063e042c0848e8188524b647404e7d8ebe514a70bcdcb1dae38bc69d8e7d05e6022402b81091c1e514a709cd931ac236046b88d871a1e35ac179810900ae023c40b8e0f8e361d9a705c2730511380e37181a30822105c2364dfb85be0b846f7c53500da07f26d2cda50cf219cc7a14da59d4219bc7544d678ac61a2a68dc2df05c20d8c1b284db003207f215ec581251505be0b78da51ace37ec9168e17057a) (ReplayFast.packedGroup 6 0x1040ea87670f6e4d646e883e50611077e00381de9d7709ec6df803d26b23aec0ea8765106a1d7c3f2810b1aaa0fd42fa948aa95f0ff41f28f24a913166c9734f1f8ce218aa774c0411cf34e8c40b4dfb8082205c6e2c7670f6e356e1ff83089aab09f47684d4f9c4a351e1188e4a9a5b114c1ab4d15a4f2167a687cd0f006a00bc6bd4d0f9a5e00ec687477b9ad63a046c346e38a32150a2e8c7770e5e52220b7c60925b1056e0b786e302b617443bd8d1505be0b84922820302c60a1c6ad4d158ba20b7c1709245040634523bdc5d105be0b8492282030ef634560b1815f1a291dee2e882df05c24914101877b02c634ba68dc089011638947408eb48ef70b7c170852b03fa006c007877b09fe4cea3bdc3e10271174616f82e10a5607f400c8051001e491410082031bf63a3c6968503008207543b3872500ea174406e80b88ba33a547228d7500ae346a0adc6e302b60ed627b85031d89056e371816f1bf60ed43bd8ec51dd201040ad85d11a9e015c0ea87670e4a01d4733816f0ba2353c073822b1b2534d63c7873c82b73a8436d86e91a6a353c0ad8ddd1a8e0a1c3464d479d420b7c10888689a6b01040ea87670f6e0b7c170806303fa134426e947b06120f841fe863f1e851dee0b786e3076a1b6c3748d470cc63714346850b0ef60b7c170804103aa35043b087131a6a01c46aa8513042207da69acdfb05be0b84a638d350a82018c2e78f1e9b8b05bc3718e789aab01040ea87610e264b4a6a3c16f0dc63554a5782f1008207543af87670ec21c443db87131a8e21b41f08409299253349698dc500ae52f26e2c16f1bf60a046e254cd9bf60b7c17094cca99337ec16f82e129925336289851903fa3714a65c00f003604e2a64c6191b4a4b4a6a3c3b5008207543b0871305be0b84a6394c900c607f426884db1a8d53266fd8d350cde3502a57c1d30ec21c4c0b78dfb0dc63abc779c519246535560b786e3076a35541f08ef3267701046fb4ef38dc63b44285877b82de37ec3718eaf0a32164416f82e103a61d7c3b387610ee21c9438985450a86173c37d85ab09b616042c181fd1d6a3894028806310b234bc2da80330ef601d26aad4a302de1b8c6fd8d551d5e14642a1816f0dc60ed476885cf1dbb142c31f84e30b5535560b786e3076a37ec02081d50ece1edc1848d551de63b741438dc49dbb142c1f987951db9355602081d50ece1edc18485190a860ffc0b786e3076a350428c804103aa1d9c3db83090ebe1c4499d8d551a2a174433c8dba9aab173c16f82e11aaa018c0fe8f1989a23c626aacd551ab54cee02b843f063d1dee12b93f50ef621aa943c25904ae2e6278fc1fd1e33136c2d54e799bf617441a14e518b024a4a6aac50b05be0b84142863f09ba07dc0fe80630421351e2a185cf0b5535060208d4103a9346e07380748c3b182408e841525b117460ff946a876b0ed46fd861d1d5e3b1476585191a3634bc01985d103a9346e6fd8eaf0a3251ac0ff8e4b1d1e175c33881d30eb74eac2a0461d876a37ec3ad94c91ca2532430e80411a363554a3581ff1d4e07543388d418ec21c4ca3c4d1b808214642fb82f100ae52e499d87110eba0c24183831d08060fc41c483491e623c7c784845b1a35187630e94c88eb70ed46a08e8700824d643ad8f189a830bc46fd8d411cf23bb402093591dba17d41f881d50ebe1d9c3b287b7106a21b4432862d298e165c3ae4d41a99e4d6430e8f1f00821d6e1f88df68c3b010428c82f103aa4a1c3b387610f6e1c4c184830728f2150c30e85950eb90ed66fd82df0eb6532ca6783b50036018c139860b1da23bcc6ad8f47006a53321dad4cf05be0b840fe8513076a52ba2e8c7610e26150c2eb8e4a876b0b7c17081fd09ba09cc08d93591bf635041da8edd0ba237126a0cf1f1bc61746020881707e64e8a1dac2df05c207f426e82730042144c26d82f10082205c3af87670ec2174438887b70e26531418483070a86351c2ca83671a821d741c483b50631533e6fd8e731cf23a2402088170a321d8438985430bae390aa66c5d103a9532e7628f431d0e01049ac827f1e3237741f98df68eb71d6c76294c9a992353c6fd8ee900ae010479e82df05c2399c0ea875f0ece1c4439287b700ea216c06e80e706de364c7818097299607f400780b8a997136c289929307120c72a64c0411e7a07543b387b7060e0df41b78d931e0652fe021809724f952ee04480b08eb752fca63875b295f3b2c72585d71c3f52cc0e9475b9bf601043ad8d551dda51ac0ff8ea7102e1d843898e1b8cf251e23adc041298e53146a38e810eb615c470d85d729691d6ea628d470eb617cc3008d409a8f0104a638e1e9a83010416f82e1295e35040ea87670f6e0c1c184837906fa0f846a394bb1a1d52be02094c705be0b8403181fd09b607543b387610f6e1c4c2a185d71cba0c1c1bc837d1cc2174c6b6475b80820bc4a6394af0eb5531e6fd82df05c2144c28c81fd00c634d2a62c36f298701040ea87670f6e0c1aa60c36f24dd52fe6fd871d1d5e394677680411bf607543b387610f6e1c4c18494bf0bae3942a5fc44b0a9152f6222831ea977116c04b83dd06d2006c26d81fc8ba300d43b387b710b60df41b785d08e3b146402b80330e394cee0198d1e8ba3146402b875f0ece1d8438887250e26214403a85430376)))) (q (q (ReplayFast.packedGroup 6 0x3c1e27b92709d17114ca6a4e21a91a36c23e6cd5307c2107420a8e8b1c4202243e68f171e023b0c17b857b09ea00ec1b8830b0f5e1ee43f2827f1d0a044c30083c1001a1d7421580511cff144c9568ee68f9b354c1f0841d082a3a2c71080890f9a3bec75c84f500760dec18587af0f721f9478384cd1e3a09fc73f4f1d882a3bec17b83e1096a12dc08983c1001a10ac76d930f1c0a015419b8d3e9e0f1f9417b808904fe39fc0898601078200343ae842b00a2144c9568eda8f9b15ec7838ebf08a61f32783c37509ea00ec68f830a9c4338a47188e351c7213d401d84532a521ebc3f294d504fe3882745c415083a0f841138e8b1e0e3afc75c8ec308a615bc3e6cd2d0f9a1faca6a827f1ced3c1e1be8d5309e25182745cd531e1a3cd47918ecf06e2114c27a803b06161ebc3f294d504fe3a2a764c4b3096e4a72752c84f1039378638887e507820efc26583470631354e7648de102be3a941418d529d930a1c6a94d979b2e12c425a8cd599aa110c6704d97896212d4668c44d19a10c7602e85230639354e6a98ec92962543c783836d2a3a3cba6a9d4b1096612dca9a8d97253a3c1c78e8f4106e63cbc9e0953b067a354a78ec4b7296212cca9a8d97253a3c1c9e3833d1aa63c74a9d8f2eaa6b54d4783837706ea3d04797952b1bc20cf40ae8d52aa6b546ca7c8f4106fe0cf4797953b1aa51c5e3f587169e3b54d40ae84531bc2549c78e553b883205746f055398f9636d2a58d537096212d4a5855378db212c425a86e70d16485aa58c445296154d636c84b1096a1b9c259868b1c5654cea538cec9c5712c425a84b3088a38aaa98c065255954be20895008e331c643da552d896212cc20d849caa571434991552986e20c2aa93c41329fd549625a84b3096e0d941b1802109c60f7aa91c419093d548636c86e70d25547e25984b7014216341b547ad8f6a1eb2a8ec4b109661282a8dc4b3096e0d941b1801109a60c4aa8cc8350c49545e2d980c325dd543612c950caa2b12d425994fcaa270dec185551183de13b2120c0c904811cb639684baaa1f12cc25b929d29f2365c1be8f40aa1b1c0c2d981c12a0f48a4176472da67a178238ac72d0e29540e12c8b2aa68b21042ec5229a68a1e9a6bccd972a06541c9148679050a35e2a85c23103c548a6a81950b1b2e13d4914882b0f6e0104184550b87c20f94a7f8d8aaa0f540c6cb84f51b460ff433795072a13010498a5507896a12cc2f985f51b16541608e83deaa07365c6b28df7807e13d41ff8df69ae712d42598103021604246c58d730c2a0f7aa7fc4b5096653faa80c60907ad53fe08e83d8a9fb0bfc95054fb851609a26b4cd85261e35a2a7cc4b3096e53de2c08362a78312c4259849ca45313d425a84b728f2361498792291ad14e3624a80ad036a1bd412c938d27814ede2618308a7271be434d9392a7534ea49db54f59fba41ac1b890668bff17fc34e826aa9e71c1c34954f1a792150aa4bc4f50cf21512a43d4972515254627994868fdb1fb44a854ef80ba078a696c08b06ea34b2a76c73f263d1e263f68788a9d752741de54e5876611cca7253bba7761fbaa74c3a90949539e337844ea9cb11a42298375191d522e1fa85f50216522c42654e38b020d9aa45c75f0eca1f9441a948aa9c3113464854df8c4a536e2cd853ea993136c0fc54238b1a0da29d5d3ab03a9088e111822c8163022c1bb80b09b6b022c2b78db4a7f71d9441a9486a747146402b831c853b0a740fd4ebb8a364fea6ddc5190a8936d61bb83549b534e5c37c940b05d1366613a82109ad70df41834d618cbe508a6a7c03900663d526a3c45b25d11dee1468d74842b0104a1c41df842a077c2d8c3e1267508de41a8dd6842b077c1f08d5502b639cc6bd8dbf042a0a3414982951d1e351c1158ecb0ef600f46aa8e73021235ec1128e2503aa1d9c3a0813303661d8c3c08765106a1d7c3c185711a12056c16a82e10bee09ac316920905920b2c35794db0306392c11b88f10e8e16c412d4d478a021dee1418ed0842b00f4084815b0ef61db20efc1df0429341628085f703aa09a43c1875e8edb34143af81d5098e130c134876d03c134163b5878329911dee1128d4e842b35ec1128e251aaa39cc6df810902b60b843bd82151d7634145cc82831da208ac4268ecb150e2f1c3af81b70d621e0ca6d4d05844a38946a3815a842b36fc20082148ef736fc2fb82159da20a0c0af8e8e83bf35540ef8d6107fe35546b882151ad61dec281804103aa1d9c3db82270616302e1b78d98842b0424682850300820bc41ff82151aea0a0c9d18d9e842b056c16a82df05c20a345f18b8117d607541648231047608543b3871b152e302c02d81b7273e1c7c3d041dfa67636d499d8da907fe077c1fe8de883bf140c020815b050608ac0ea8dbb1bc636b43af828d0ae208c43b8876b03be085aa6ec1b7278136a611283ff1b51536e134826b051a0b24a6cc183277e219a9d1c50300824e8c4264ea7851a3a9aa6ac11329a9535e28194c6a9ab18041e1533b8a064cea6dac3ff1b6908de0ad82d5046e08e497754d38dfe0bb2a68c45b06c9533e3a38182a99b134c271863ea77307049dc54c983c2132c1344dd18ed6078a6aacdd10a0614046aa4ebb9d1e057c6df4dd19d7609ec6e883ff2675531e02081d4a97b004c01080b89ba3) (ReplayFast.packedGroup 6 0x37246dc85391bea0d541858d690dce1b6434984c3099612c42598ee9094e3b244248e05191e370c422884b0fca1da40ea80050786114ca9186e09c0b10746cb4df98a7237d41aa851b0a3236e433c84c3099636aca9394ff191e129c1f095089beb146c28c8deb82be36e26eace7b261e37d26e4c4b5096e38249878ee09b87130c2658f1e9a3b12d425b8d39261e34726dcc4b5096e3a5c9878df89b631d7c9314d69896a12dc6b44d7983fe4b823c3c23110b11e1639387c4857b0af41aa82852a410af66bc82bd06aa354c91684f71b56129c75f8dfd050a3a4c13f8e770c02044c14682690f0a1e1c917876503ca00040ea42bd86aa36ac6bc82bd245a3afa15ec4b7096a4c3c6bc8db106aa0c2c70c922d1d2648b475984b3057a3ae46a9952d1d86114c25a84b30cf233b62158cec9af3354c27b83551b560c2c25980411af2075415e87670f6e0c1c184952d07ca3c5c1b68efa9b630a141aa4dab882a53fa68ccd791afd32fe07d92f886ab0c2c6a98d651b62379c1aa84f7197e370c0208d1f09660af47028dce997f12cc15e8dcf09ee32fc9e394910822376c6ea8453067a0cbc68c8dc900ae10ac18f87111c56492a1aac30b1aca36c46f38d5306aa370c0208deb1b7212cc15e8dcf09ee36ac702c30706120db41f093c11bb536ae25982bd1b9e0bd427b8cbf0f5e36ac3ae4355861635946d88de71bd636e425982bd1b9e354c65f86d9096212d437393c707c21a2c197866f242e372479583551bb536ae2bd82291b5536c61858d65096612dc7898e211c0a37ac6dc8d53197e13dc17a84cf0e2636c2702ce211c090dae25984b7012e0daa710c56f0ae2373ca8f8daa9c0b354c77b8dd52a02381420883e11b86376c1bc84f706061ecc4188e209b6332fc70b8db09def0c2c6b28d531dee370ca488ddb1d92373c1b98453096a12cc64c842b065e372277bc4b3096e3bdc789d29d1b9d3bde27b94c49b7312d425985f50bee3754a7e8db89d5b19bc3124e7f89e252aa70cd22d1afd381620695009b4f164c29f4d2d80aa48e2185c30b29f20c2ca8f8d0d814a08b266ed3c90611336628d805503c5333e20794fe8f9b0dc4183435588161f342158dd4862f12c4259841709390c2ea8e83550616376c18b8dce997f12d425b851b0a32369c9878dc8862f0dd46f58d530db212c4373868b0cde3364560847919550c2e1aa830b062e32fc66783752a6d33662598ca4999f0c2c1aa8317197e0dd4a938d530cde12c42598f2908a6328425a84b30882326265fcd531e26333c3378cbe999f1b64373868a997f549c77d84b1096a12cc1978edb085633b46798475193d212625a84b70a361464702930f1db515de9f0838c894f12d425b851b0a320d3e6fe930f1d650c5e18583551aa61b64373868b062e3ae476a866f0aee37f4253851b0cde0fe427982f5069d15de76a866f07f213cc17a84b5096e4c3c7598519094e0d3e2298ebf0d2a0d3c2f9875d2639129e25884b5096654ca1ddd30f06850c5e37383550db21a2c1858d53077619bc42483168777354c1dd851b0a32323a1ddcd53007613d41fb95130f5e1eec78983bb0f621c4c3dc87270e220bc437386d90d161bac18b86750cd219e47568cbf023a1a5426e84a705fe13ac18a85731c324c441a1804503fe4f5c9b24573888a4a02253cd0d0ed6354c2538c8f1dee1d742bd85730aee210c3be92ad066e01446af854300ea4aec0f14cbf896212d4259841f1e52114c66c8441199d212601d84f5096212cc265851b0a32323c4248403083e544c66e8ce10f6a11dca8c4849807653fc1f088492a25323e25a84b71c324c3c77b431786f600ec27a82f109660c5c78983f72a261ebc3dd83bb0eba32941a7c4b1096a12dc1a78cc5088632fa34ac4b5096654121ddc4b5096613342f98d2d2a0a3ca218bc03b09ea12c425984032a261ed441a8317083e337467084770c5d0c5e20184f5096a12cc08e83df0be618aa185c3551aa612d42598f011e76022c279830b07c20c5c1dd8ec30d2a3c5c17f92a11d0a17dc33793148d2b3c041aa808b0616354c79d83170d2a0eee6a98f3b09e61b6437395271e2e1a2c33786e105ea12c425a84b3096e1f342158ee7261e0ccc7068d4b00aa1514411870f0776529a3e6c4b5096612dc6768cbf068e327a18bc3e10dc20004002803b005e3b0c6a5952706663c5c77385f508565282185c30b007600bc761833d1a950c2e79d94ff1e2e17d46a984f31e02022c3e68acf1d860fc41b884b5096612dc6468c8f19020c2c1dd834f062e1eba567c04d26251f36a7f8f171e6a0ddc79d8d530db21b9c34583e70cde3252370c4b5096e146c28c83b99c1a4c3c77343558f9a2b3c9168f2f0dc20ee476143178f760bd418b835487730dc401d8d5309ea540478b808b05ea12d425984b71d1632346478c8106160ee41dd834f0f5e0c5e387875d00a20c5c73f4e8baa020f9478b46e19e5e1b841fb83751d151b861ba95010dc212c42598ebf08a653946508485194d3cbea808efb1e023ae41f5837b1d1712c42598c8f192211dc64b4acfaa0212cc6ed8dcf1baa114c74583e3159d3a2e6e78ddb2a02375422983750dc2539425884b3090e32823e6cd530f9a376c6e7837507c23c743f284f700723c1c3b387b70616370c208827d1baa3a2c6dc4f1d8ebe)) (q (ReplayFast.packedGroup 6 0x4fae14f81faa7c30ddc1c653d78f5e4dd6388831e8d3f0e4c92b937486af1a7c1ab53c9834a040296bd2d700e94f062e583b0a763507c1ef539f8dae1b9434553898726495a9bdc72f01614de6067824aa3eb065c0d08100a09347448fa837120914dd62e692b706cd4a4e1c99292a6e71324a47426b8bee04241355325a9e20c1a98ec109248d4c5612b8542a55f00e4a7652a7a8b64f5a950d2cd289d4a6e0e093749e3f13cc78f4df5838237d2774c4f51dd11f3601d87cc9c2f13c470b51ef88ee47ba6a0c4f51a81498e0dc9440a4b71c0c9b9525183824de2919d46b24b5485e1fe8e2a9bf714946fd4cf3889633ca6e4c1c31b913d0601d95289e5f13d498c4f2b8a36525a754c2dd1d513c4e06493b082e305c49c44ef983864dea764c5031d9137e60a68df89a9f01046a74ef78cae5162770c1b7273d21be178886e90db0bc443648038e0a200a76ac41528dd3b2602083069d7f030c0e08867269e03b274bc4f510b53a4e281840528c139ee0448e798ae2085a715c4ff0611388622d83689c33197c9f54e158a4a149c37742998c8a0a62704c0950122493a702c4bb27da0e3a700c7010b364c949fc4dfd8042004c07e80b89bf715f428284ec9bf307b41574df584a60b9494d886a9be3100c20490ba9bd70b0416281f699e7112421f8cf29bab170c2764dc984ae0304a02932096231c145884dc5818616cc1c74d97813e118c1b44ceb8c761a421a7c1b727410c5e6cb834f0a720c5c9168cea9b2f06a425884b50966365c2158ad91b56326c23f8ce89b5712d4259848b08f2326256cc4b1096a12cc55c8ad908ea2b6a6cbcd97069e54bc29c8d8b06160cf46d54d97869e0cf429c834f2a5e06a49168d9706aa36ae0ae8d449b2f52449168ceb06aa3b24215833d1b2e057469f4d97896212d4259845319d232642448cee99d70d5419e815d1a950d3e29c834f06aa36ac67584f5008251746cb4db9885651da6cbc4b109660c241f0849f07ca0fdc78b434f99d613d41a7803f1cf1347e0bd873e99d733ac0af82831d2533ae0d486eb0db212d4259853906160d5415e8d7f1b563b3c75f842b1a3e106c7618ec91d72114c72785f10bae33aa68fcecf0dd61b6425884b50a72393c2f885d719e21124669473f807a1cfc0ea4d1d80020c22647c1090bee49446eb43ef909a0f5e9578858869f0d3c1eb83ff08023b521ebc3e9069e0f84a8083ff1d7d0d3e1a783e109aa0f5c28793c107dd0d3e19e83e1096a12cc1a78c8f1df20f62647c15d1a8a0fd418b8d5e8dc31d840ea43ef87de3cec1fa8f1687df101c1f78f2886d71f0c3b3434f87c20d3ca8083fb08023cea1a7c3fb07d23c5a0d4c1a91a3a00cc27b81d5069e323c27b83c30ec21c4c919434f9b8a1b846e482f70352347401985391b2e0d541b58db9083a0d3c68f886c9b8b12d425b8e55261e37c26dcc5391b2e06a41aa836b057a12d425b8db9261e48b41a14db98a721bac36c85f1041638542eb8b589b2f06a40ae8d1c9ad34abc96046e18352347429c86e1191e36ac65fc15d06a91b8625a84b305fe4a8437081a91a3a52a43b288351bae06a468e84b509660bfc95086e129521d9441a85f709ee0daca40434f896a12dc1a7436b8a720d5425884b5096612dc1f094ff1b920dac9878cbf1d660fac24f8ee6997f14e41aa83e129fe37249168cbe86d714e41aa83e129fe37241b58cbf87ce323a1b5c53906aa0f84a7f8dc9061635a425884b306d637f41f5849f1c190dae1f0829d8a1e48320d4c337067a3acc27b829d0352136c29c8d971ad20dac76d8cbf06aa0af46d58ef11b920dbc1f29460997f0cdc65f4d97808213dc29c830b1b8a3c1a667c03d03a90a760d484df096a12dc64784f3199e0a7498783331bfa19bc1fe9508999f12d425985f50bee372495086e0853b323c27981a909ba136c1e18539053a333c18583551ad21a541b58dc91db60bdc3ae857b1b2e38b2667cc8f007a13cc9fd81d4853b208c27983c3246506a60d486e109ee54546e482f72a620f0c29c8dd51c5a0a746b48ec91db615ec667835504fe323c2fa875d1a510a760d486e1053a36e429c815f0615375629c8ccf061635a46e1c043012a49f2667c1a90dc20a746f5484987ea18aa0d4d5311c02018c37581ad03521b9c13088491b720ab40fe924f199e323c0af84f7078614e418583551ad236ac6e486011b2f547c76d82f503a61d7c3ae856f04523bc2667c5390c320a24095830b044a35a2424d531109232fe27b833d1bf63aca424ce0103fe14e41858355197e35a214ed53105391b8625a84b71ba9129ea3981d487871b9c29c86d910921a2c37083c30a32146c2898d97094e370c095815d199e109468e8333053b38040ff80630539370e29c83c305020d52253c5190a362124647866f0dc2130c26584b5096614e417f92a1199e0d54a939509094d333e28c851b1092323c33786e10986132c31588450f060f0c289815d1a3a333c25383331c0239ec6bc810929f5333e33784c309964a9a424c28307851b8628c851b07c21b846479501109237241f284a68dc3146428d853907ce0fe42008dc90dc2333c1aa484987c2146428d85392a0237241f483e306161b84a488d688787146428d85391bea0c2c6b48df91b920f0c1f183e507ce1b842539491191d0f0e28d85191bf2) (q (ReplayFast.packedGroup 6 0x43c4876836f21e957d624a9450aa43095caf24a0180ba54824fbc9f72bea2802501ca0305760ae44fb4a0394420ad45014b7d84ae2df2afec6f71c0957ee37f86fb143d57e644e8255110d57de1298b84abeb09544ef55f3975e094c62655f193ea095453055e98ace57a2af7c23107dd57b61598a6310ce1ea43a7834f141d57a605295e900da483c48682b30b5a0afc225844503762e6c2b095ed2bde2fc46308aaf128a1914abb8c4d18fa31543798495095e30840b49467299d57be0dd825312122a345e19577175e2f6c5dd88671d7e12543d4815d0e9e0612af6c2590df6095c5408b971746166caf5c49526d62e22af4c06d241e029448682b30b5a0afc22584450ac257a450f8a01113a291452681bd0dfe1914abb8a611472219c25787a128ce2832af4c5390df64d14af3c9b70366284c51184950b364dac50353458b5a06f412a89e513ea219c2cd9344abcb2e5c2cd8ba2abc7483c2268c68abc32e6caefd5e313d54b7612a8a1298d34b74aef4b9b9736095c1298c68a5bb4b7412c95e097372e6c12c8bccabbf577c52c55e39432095452655dd97aa094c63b52dd98ea094c5e9520fabba483c63d825317b1483e90792dcabbb577452f55e184ae2e72aefc9ef04aa2872aeed20f144155de37295771ba92f3e2218bceab431134ad055db802a008c05c55d9ab9637fe0078dfeab87296c531848d1381568e37284332ade568aaacc4af2ab156fe3798c78929b253415a892280db020c03655b786da0dec81a55b58a1616aaa04d4090f41565e38182e8a9574f543d04cf78dfe0ba2036c06d0bca33da70ac11d027133de036857d074256fc2e644df89be52aa036c3ad075601b45e544df889a1114678406d874256ec26f95970dda1b7c37586d70dca33dc10581cb25be13b42c3822d016e02d4a19922500d933de1d084df0dda1b7c37586d70dca385419a95c30b9a10e405b80b509ce48925e5cbcb2b6a33dcadb55b5ab6a2f2e2268445179556d6adb84432b69575e12a8bb0abab0dc4850452d8a5a11c2ae9c59b264d574637e86ff18e914b623783cf094901b603681cb0a5a0bec37686eb0dca0e842e6930f0b0e10dc11680f701fa507c9bf55cf8a32385aa4ac0572471304660894948e4700cc39181d09bf337e4a1a558f895a563a9e4c199279156ee26895baab9b007400c800f03da488c03755cb8416084415f95aaab9309545c95433aade50caae3c1b3155956a630595a8ab8b073411655b5979e09546354bcbab6a2f2aae1c6ed0dbe1bac36b8e152b8317342c3822c872f0e5c2968342ab7f1494297820aab7b06e494b55bb89a61732ac6c4950902328226fc4df2b1956ae37686df0dd61b5cad555b98b0a0d9aadbccff18ee09545ea55b599e2095463355b38dda1bacad8c093012206baad7c04d08260c4aad6c48b167156ae96f81fcab5355b4212549785fe525aad3c0210271567e226959eab4b4874a2a55a387924bfaad0c4451795567e2258c5eab3b12046244a1b8936286c9b78a12922f0ae448b559b8572220a719c5650dae1b9471955998dae1b946b343d187a2185aacbc4dd09c61732ac0c4af02e21a8cac05595895e05049fe414d855a0aac0a681f8a9cb539439e5593a9520daca3e5591879210daac7c64328cd563627285ccab170c8c21955898106083aac3c1cb039e0aaaac2c3010685560ea33869d10ae1adaac0c7fd104155fe292856aaafb124cabdd44502d24fcaabcc0330e4652a2abbc3232abd37562e38dd484df0afc0f3826eaaeb0f3430b5573879a11a2ab8c049027109be13782aaaadf0bfc17d8432aadb073c17f861509d955ae36b86e52ad315a4349556784de0ab2ab2c6d70dca18cc160868eaac70cb41a15561839a072c9bc555f879210caaaec4ed07924982aadc00f03f955661a38576aa7710e4a9d8432aaaf2dd42268b7aaaab05c4aa9c7dd1e25554634d816b0d6e4da69b48180aa9f1a74167554d889a2d0aaa5ce19165555262258a168e2b02b475f40b38e2a02caaa3c0210036036aaa2c15105614c0e98184baaa87079c10455418dfa2dda5b2c44316c91e1602b947d0f0a01d2a9fc76f29dd54f60cb846c98230aec15a8c10aa77052c1ee528583ce0afc104429982820a62401c705250a200aa9bc14f03f954d628c949aaa67110c66952d7a5ae1b8aa98c30d2a5b18f42885213a4264054805836f201954a67eb8fcb06ee3d6aa91c8591f9954862918320aa330dbc4325513806652a402b8722a7574eac37154a3a9461b8aa87c151055d37466e8875eaa1300cc01c8f5caa0b00cc0208f7ca93352643b155018ee234a2913d22701d953be29194ee8eff47c4822837123991b863bf86e0a9ff06dc43354fb8ffa1e8a0c4c0392976520c0ea418782d64f749fb4185830a06240c354ed8d3a5102a72c78f05314a5e24693f9252e061aa62c40928bd01a69878069049552c60008306a95733fc67bc44319ed2c3e59882b5161d529e5bb844516c552865ac844916e1525e1e5802aa91f51bc672844919fd523663b844918c5520603681f8a7d701ac9f548298dfe06f4414546f889a112c66f5461a13e37c486154598dae1b94349544f866e10e2a20c64502824bba030c06300c20ac29fdc2830d154fb698881faa4571c943bb47c386de216a0f1d22b03c51dbe3b787c32501) (ReplayFast.packedGroup 6 0x408e28d949a9c0b21049a94c53857e561c0a8950f2ace544260fc3fd1dd1305617d82f90685303e10d80b504592f9e093842482e311f40b84bbd8d3a05a45ce4bb98d3605ac2408456973b4da435c4a9d856a2a725c9c1e7057e020c1034b8f848e081a5c1d3ff09412df615a8c0e955b0ad45f3452d82e614b251dc2b51829282eadd960493ff0f342524911abda28c2486c489097522862c2839306c521c6abb82592bfd20be9cb879d102a4fe22dfc1c30b7d1c5681191b710e20dfc1bd91ba82e31be40b8935b28a916fe056848b26850606056943c80db06041d4806c8a4b01740f2406d80da20bc45081810b7e533c292959d0b5a1b940dd890d183e2ab462982d902d21a742579441177a0afc9ea87470e2a5144625490d8376533c16b82bb04a62a2c5c78bb902d21a7425788670f521e840ca814117060afc9ea48a198f2094c5eb406d8a4a06042df806d0b5a1b944178a1d13de29744de8a0b146e06f415d89ff02d21a7425780c910ce0afca55482f889a149231ece3f045914960c085cf00da2e74292928b2bd24fe431e8253122220bc5c9463d929620bc611452580da2e740df81810b7e16b451088a113e6298cae18a3b0e0a0324507869d0892291ca4385671c0a4c9c18a85912a62568a0c0d2dd16fa01b49078525057e0604abb863d2c022434610528789264d5a486c06d241e06ec3798b9f2bb21e743a7890d092a3132486c16928a2313231ec2bf0376243437282bb04a62a345c8844b1786219c3d08797288a18f4130812b27f9060615f81bb00da483c2d682590df6095caff960117125484943849302620602a90c06d241e1bec0dd82bf04b2095c5c485ad2a4256940c0c1692af60604130874724d6563caf05521971201b44868525025618f43ce95a50e9e05a4a9053fda4d60ab4af0813b095a4ff2ad2c495172d5486a288b96a5bb01b45be95f100da4cc490795fb057e4b7450f89bf13e2283415d88672816576296ec06d057e4cc490795fb2a42572cad282bb13c657643cb88572bbe51542cd92dcab9730ec4db55a580da0afca909331241e57ec0b495cb13c65694aec879d0e9e577c0c055d982d21a7416c85ad0dca51149cb8261046649ac15695e1027612b432192eeab4b01b4292920f057e572cafd93312a4224340958131142e18f43cb88572b4a08b42c895df28a95696036920f2bf6084cad2463d8dca0afcac39445272e098410982ab051208b40f7863d0c6a15f427655cbaa424cc443387a10f2e5114130926b088a5782a90d215140d36a62cd945496fb36a4036920f13ee2df4abb95212c0230845cf81692b961d1cafa8c4caa43094c54695e7015a2eba5bec1bb04b21bec12b96012bfe2df4a9055cb8f161e5ca168231272d36a60369331241e57ec4fb82b90a4a57c4ae58c692c0e08b410995a5143e26fc6d48a0cab4b4b742cd95d9136e281caef95a5272d576612a8867242a50244d955cb889a483aadfc19909812df60568b9693ef2df44fb49ffab3a287451b8a5d13fe282c0de84af2b671914a3387a119ed567637f95bea99f030c0608bb8977b2fbc1298b82973b577452d4a15808602e238acc4b092a31e2292c06d2bb228542df8bbd0a4a029437296090e2a0accb0182bb0752314c6258c79155a307c0dd84af018612540b4869d27aa533a38acdff2b96010c05c80710b7e06ec1d487148eaf56746284715814a0724ad9813b0e2a314c5ce8aad183e12bc06182dd02d21d5c39b80ec8e2b094c5458bd7175a1c545dc5609942a57645de83a92bb9577e5098495136d5766aec83a9142957665de806d143a296c52e81bd057633dc3d4874f137a02945168a0b092a0d3a96ed2dd13c95526943954918c14cc60de81b3136d2856036920f0a4a4cc450a5577abfe094c5ed554984a62f0a998c1bb014a37fcae580712bce57fcb0086f32a4230846268b9f02d212540609330a68b12545164a55ac12285a50ac06d0a4a2ef49078c69142a0844b0184452bbe286e19b8e18942b57c448695fb014a0acc15f89f705b6191422584452bbe5764aa495db04560a0414195312aee577c2d686e5066e0cf4a0b842708e6285451c8a2f141a560452a4a1588e64d144db8a1b14294d160de934504aa48542eb936b13655526aa49609948a09544f45607ac0a0e74add56058afa16aa5dec44d177957c6af88a22ac07084410480632b5557de42386b296fb2df412c95f6abdb313c1298bb0a5172ac41298a8e977b4a2c036920f2bd21bdc2df8bbd037e12e429280a51bfe4fc4ae58071244f489c25d55e997ba094c63f528b80da483c2de84b90a4a1bb437586e511462284af482110412010c03181fd1bf2024c04881c9035e054494555e9944202944e081bf0972570caf6532da65a03b261dc25513652e6e1918e1896fb2df45f84525abd214e4052806d0dca159c9078525187606ecaf395ff0de65804a908b9f18423134060869d02d212540c187470f2e4f54a2284ad04c249ac5cd5601955e57ae12b8a80aa43095ca9095eb172d579e0dd825904a60aec5ed8a8d175e2e4424a834f277e33da61dd20f014a57ec61d95e7143d30ee90782bb037a57ecaf884450896577c9a28a4524c24f344df8a2f0766295424a8c3b02d6115ca7d8cf68a4b01b4af485251bfe07f41a08206abff31f412b8ba2a1eb))))) (q (q (q (ReplayFast.packedGroup 6 0x3c5c043801906fa4ab417b8e851d863b9c3e2833b1aa65b36215947c9d0b0034b6681131bb609fc74244a78a02129cac756cd8216042474295151e2d5b2e2868d06ad93012c05c56c781125b0ab62c17302515b0eb6184c50986078e0f18216ad8707546e8875f09925b063b88216a84313dca104dd19ba20752b5fc653086518c631b863109d95af617085c90ddd5aee13e926aad5305d4b54567d808659f2b5cc15d1aad5ade352968d08dd4f769ee86b6ad6b02b4a6e56b39e420fcc76652c58ca64b12606cc0d18e94f6624993d9250d5ac6283863ead1b0bf4285968cad5f181c3048605034e10dab56c4011bbd5aae0268312ad5305cc01556a787fa0fe41f38ec108b63af21b0c3c72a1e505c21a86dd0cb6067c91284ed06c211c29c8d39105d15a969df82e8ad470ff476356a1834211c2352c6a50d4e13b2aebd5d7195d5a0627f9680ad3f027c1b455a78022569ab4ec59b1d995a6e293865709d95a663118cc6ad2f012c04b80b88c57132c3154003895e12ac001569587f23b02b49cdf31a6d59e60cf843686a737ccb3c8352ad2315fc2c08468acf759ecb3f568f8802345ab46c58109d95a2e01d96750f8e0c1ab44c4af0956023c2bd8358ad0f12bc25584ad095233a41918cc0ac9b39d413b8e90900f59dc4038496a9cf1c1cb264353895a12a4a7340038f7e1c443e587af06a6000c1835675895e12acb3a56858f260a6a974c40f25d15a0e2078d46892f12ac2548496ad030fc4b40532ba6560c22b40c309265659fe25584ad0bea0ef2b3ec0970055125e3588496acf71f943f856798fea1f02b3bc4af095615bc1a84df3895e12b46f9567581160d4ab39c03f07e60c149959671895612b408583be900f1eec403566f80ae0c6a046c771011a08640b6870eacdb1804134566b8cf21522b34c02f00e9599e01980b924ff037493f4ef9891a3be2401c1c510055396083810502125392b32c2df0caa1bba9c0c5a72701508e0509422a42348440fe56638cb610e2b30c2ff07964c329edc169272e4f6ca2854758a0251d29f9c16927e64e5ab2fd0bd21420db4858565d81aa07eab2cd2572cb20d9a306c6110c1a1bba21dc6570dde184421d565ba9c6495cb2cc0d1249d096e78387630f02096a370c6e104b5595e126924f00ce595629581faa43b1bcc34e9397243a1ada303c6070c0a1bba99ac0c92669594e328864f09d959462b482c50421593e2d985dea88f0704a23532f8382030c38185b3265d5936329868aac97158ca7940b181621ca46da5447a88e03cab24c25926d1591e1ae839aac8b194c21c4afdac822bf44ec8253166155268a683f7225d2956aa48a54ac8716cc1735641ac82096412a89c4ac832bc412b89caac7f1c24260563da8b600ac986806304a158ee59989db04b22ddab1cc1c12bf558de0e082eaa92712bc16e85b92926090ab1ad44701e109c627484eb04e200aa9a7c1c101da4d3c174560dac1a44a48a6840920dd58ce2c48362ac633e441b98f8cac5f1b7c36985f0a6e31b4c36e868a862f0c5c6a942e78e064dc4173562d8a0a136c2bf92a90ad558ae02a8e0f9c1e074296bc0570bae13c496b5629ac521c0c12c89dd28aa2722b14cb35162a1bd4a2a472d8e0206e43965627831e0e32b12ca6514f209545355623821604248ae56218a1a16aaae5c2472b95587e38086f718f95746204933aab3b44ac7ff83712279356e0188d5a8f9b13d43e6413f84ae04fa37ec6fd2b394cc60dd9330ab23195cac855678df65742aafc6592acd09be32c826e85330ae414c550f8cae557a9c2c5b92709485e01a9216a903197ca8752938a6a520277bc585252530560a58ef68aef12bc2bb47ed82161fb211fc2dd047d04f60a0813c872f30541cb561d84aa2bcab0dd11f22260df47f95613ac2632ba9c5d11f22263fcc764938b263d58669d48e02ac2f4484889961587fa4ceab09c44d19515846339867922a1569621883dea61756941fe83ff20e947165b9844516c142e68e2930b07fe0f9485c5533aa66337a885d149229a442c647906eab97018cae5560f833e11b2233c09f08ce05dab06d60d20ea100c833560d880e1014897560b819e0402297c52f03ed58262218c46aa671124a9952f38af64bcc42c535ba6b631da99fc701267e177aabbd577165d2d962268b64a67b4cf49b4560788862d8ab01c137009d580621f8b60a1e315bc2b890f0abff2c9415a8b06abf74d4c99ec84126793b8e0478ee2a3ef0fa41fd91f6a16b10041fc83e7216957d657b8b2904aa2d62915d22b00e957b62218b3aabd32d0c15d8b24abcf421c84a83f121191dd641a8774abbf14048a955dd89ee480aaecc4f709fa140c8e655cb8a5e07e2ae3c5010a0644baae1d5c308120fcc8cf55c3a3260fd48c555bb8bee18b2ad2d12f0802419aad1c049081e3852acfc15d20dd563e2fa862caa4309d4a90557796e2095457d552185620b1aa88c4fd247147ee8fd91d107ce470a8fdc3e507fa47eaa67d48303a152ae01e8f68a6ab13f40ea4b7d837a2df2914c70324524d52a46c16929b92a7615d8a9ca7fb567ca464b7d837e571a4a6c2bb16f9245e48b894ca6d31c0c176535b888a319a9abc3712687140ca6149178576245a5f2c16b02d22f9299ec7030bbd4b7699e85dc981b0ad4606528b8072526a8dbc74f02f9) (ReplayFast.packedGroup 6 0x439c1178e7a9d8b162423083688aaf155cb294db3a8464cdc1b2439581360e541b24db1885645626d3c4612c65351e1f391648a7f07ec9228067249d04567ce853f06ee0cec19e811520fa45cc7cf922d22ea05163379420822b0cf419d8f9d0a7e351c8418f65022a369c83f41159f3a015c017853f06fe42046db8db305e60ecc22d942320aa02242b89513297252b438780e501be0234a3e8145022a1d526a3c33d06763e7418a837706fe48b40268d4722fe3e8c8be84f90c4a45dc209811d062613547624d47a45a0cec7ce9323083213bc26984d51a8e3e848bc95b3230600e402b842b07ce17d46d887110fca0c6c1de838908a20d8a7d0c33d1f3a3e843128fa91b4f52b4b66462588561464179866f07ce17d4a6f8009063e1f0438887bd106a208c2678da70c493e867d094210cde45ea7cec53f06ee0dfc8b684f1067a0cbc7ce907b22d6459c991922d083213548b8866f29521d943b088350e2615242cd923707ce351c8b4516d86760cbc8b6453f8a7e0cf4197815d1f3944262fa94748a7f14fc1f080372986102cac995e72c3a0cf48848fa0ac3b042ca6fc5f50a3213e4215866f07821f9c3f28713108a537aaf3c15d067656ce19e8fa4a2f30cec8bc55938a7e530c20b815d29b70cf47d454c386fe0574a61510987724422a61c33d1f453b1696c84292986537476254c3ab26459a762d59322d51656a5693a28a7f05741bb837f29860cf47d18f9f06760cbc7d28f9d0a32536c287818b0022004ca8f8fa1021610ac29f85f309c60f041b387e707121ef418c453f8c7e198c98f87610e261d9c3fb875f0fca1c4428c82f309fa0ddc7cf837f1f4614fc2ca85d50eba17cca6e8fa1021610ac2fe92af06320efc22781b302f23b12a6dc4fd1f524c7c33787650ec220d438994db0c5d530e19e8fa31f3e530c0c5801307d23e84a8fc60929bb116c1ee54c388023ea2a44c1e704a134d60a08d350531520e15a82552679061e2408186a78706e423c92b52786115a9d9c9dd04b22cd29bdc2311cf54b7628285eb0b554b5e1188cd8a4ff116c76a52638832569a923c4b52765490e2b39316a07f183c1394f418dea522279dc4d50b553cd612c95fa8c931e5c246869d02d24e5ca339455251a498c324864b25d53c5e2138e21084905ce0b983cf08d5062e20b80f58a1e0c4a077c0ef031603d2780c2db02821d4a773c3fb07f241d2768c6f902d61204a6e4ecb81865192762c475068e12ec9e184589d871bd46d44eb5a5ba4c82757d43f05353a3e32a86929d17570caf34e85927224d40154e81822659b2739c4f703a5157e2a9855f09d9392e592961d168138e626c95c49c4b140c27b918e9c1b0f941fe903e9bb700e40ea9483015d36fe28284e50b55363e6bd844b087e327a6bdcc8d088a3252272c4db09a615aa26cc4e709b216aa26bc4e509ae16aa697d261243d346e70c929329013456170870b0b821bba687c5650e0e0b0c3494d098caa0ab257ac26d05511dce97f85f080b72bd40ef828100b63b2c27e877315ea077c6aa8e731c4a15c47258d8f02b63a3c14681d30ebe0a1c3b887831da2085c005924695eb1dcc02d8d0c8ee7392c1128d7b0ee6039c6978af505c238fc75a805b1d960ddc2b7815b263e2bb43af85d70ed63b14a778e0c95eb0b8471f8eb500b63b2c1128d7b06ee15bc725877304ae2bb627e8d15263d1dce1128d7b05c238fc75a805b1d96150698f803926f61d9a16ac2070682082202dce4b02b6089c7128d8f00b634bc02a822b1af6343cb63405b9c96016c1138d8f1c4a08ac6bd8ddb00723ad442c80e98ee21d7c0e8405b82b6076c762805b041208ac6bd8d1b1c96089c6c78e251e0e0a0c3af87651da21dc441a8217099a0a044a88dbe80b7016c1158d7a80b7392c0ad8ec5044e363c712805b1d6a21643b98771245e1d7c921881680b7346c725815b1d8a146c68482d505be0b841a28e811c4a363c5778aed15e20ed401c88172d8e1d7c3b3876100ba016c02c87710e5e1c4c75782170aea03a406e80af072206dc0b4857715e903a657889c52c8203a42a08b01056e1bfcad94ddb9d0200e468d815b1c96376c02e8e0d86723aba6edce2502b65b0c6c7c15b046238922d1c5710b45352e55b8c97091a32421dcc0e725ad06266ed8d531b1e062476184b1096e0cf41d88d4b01ba0ee4abc4ddb831238e26c7cd8f09fa13dc79a85eb1aa5363e2e781891d86363c19d8d529b1f062476183c30a86208c41687110ed20754a548001007a352c6ed83332a4e3b9c78b842b063d06260c485031c1a363ca6184b3096e4a7478085eb06de3cd26c7ce0d0b9e363c6a585031aa60f0c732d4b3295138366c78d4b0772140c02084b1096e49fc1d84d8f8a0601040c483411aa60f0c0ea87610e26150c2e7886f896212dc07d83b0831306246a5886f067a3b0a437cd8f0072140c0ea87670f6e38347a0886f1e0138361f083fd1d163cea437c86f29f23cd20c4c1891e7614046c783b9007207543b3872500ea039c73241899b1e39940738e0d1dce544c6a981891e024d5c71cc33b1d8506261dc84b3096e547c7428e39031213f4a7b8f349c1b0ee401c84b5096e4c3c70696cf1e02547c71c82312d8d5b3e19793571d850ee625a84b700aa015c1dc4e85807212cc25b94f906c654941b28f3509b6)) (q (ReplayFast.packedGroup 6 0x4e8212dc25b0dee254a12dc88904b611cc0e18475097620443a4892908e64e844594475911224e405688b284b724e4b358025002e02e4b20893d0b9e08bc17c82fd0e2a17ac9d4861f127e11d41a3903304b647b230fd3e7125222cc0d0933912a6084c417452182d21a7416c86f50b66030c257849327424dac9ee87470b321e5c3ed881b0c3e4e5c9b08dc50a424bcab35c889037624e44a489530dea166c49c888911661254056936b125159062e582fb05fa03641cd56338ca655bab11c2fb05fa16b42d9839b12dd23f617d82fd0182030c47e561d889a110cb0e898b0ca62602b0ec4432ade2602926c0d9249923f64b7924d11f957ce26884dd0a961dcaa73c56329cd579e2cd933eab67124c55e55a5a72e502ca7f546fa8de2d02ac9c9d72af709645974b8397061292aaec50b2801553631c8690aa8b18341ee547fa8fe2732a8fcafb04a62cba79ecf3d06fa364aa78d37d094153ae1be83711e11537e24681b9264d53463848692a99300e4020901aa987117435448d391c6234c12a88d6a97313442d554858afa15fc377547f964a094c579546f964a09644e6541d888a274aa00d2cd09da160c9275373888e4dca9e1c57d0b064d329bdcb7308962d5a9b9c44d16b54ae62268ab0a49718e42885237848e08b28bed3e32b7245f2917d47f1e0d48ae4df825315194716af08445241d45f692b824c99a711146694cf1889233c28bcc3ff267545de30483dca2e7483c2258a54a2db4f8c92b516b84b22ca28b4ca77089a29ea5b2cb652389459eaa68b3ea2bf462c1f39192a2b3428c1fc909ca1cf0ffc1fe90c4a1a757cc51750838606146ca78507b8a62194c1964fa1846215c49208007042d3e7e84f8401239d3e6e22d84a09ecb19bc8704f1d894a128473bc45b084939c6a0e84a49b2f14b425040e589c6039269ac6351e2d343617d83292ab92936136926a87ab0bec194814b086e0f542764833889a275a413c44d167d1fb62e0806c8ef34dcc2a1475987d21fb2398c7090e5f194c34945db819e09422e8c16b2785118e0dc847909750ede3fd818f08ad0bde35992b90bb508ee32f9544822b1744a4240e5843a49ca04fca4d106604541be9107013e4c7c3b3872f0e4a1d7c3b884fd022a0df40728f9b005e0ddc8ad837f01ce01d4696816302ba0584003805721a6455405791590402499c8b090e70bae15c4a42957b0b39044627885d72cd503961be8115066e0d048ac91610a320394087ca4d1059039627885430bae441a04fc37d022a0ddc8ad846322c203947cd833722b2146404f915d0856043c17b823b063e0c64004838906c6114408887ef077e0f841f495a720f10bde08a837d01ca3e6c19b915908c6458428c809f22ba10ac1bb915b021e0d9c1c4831904771f14088c769022a0df42318f0722c1043e08a837d01ca3e6c231916106ee456c26d858d21ce043c8699365045e39ec3b88f1c821f0df408a8463021e458204fc37d022a118c8b080e51f360cdc8ac851905e6209c738805b1cee0dfc8af837722b6116ca11839521ce507c044905522ca19bc0888167033e027c6cb836509c60e2497483dd07be41e41f084291c3200dc18c92210f8a1f0486987790e621fd483d805d1cf6113c006823b025a50040574111822a0df41bb915b06fe457c73b805b104e116c0728f9b00be04441b4836300220e84042411186fa045402d882701ca3e6c73b837722b60dfc8af845b072a507c19b846322c2136c27183df1c324b84869810fa0f6441a072c463104e0df408a805b1cee0dfc8af837722b601c4072915d08b60e54a0f834307220d941b1809f09c656940d740e586fa045423191611f4204541be8d0d22ca0bdc1d9802f08c645847388e7506fe457c1bb915b24ce0e448738d2f011215c48698055022252e43b8808d0e1e39ecb11810f076e08f411d907908362d1cabc80e50aed044602a851b0ae2022417b802f09e239fc97584cf0eb21c84411823b245e1c6c03a85451d7604440728d349a1b0bdc1d9837d022a118c8b084f106ee456c2fa8d0d22b2499c1c890e70cde34bc869851b1cfe492a697cd2f261d34361be811508c63e7c8b04a51a9d651f2231c11506fa0d047cd833522b20ddc8ad837f22be118c2c680a11c42457492b838900ae10ac18d87c5149b1da498f4463822a0df48739107022a0df419a915906823e6c02b802f01ce01d408a837d06823e6c19a915900ae2934869852b01120bcc017882700b639dc1bf915f06ee456c39087710e1e3d9473d8103045e07e40358067035e118c0bb4a4d81ce00bc915937a904f0df408a837722b60dfc8af9107104e0d047cd80e7149a16446864a4d866a45640cc858d0142495c710839f0742457421a842b149a166c5284827822a0df41bb915b0b2202944139081873e20ae92b822c904f04541be910722c2175c278837f22be12fc0d8837722b6420419b92671f36439c07388270a9219bca3791650836057483c48278ae2022401788231056209c3b8872f10625214057859d02ba55ea840d16122b21b8c41687691e0d41ee08a837d0bae13c41bf915f06ee456c28d854310461dc4388937b21ce0284933915925020c74215838929a2457282ac40d2a3d3e868ac8f9f8772441a7cec3691b6653221dcc02f07713d961bb837d022a456c00c80a103f2) (q (ReplayFast.packedGroup 6 0x9612d82fd003e009422180c6804b003401282f9002e0bec2b1927d0685127e427943088ab444c88b836f223d0bf60068025002e02e41d5956f0dba0bf417f82fb086a067c23884a0885b4d0c889401f874e265c460801f037a003405282f905fe096c4c880c50c761094095929684b700340128017075602e200fc9950896260400f8996827f457c1fe83e5233d031625c892311bd007e4608dc91329003600680c51246096c00680c5003e031e22289a4803f0be4216800d027e031c17d84d70ac60d0c34883ad058a007a216c25b001a0314222863b13490bbe37c944684b7110c00641878e0609542f0413f818a258400640c785f20bec17f80c7027e061c1bb825b2039031e17d82ff018e26141b8903d085640b2062c0c50019096e2159018830f0be417d82fd05fe247209fc37d06de04fa063c2f905f60bfc8e1842b236103161d4847307560e740a180c50936135c063896d1172259444681b312ba255437a869b02d624f4061842d05ae0b7447c40c7818e22f44bc82ef12fd031e0638897113e229c1a3859b1309031e0638347130a04fc05688cb0b36234209fc2fb05fa0bfc813842b2061031e461899f027e266a062c143087e12b42398959131a224c4b781b5018624b416c816926da11d2006c187001a22e417d956f05fa0bfc21a819f0dba11c4250888303660becab786e505fa0bfc21a81a50736067c36e847105b658cc4b4895d12aa25b4255816b0de61a6c1d483ab12ca223449e80c32881003617d81872ade0bf417f8435033e1b7423884a1018a061c006956f05f60bfc21a86e505fa06941cd819f0dba11c444182db0c820eac46188bd1196234443c84ab068e1bd42d9869b0186207c3f09360801b061c27480c5018e55bc17d82ff086a067c17e86dd08e204ec44196331ac211cc22a800d133e266c1d58897027f04fc9c6825b1205115617d956f0dca0bf417f8435034a0e6c4bc897f07560bbe448813f271a096c47d400d83660b6c1d5800c818f0bec17f8435033e0bf4ab786dd08e20f8425140c587520312006c2f905fa0d1ca64816b09560bbc0068801100a1f7c3d58753275e030c43f88a32b3623aa062c4e9030e225417d956f0dca0bf417f8435034a0e6c0cf86dd08e2220c16d813b2c6611cc17782f9093e0f840d980c5134a26744bd83472992003440087fb0fbe203c9d784bb12261c1412d40c582760be417e844d133225d41a394c902d612ac0d982db05de00343ff8801100a1e3c3ef8753285a4ebc06181db120e496444d400d82d6215422a86c7022651dc2bb87ef018a031c00648958752225422688c6912b58cc46641879182061c4c883a913260eac44a895b12020e744b84901920206d405689249203096412b8900924b16cc0618f41132d061e0c388df889226020c3c8df132a24944cb86f308e60be417e82ff093623044ad898f0d3605ac7038895036a02b40c393dd0b22186433984250502484a703c95b132e0ea44c9936f074a25c246fc2f905fe18ec21282810d2215a446f4dc9836e1bfc239844d05762644a7f849b0f521e8c4ad898f0e9e1e7c423816b03064b0c1bb93f692c3110c4b04d478886231a5ced2d51019261617d82fd05fe26124c6c43f117d26168f4842b23ad249622689909203096c4804923887e2486b0e8984923b46d421591aa9233381cb1b47fd815a3722216c4ab032a1d5440f87fd085923ae67b825a915b0d1c961488385f60bfcb198d611246113448e83a90756248444188ad123224949c6813f04b623aa4c5c0c30aed245e34d86f90d6d0866045857b043113a617c82fd20fe13a413d891722ea40249ab9164922f13a46a3898b0502245c095898d11822e7413d82f905fe4cec802915d007244225cec1b308e60be417e844d1322126c4ad898f132e05ac34d86f3173a55442c886732425245e2748d47050209ec99d963305f60bfc6b082f9122e45524c5c27b131536c632a944a93174cec4c5498d8052005c09c498b85f20bec17f8db122b913a683f8d4725ee13a414482b3117e263449683a7036e219ca05944489d34bdc6a384e900520bec17f917b131611144c08d6104e545eeb0e898504ea13a4014944b0caa09ca83fcd47050e0a0c13e82f9267641e40af91549a8f0bfc6a383e507fe45ec143827d20fd45ee6a383fd07ca0be417f90b904f645ea6a3c2f905fe50ec85c827b05f20bfc6a3915ca8770be417f828704fa41e41f4915ca74b195415543c5895a12ac1e2532d830a06d49964d0f8072022c9d2495389fa15bca1d81d4929300e4b6349438caa343a3e1c4fb0f8523e612d88f8927b16d42d988f92c82255249cd275061124a627d859f24da216a479c6dd0da61a3a459c4a50e2914962918524874f254c1d388b2885b10b422b488983864cfa1d3d66d111223ccb6183a7129123ce4a181b90dee24e424a825b11e624f425d880f10221f6c3a48847275e24a49d0837728a92226b36894303721bdc49c8495111212ec408874908ea24a2b61c93904b623cc09f83a1111159b649c966d07522522b36c25b11e604fc1d5888884b7096c45989532cda2524494869d1272166ca6f83ab128559b61d6825a8e6f1cdc40984baacd70a840fd52f3814a4e8249fc2f905fe18ec20f47dd8d3a537a30fd3610fba215212dc25b12860ea4b354475815a) (ReplayFast.packedGroup 6 0x542908e85038a077412b80c10b6a58e41479464838b247c0e28295125e22bc49381dd04a64d24245892a852b22140e2c91f038a0a5443b8899110e4d2424688a4852b20340e181dd0182071414a934b10e61ea439c80f300e223644544295852a22c2439c1dd0e0a23e4928480d923e269c48f88e7038a25cc462894102d207742dc84af10e6203437c87a110fa519a0e2c91f03ba071412988b1128207740e28253052b21d49ce894e838b247c0ee888f113212bc064887b114a221c43b81690372077416e81cf03964fe40e2880f11020afc14a871e901b07744a086f92c6e1ea439c880d0396246c03888e10ace0afc1064933891a4d244a2491f8752239e4bb88bb135a2324499869d02d2251444e88c9036a07742dc84af05ba073c0e586f910e61ea43d08ea9103604ec320887d0562247a46cc4e703964b7410548a983ba030447388a911ae4ee405688d8935f554c45649ab99a233cc66a49a98aba154427649a5815a4a3a4d1c0d7005520160b59329133e20140af9300933f05ac99494fb29fd26760e192fc9337140478f947303a526663528176932f1b9436b868c932b126c260819927fd264e24495e68edf1dbc29245498a56072c283868324ba181c2c584ec8a8f15242618546801b0034a004991801a55724c7c00d2be5263600693e88aaf00342ab40e5801a03922afc00d0abd18c6006863093130034b5b4985801a59f2352c00d0d490d86006836093070034b4d4773801a1dca4c0c00d2d5125fe006963c92fb0034b29497b801a4e1a4bcc00d270125d60068c5292e30034ae6496f801a37e24b6c00d1ba925a60068dfa92cb00349534961801a51224aec00d2541256e006943492b300349664955801a4dfa49fc00d25fd24f600692729277003491146b3801a489203ec00d00f900ae006802a89db0034276425b88fa16cc2cd86f50d36096c43086b29263184422e83de925b00f4492c5f728e9248e2dc8df49243073c0e582c127490c1601d8304923b158c32994f291db135447649178df258da456c47d1159245637c9454830f16d40c34913808649f2487c3712d15242625a96ae920f096499749058b825222139c12304e5240e2588d149203052457a48ff8e0a587a47ec00d045e077498648f585b65102477c1b9260523b626e95a891d306cc94348df89123802468c40123ed20a615a882880d34cdc03448bb83ba22ec1298257128922eeafc81dc9157458c04f900490fb1e8494c87a905ba03040e0886b052e0652439c6f92c6e3b8443b4777806658aa3a8c56704151c6e1b98fc085a3070ca0284ba85970ea4250429582760aa2147c0a50e35071634e81c505b612a40b493f9091a203c40187970e3e0a3c168429385960a4c14a92ee8c3f030ca2345218a4222ec46788b10b3600960e080248a4302b40da85210b66030c7658f41129d14864be938d12750ebe0da852083bb07741a7d5610396073494f95db1c71098e1a3861e83bb23d40ee877704c60ebc4824263922a098c45588ef11da1a7443980a5069e1d444684873915657142c894de8eef098c47788ab036e21f4aed80ad122a1be4476936b0e371644ae242639156125448a41dd922a22ac48088fd121223b448381cf03960774474823b058223fc222890e83bb23bc0db88670f421e5c9cb94450d3a05a43d188470f521d3c3d2878f0e0621cc13182650282240c09788df03061ae494680891cf64bac3bb864b0e36077414d490391de06dc43387a90e9e240a483c8ef036e219c3d4874f039e0a24095890391be4c1a480c8ef039e072c15982bb056a240448748fd91fa22aa480d3a511d123f647781b71212245430c870311da05a434e88df27ba029471c48fb8902245a47cc0a52b8923ae245934891c70a64a1f944491bf125447a48d18372123440c93988d7b1af41f283e9210d1af684683ff23151aee35e86bf0d7523362e595b89197276c4e9844113ad231e295820325c1230e04b9376918317942f68606917f3b9c83748bd91b2238c2cd88e69173194429b48a7836e06d444348a38372122c0569226913f1294235489b9ff244941be913e912f2d648b589d0912b1c0ca8348938a0a16aa448c569058a020c108488d8e0e4c5a441c7071acd21fe38385650d19213e2da884e90f314e467548558e1255a2427c1db04851ffe32a82ae8fdf015c39144e9a432404226bd1c720420dd48dc43e3a09240e48de837720490bf616c86fb05f90e9e15d82ff837a592217ec5b32b010bee3f685f085f3084c130954e84b71f843cf83472c4e4d72063c1db2669007e15d94fe802f57dc408400d85f20bfc0068017018e007cb0e40c78892005e00682ff05f2005c17d8435033255bc36a84c12c662694225801f124100a6905909d07d246fa012c5b31e69005e00682f905fe005c00fc41f050e108200bc01f004a2304006802905f2005c17f8981027204c4905909d018b0f8c84d4025801a009449f89230e120eac1d4839d074e13040de82d7032e066c9f3843f028622fc4c48983112625bcb1188fd12b205acaac4025818e0e9c22289af119a0ea41d589ab11464e344b4401f88860034062844d127e2652006c00d05fa110c00f400d84b600944d184d7001a166c4d4400d84b60bf400f800d1a8e06cc0528473126226a437a936a89af096c17e8961003d)))) (q (q (ReplayFast.packedGroup 6 0x26406d4b87856a2e1a629c6db0dda17c25e4c2b917e92d56299966a95f3076c0ad860f054a22742764af59bde0d0a576c1db02b606bc49d888495b3006c4bf4acfa66e0ec24d6c153035d269e28c896e93430e6c1d8499f8082140c9d5499399f61b8a4bbc1ff26c925be27a932492d70afc6f7494f90ca265a4a2c5650e0e4b244a1878503f92506a7986910a1625f2499c11b005524be08f8152925713f428090c4924f1acc21a491f8fea113a48dc56f15d906b631881ac91f3094c57c48e78d4a11ba46cc6a50ad5233e179805d1a1d23262828d06918b0ad415d8bfe91831c1c2b2931691770d6c35396a1073522c60358067035d22be27f931891530b1434848a7857e25ba1b2c36706ca1624236454989fa074a018c0310a91229601888c0913b00c4a42489980625512447c031207d222e01896bc887700c421d4887806256c2306c0310c19181e0188606910b00c49084881806258b2437c0312cc9183e018860e8fa700c4a0f405f8062017a124c03104911e1601892de8e4f00c4919472180624aa2377c03124b91bae01892528dcf00c437741af806206ba36cc1690d3a4f7234ac1b72d4a4c1a2b5c0310c1a4ec2294c4e716ae110c5aa44e7889258020d6c97d0d1d05e6a0c81ac820f041c0bc8132896f19cc96744b58cde13cc2158625193d12ce93c926e8963148c3ae44a78ec21c4c371447789aa15aa0c4c033293500c6018951d031111661be934288a70f9499d43c38066129a1aac52906590d362158349293a51da1a5c47714e90d262159280862f00e4a3a430b8a0256ea15ec03d293507162218449191900c601884b1096606b46568ca109022af20d6c1a9158611dc55d41a988f212346534031861600c40d683411a7e06a40ae8dce83530c2c0d681a90062220478684e7038a1a542718892838b06b41858031066a3b6c77d842b08b206b418584b100620cd476d8efb085612d42598ce908fa33d20d6c03106820db401884e7096212dc0d48d3307620cd406e87ef1d6506a619d80318616139c25884b7110a0dd41b687d3006234641d8886f01ba34cc6a98e4f045206a471440318fa60c2c442837509ce00c46a984b1096e0ec4197833d01ba34e46c28e55045206a471640318fa60c2c44283750dd606b425a84b300620cf46898d27038a0c5ca9781db1a8a0944229842b04522f241188d20838b0bd46a983c30db21b9c25984b71abe1a2c279866f038a3514a93951506aa34ac2fb8dd7108a1d741a4834d1985071625a84b30f0900c63e9830b110a0dd46a984e7038a0c5c15e952f0062015c17a84b1096e0ec406e80750e421c443b593a324820d2c3878d73021608a472f82311c6907163e98d5309ce12c425b815d06aa071427b83b101ba1c9a3c2c45319d91c9e02b803300ea1e14393842b105a3bcc79447d3861622141b6837309ce1f4c767886f065e356477888871e46549c65f430b896612dca7c830b06c5221627384b1096e22144408eb91e1a0dec6c483b110de037469f8e5b111608a4718488b8352354a442cd5309ce12c425b83b1065e0cf476d8d3f0ee70374a8944e7910a1dcc25b84b309ce0d8c2e7888f1d720cf469f8d530786222a447c8851aa613d41e185cf008252d2442c773096e12cc2738363067622042f58f0c835300cc40b95130ebe22140d447738ee60db41b986eb0db23b3c19d85f08ee7173c2f58772911713dc73247739aa60f0c27b8e1e89cf136c27184e712f21dca443c4b1096a12cc229842b19de122467448858ed64b5a3b9c6d906161dcc4408f0d06da3b3a440c37906e63ae23b9c4d309ce138c19d87728fa71f4c6ce83751e191f4e1bf83731b110c2e26d84b3096e549494e83650fa60064a8d92ad11020c2c1bf8d851b46362c27c833b0c4a354a185c7d308e6367419d830b0256108a440c7d3083a22046f38f231b3a3bc4215817b15b122061bf8d65067a057468947d38fa63b3c1bf8d7e8fa70de41bd8d9c88b336ac56c438d8ca2193c372897928ad0e0e0b5834707061f4c3ed87fb071a1b1c22c45c78dca1b5c2e385c310fb2194347487b82d612ac061925f115921de14196ba90eb122440148658c7218cc276472b889211345e24719a6f64dcc2248b5a8bc34a4c70c45df82160fcc1e0452189fe100c1bc86b10e3221920e2c413159d007600e88a5003a253c4678521038a26b2290c72b12d5007600e88bb038b0e7c0e242438f4e20ec37a85b51df24fd412185e0803b07141cf839d0bbe007443a8521134121d60ee86f70386122425d881310761ff443a401d804e0074011801512c6257c45a8ef91d0920e637c92508bbf0774445887b113a16d437a859b0bbe20e442388851d86125443b487b911607141d1889909124d24443487592662322439c37f2259203624493488ffb1bd42cd93f48e571c0c0ee80ad24a11ab60e180f08a4307742da89a70b3658e44a044758902267a14bc1b5092a11d214ac48b0ff90a3e1e384348487166412b85b50386264c060870109520b743d487a1102a1ce494c84bb01e603c495d82430d5a00bc044851b103619a439541c583ba0a3c43b81dd038a173c2da8295111e221445286f5117605a40ee80c9095e073c0e588a7110e0bac3d487a11d524a64a33813b0486190414b82b111010a560ee828f838a095c013801d0046) (q (ReplayFast.packedGroup 6 0x4b8e96f87cf1e760a041418f41058e0cdc70c92d69e77138c79d52df80264b8a96bcd8f194b109c212849b07bd11d66598c4f08ea3292651ccb1189a11d46515221a52614d4034513f87c244fa3e7c39f0f9e495c19e83412442359496b92df24260ea419b92eba4be21a296fd221068235941d48d3b866e497c1634c8fa9ea56746478d3a9acb0eb400e8d64a5af1f3c10983a90bd13d0619b8f41058d488611387cea28344bc8a0837120051f3e11692210e0e0eb41a0801d0b4e16a44a082831c01097e42c87cf04bd4b5627b86e0a5a34cec26b5221a4420d041d48337045a17945b283ad003a169c2d490270e3148861d4833728d6018c92f824f034a48845b252a9a22e3fcc1b89112926324c44d5528ba686448c8958ff50a324a2a121c259048500361a7800c93230d3c4c8498d837a4aa2393c6d50e4d18c62de8630820f00dc08345a389fa168a0d4c48b035125d6a2d898c81cb134c072495d892a4f6a32fc65f12e923b627188ec927b0d3c4ae48bb869e24f22e1c5c311754b3622d840b09a60da401084d507b94b0e040807b01060074015478583b61e1248cc1b512310bde37a82f6a55b06cc9ec52a98b6a520a312c4f30c494a9e16d94e48e5b122c39648818afa22024add58712b5489683291132ba24482311cc4f18a2188c6224ad1890a489456852a18916122453e529780224b4272dc3f71cb545661fe90be99ab33548ac4eb9875a007475c4e5b87fa396a8b1d16316514a3e8979107125a419a8b1c9d104a62bda139c273051117a62f48b3e8c17182c8b152878582342293ecc51091a2a8a939c47108de102c252422389b6088a5adcb5b05762ca292fce1916c9497659782bb16e53996732921092f7561c4bd525988e2102c4734befa67646324a6c94d17dd494e1c694f2a32f4894573848f15a1356681c918d234634d61b7919686572d9438c9433086e0caca4b487d9a6a13b2091c123035d17a66ac8b448aaf39ac1be8d6c8a97152c2f485a70aae21f281cc1792071491e383868ca483169c4a052339f560df47db522786ee465a912c491092a338a911c1b724231be49c851f78942103c8f4c6a50c2d475e29386e6a3871acc21b4eb9927e3ae27aec9ad29e2109a56bcad71eae0dbc7ae4ad786fa0dc47e643d5804e0f52242c4b915ae1212498c931084d46fe252845d084935963838d64890b352c2428487158546d6244848b156535966b285f0802f1bdc00b84baa35711ccab98178a33f1954b25517b84c251128b5c0ff01f206ba636cc6d0dcd263e383898ea2c7182409444b386de12ca297c5c10a5d1c9e0e586dd0cba1c9a8afc8b103f1260e36e89829acb16ec2de8d64929f16ec2de894e8f0b056c3c2495385ea254a2f0c5e1047545760cf80a3127540de2449036a27f0f6c85c510f850e077a884c9812d3d426e0649492961b2cbc15a8b0c96172ca415a8b0a9d0b3a14597507f96ce110c5ba50498dd604e24d6c427084a117c250405f80be26b281fd03d14da120c538503d890e56b281ccb6908fe29da58dc69d163540de24a8a76a06310ecb3184ec9d53052c7545027aa1e13b4693c65b1a4d2d265a88445169140765a18445167540667fb837122613fc6a708c949e8338647014f3589a2137431f4f298e0e263ca2685f10d1a16ec432493192621092293c5270cc13c8e2b38210857b146c15e4f138ca6054a786d44d29e5347e0848d1e9df713f4aef4ef1ab3e3e4269dcff1013e443a462c8c51a7534560af81631ec533ce68a8cf29db70cd470c4ecf8cba0ac275cc58f09d93ace72782069d530f2c21a4e8588862caa4ffc9ff09412f56ad08bd49ccb2c7434e8b749cbf1cac5e04e5b99aa42fa72ac72b1782112c5ea4e4f8a56221271ac6070c1a1092718c7092681236646c86e69c5b09d414081288d1f1b9436b868e9c531ba40d384389307163c4c14e07826a00aa3c4c78928ed37ee36e8dfa9c0325f434549458412018c10494f30dd2251260ecc1d27ee38045d14c1d98e6515460e4e019e264fdc62c4dfb8b1e1972328c65103f937e64be88828c6316ec3189598994f00646534de7a62207f26eac60d25b1373e0ed82bf02b622126e4c19d035604026d5c7851109368e10582111b3b0afc57a4d8b81fa03dc0d74d898cba1b9a6c2d39f1a8f0b84126924f00ce351a6bfc06703f52b6600c8ad89ae707146484d67855e09d41584d6590ca4e7a6b0d21f0685357e6cb802a9ab329b44178b16938f0ad44e34d53856a2c4a6a3c78503f535160e482c7053e06ba69fd21f10ee4c3a699c4491a650e0e23f83829a730a041084c79942e0ad44fd4c6798ce31e256cc00f15b131b6923865b09d9319e2218c6c98bf319c62d844318bd34ce21f8a4a9a5751549fb8c1c97932f2463f4d27865214da633c449087e319a690c62307c531de5188a13105227e25f7cbef057231da68cc343073e4c3a68ad03702be3d2a689d015201a0dcc80843d18d4a0f42679d0371ea523164628cf29a1f57548584cfb9fc23f9c1b78fe299e70ae45f44cef98c20ad46034ced99da1014203919299db463420491a499d3100c8474cd587fe10041fd91ca8cbb197432c84ec99a31a94661c98108dd172611781dd0b921714318939e8d0b1624373467f8cfe1a143734cbf8b0613b2653c02102a5327e19183b0991b) (ReplayFast.packedGroup 6 0x18e0118061006e018c1d583a1045a495c38a9213094a128443493cd16c9018e03183370046018401b87cf252e58ec57e822d043a0d040c0917d1b66495c1ce963b066e11345b2902d2a621c9ca0b4181a42621a415d84452a95018e011803700f2226c031807f874220aa031d297003a008c01b833700c2586c4348e1900f2226c1a0822d24ae163471f839d22fa26ac97c81f32a6221f2011c0610f9e060401183410756018caa68ceb0b564f0c47f406383020eac19b92eb0302008c11387cf006e0eac03f80632aee58944cc848b0c32200caab88df1661018e19b931b24be018a4ccc18100461f3c01b83ab06820184abb96250916200c7008b32804706042c88061006e1f3c4cc858106820eac1d094e300463c6479d85ab2d1a2df4aa693012c2e019492e92a1267e4d242d98c5693330d0419b8a9683031f3c94b8a1b15fa060469d94e283031f3c50d8afd066e0d04030924d07620604a2c92c90e12089c4378d4684b7112c44b418194361f3cb1d803715fa0cdc92683b1068216440308f191e76060470086190a1609f476e89912c0a066c0d28999055a386422286d50982126ca538b671692096c5af4e018896307699d918f0cde464a50dc7cf006e01841a08337152e160400e8f191e7616acb46954d2602286c5bb4a97a552567433c84f703a61d8438985450a3240648914181a66258ec03286fb05764ecc4e58b15030229aa50dcb7b14f6276c9c68b3292b754ec4d5407992b64ed480040618502018403c87cf006e2a5c1a0924b066e198c1418275045a307406e83ab0742495c38a83e3094a0f8450d4c1d91a60cdc94b8afd043a380438483b1249a3c5c8ad889694374cec7f3897f124a401203cc28100f123feafa84492aed03e6a6b897f03a101e63e7803700c20a0c2c88a9711a60b041598f1925c20d049b8939f143601fc03c83ab01f20e842ed9577044e23fc5be96250916200c25d880f10221f6c4238c1d0892357c78e84272be9357e4c0846f0146357a50dc7cf14362bf24adc36f12b5323e38483b0952f0a0403082830cc64c2c6474a87952e2a9c569898d150d323e13a8d5294374e7c4cccf19044e4b841264061866e0b1c70c806107562d92030c7cf1436234c19b82c7006e4a5c96f8afd2c760d040308c8f045a087414185110cba26641ce925707c6112c99d866f204246e41bb91cc93332bf446983b10e1a26649f14061808a09dc0304c8f95fa386464783b11a77089c99b4c8f85063cec652889725b242e250dcd3b058e0a2c01b8a1b04ea08b41a083a105060a0492b8c8e943734ec50d82c6a04f04d44d54a1b80fe0b7c3e782830502089c71c83ab01f2286c4d58427135a3c748ae916a9a774a5c163828b006e34ec13a822d06820cdc14182811c32323c92b858d073a3c5c4d54c8f991e450269dcd3b252e00dc3e7828304ea0a049858dbf073a538cace91410cde354e99d928e92b70ddc7fa45319aa62cd21d2c21d0a6103fe32a895a806f0cf401b4065a04e2cc201bc7cf00ca03fc01b834123024bfca2c87cf11a60cdc032822d1c96161cae583a4a5ff0eaca3743a58e3254c41d25181a8b24602972c21d03e6219201bc0ff06824b94aa68ceb0f9e00dc4698065045a392c10e821b12fa1a4c384833728de01fca1984e71ae54b963e7803700ca08b4725821d04360cdca3792e50756176c26892ff1c054b9656c88d3066e51bc03f83ab0bb600ac7018727029610e201bc0ff00ca0d0419b803707564604675938b25ca386429452e596164b8e2248b0c806f0cdc1a080ff00ca4e2c12795e919d6019407f938b0cf24b9401b93432a6a448a8c0d5e9271503fe1418281067a03fa678c43f19e103fe1a080fea2b70f84224902dab2652827f3d15b205a00e401e8fe6a05b526ca9a84cb23ca0c5c816515ba182480c4969180a00b40142a0915a92ff00e401e8fe081ff1f3c4bf92e300ca08b4725821b043a0b8446983370a2225f4a37807f286603fa971c97f0cc60a0c19e92e2a64b100449652e384ea0a04985928ba8be4a3a651cca3157d01860308afc81ff51bc725807901fe03e41d5821b00561f4c21290b91ae5351637286df0c2e25b24ccc2c705c248dc0f982450dce26646a2497f858e0cdc70c901c80c34b7c94b808512fe1b94030447789ba11da584cb09056a2c9a583caf3164a2d044c68b0687e7444c83283f322310196945806526521f3c1a0954d25c64c92469c34f11a54cbe92683b0a61b4c34aa4532985064a2c03282c10f9e4c941a080f9273e392c12893c329724b82992d28b0f9e51ba98cd34319a94a2e1a08065066e198c19e928aa61b0ff41fc9128a19f4d0c7fa8317225d412e82583e9219d22fe77388bf08024532983cba7192631144c68bf6a607113455e5301ac2244743379120a5ff386497052fda68644ba97bca7b16e62dec4178b20806f4d0c7fa803720cd4b8e72592d7a78616aa813c2bb16ed3d0615182889acf500c4b24407a39e101c8e3424fa68644aa031d46b00c651a4067824e80cb01941d591668a6307cc2764065867a01921d2cb650e32543c4ac902680cb01943e795e928de10b2032cf41058e1f3c14182811e764b8c19e82df00ca38646c792d7084a04940a4916a80cb0e940328a1b065a4b5c98785310292359a971c33d25c54bbe51884451451))) (q (ReplayFast.packedGroup 6 0x4e669a191288137026ca714acfac162b3a10cd3d91a9e4e6499d81d5237243ec810875f0ee2086217ec64505f94f666a79399267607543af87710cde43fc812821923790eee1ce83baa78735cc173515d93460e6a158d15d0561268e06989a2a77328bc509925b13c947ae80884369c1b38341f283fd06e247aa9dad17506e2402294ac61129852d1e5ac8af713a22d745a39385252a1ff29d8c0ad142e29144fd898d13d128d650b8a452c8628d29d7cb2916b227449c68a70a7572b4c55381c126794e9605186b29ecb3c64683937a958b3d9486e49bb95a62a9c4dd802515894e66281850109ee473a524cc6519ce32ec0128a48a7232b4c5538d7326624cf29c5cd4f29ae075427b84d6a70f2ca45ac8a7113a24e3459c538198ca339cb218cba95c32b84249849116892b8653e848f14d911ee247849108f62b82233c6d508cd4dfe93089aa9a97471c820837123d931b699d91c695a32b446a544678dba1b946364125824a119a077c0ad01dd0ebe05683ae9103220444950118dba1b943748c6c95cb0dc41be91f094b7296c0568ae49247312c5d68a2d1246321a2cfd0110b3d4af695e8fc506fe3d5246ec3ad0b9e29c446e89d116ae2d749ce8b18a6f71a94238537394d602b44e55341890a56cc656526da23e444c22c8ff2a483432c292912285730ae45ef454b8752152a8fbc3ad28fd302660482b518c5463615c82bb17d5271e4e389caa2bb0694b01915ca3130df47e04ced9066276a674cced210e33a484a5015a4663d4a54eca9d15260ae45585011a4da0c1a7f8c35d01453e760d2915c9a1f343c69acd3506f60df48d14d35a02a0de48084909921246241bc8d34921346448d1836d2335179e9a1918c869712341a5454b875a00742f3890924820eb400e854a9213179c1d6801d1f3a083c1a185ed0bca2d9438c85a70b52349ca4089790cae24241e4959107aa109420f81a7111e47da7cec5eb0bcf179c2b3820e9a2b3fc4224941099bb313c526c44d1895179e66e85e707520d0c1cf8d1926223454949921f0a6a34bc48e86150b8229344b280110e3258bc1d6801d279a54b47ce83a51d7133761d485e7289a53cc66e8b65290221a2217c425086210ba66ec5e7289a53cc8b387190b9e33741d69341026e04d49949557206e4db42c7844d2a3d4db64e5880313ad40f65388b2916ae40f45885189a31a0dcc8c4536583924d7644380b89a1f46448c6837f20152cae32996452a76069c68748f991f22caa2f3c3a90bcd4d5e99d91129db750744ed4d598b82359a4c1c21f0171179e2b185e68b1f2ccc1298afe843f025c10f858e8bcf179c4348edb16c9179e38c83ad003a156419a8b650bce459c19d839f26ae04dc1b0935d0a9a0eb400e85592a1e13b44619377043e260c2078d58a6bb20ac909535786764d061f0903fa67640fa994c5c112e94c6e31a83c90849260e4c18432a5cb52640ea40db81b61baa970c01b02ed4b7e2848312a597109465295470ad54a5e2c586a8a51f2d0c2258b38a2bf1e148af5219866a0e6a8adc3351341432699d8f889a2b456c68c4cdda1923e1c88e91130a361c6427a80350a860f8466e442f884a109c2178b8292633454965453f8a5614fa1cbc93126220e5c373520b80f2380a0bbc01902ee22c22c3c58709d9480e0a69244a3f300d401f8f66a3030ff41ff9094a2d726a42c3858b0ddd456e1a1926b243d247e3da866f123d4566671844b1a01452ea178d008c5f1bacab846298c5e131c314503fa5563eaa818d1a9242e4642816c1bd26d1381e09b8e068e5b16d43964d1b91624d8a0facd1b03ea4a4c0fb814f2cc503161f1840119e100a6905802907f6031272dce5b19a928fe51f8445148d406627b851b2969334e6698ce4a00b40148fc83e9218540161f38401216d400644e88929fcf10fc67a4f179e2e311a62dcc5b088a10fc6314c5b98d6112c62d4f17888a313a747c501240539de33782bc9c53322c2228c829ae716d42d98a84838b35cc0e2843f19353806671844319ad37ee5ae8b29101a2d5a6f8d1cf237243ec1f7909e90e7109c43984249b6718ec2134d8985be048c9f74d3b8dca37ea042d33b20cd008e01180fb0109048e08f81229a1f1a9437340858046010c6ff808499f71c24747487d8dd21b6c34644e9a43213a443e836d201933c667d8d0f06ee0df484c4c0d99e254ca5f3c4e306c5226e71084e329b921ce22f83de8d0b4504337959c86d31a141b44721993a16262228cae89cb13947fa887322511396272837906f64002272d14b06fa3ff203cc0791135101e2c285890e4213920c0d4610302101a5afd5ff08592d2688983ff20c92c2e73b84268d0b16143424a9787fe4562445c0470315092644593eb0491286e15986908237046c5f34999884e25fe4ff842491a757b459f48b385be195444e4023867a008a360c6c1206121f690c900a8f9f2c5412a8aee8e4f01044bf4181a8c237c420291fe80ff1b1c9ca4063913a16aa030ce2918d900de16f8d888047018401b87cf0046018c03f834119d606041d583a1045a495c4594181aa9a234c57e8897045a08744be86930e12456a03fc023006e01e444d807f00c6008c01b834100c21a4467580791136586c3e7801d045a495c71f839d27c64b942528b0b03022c3481f85310b36452a0c0c4491819) (q (ReplayFast.packedGroup 6 0x220402d8afd0d01096e0ba85690d1102ae11581751b7e080400e85051126341c07280ab0502109c72d8a552752096c9cc40ab82ea111c6df8201003a224c0728bf308e60e7419a8c3109360a0421283b302ea36fc00e82270a0a341c100889301ca0acc15f80ab0c424d0c335d2a51f111886a7a933b05fb05747c440ab8a0a341c2c8920f043227dc9988445240e4cec0e8875f0e22188428080ab19a6039c05680e11a623da4953873e815719ac05582fc8c4346cc94090e08157481c31080ab19a73fb480d8feb2bde3f82055c1d10ece1d04669800b01560224099905899a707446ed875f0e22334c0ae8fbb25023dda669cbbd1ad130c62c882b314aa31749c882bf0d092fce140930b0896483a5f6cafd15ee2d6453889d1165216d40da933c97ab0ff41ff90b306e23fa25e7ca3f04b2334a223c22b088d2456656847f19f922765ea95a1179d1a1e79d852720011a0650883fd1cd9111e0ba84470d023724440468182ea1a043438447050222749858a11110122760ba8afd0d130b844404681888e36fc0ba4447850605d42238dc9113a1a243409000913b05d42c882b305020afc44e8914888f05d42b4817504020a0415f801d0a0a224c68380e5113a111c68a489d912615fc2828d071e761c341f08f5d0a4e284444e4447894a111c9d44a5797965862508d33b00b527568b68e3e888f31a4907844714a9273e4d889cf13ba27644e6936f13a90bf65028a61147a284417e8a5683ef3c6456781f6968f12bca8b4ad58d8e4cfa54bc8fd0495262e123896490f707a4015485da676432a3fcd33b1f811e7e8208ee9203d1a8e3918fd0877729ec05689da853f38348a083e7224d05d6141817484b73174ae382752686419c68f910682eb0a7c1d58f3b044e08ac14f859102ea0a0413a820b07762bf4985834318ba0c541ce84570cc61c24345928b20f6194c12d8b4688af2bf415982c70476407476d94a726e602b49e143bb849609346c281a50dca548212dc01b194905d66ce829f02ea0a04113822b04b64cdc25c82b306860eec6c2921f08521a8c9e694f708ad1a8e985859127024ebc947425b82ea089c14f8281266e08bc1a183bb1b0a487cb1d825b07c24f34a7b933b1be219bc851815d1f8d1a169d89306891f2e940128b9688af4c2c22b417582ea367210ccca3275a4ee44dc4175844e08ac14f82b303ce4cdc162828104ea05d40ed84b907764c2c2148c5d043210941e394f708af571c21b844f1dae1fe221bc68525fa19bc838838baba244aa10cc2192516291c0568ad4843316440d88a35015a1a149d585ad2cb506c6622882917ed05d611381e703d208ac14f82b3058a0a0413a938b09a6013c99b81e703d2076c0ad8f3b09b216441a183bb062a06c463b838b02ea0d14a71965b2212228401086e50b5a1b7c21b94dd263208621c5c425084e0f2c1e383b30862598425f8965194606bc2d6825902ce313c6218c51182e2fa499886fb095e030c16c94ec82eb076c0ba90b9043335846228829192906c61dd8343009e4cdc0f381db02b613642c881b107c2109421383c7076610c4b308473097e53dc0d7816704324f749988c3d242228846118bf318ae31c455882d9028221ea10cc21907161bcc34e945510ba2184431878f0f3e1eac22b848f285a2fb2247c1bd19ed0e2e1c58c7d14462acc6398c5904c71a8c0618262871720a46098259140906c61a183150776013c99b81e703d2076c79d84d90b222a5c1a294e32cb64424450802124361b942d686df086e537426081b10716358452491cb028220a46188495154d0e2e22593dd091e0e2c5108c2317e6315c55882d902d205044c5438b90ce48443d4869d0fc20e2c61a53dd9a0631fc12c8a6288db3f540ae90be886f42e423684371ac22924239813b1862472e5238c6304b23392618c6f30c8a0a6c3c8878d0fc2211c1c5945518612a5e1dd8429009e4cdc25c81752396052cb6284a3152d472e015896511fa028c372967882eb013c8e5802b11fa0f740ba80a2a71708ac140804f044e4cdc79d8f19053e16441598d072c0a00344b281a1034a38b48e5c3b303b612e41dd842907960f4c2518a9718ee328c98c8cd584b2311254bd38b0ece1fdc54b8a49089e23fc968933b0cde11f48e54a9788f62a5c66a52b7838e582a93ec3ab26ed361638482c126e23612031c4bd00c50fb6893912f07da44a28dad0ff0cde43ea6b4d33b20b242646b481d2a07b495c95b4e55a66e508c9264d9d92d60d0a6b0cbeb13f60964603443b83b6056c26e953708750a7e113829e99b73cec78c850b2d1a58141cd429f84560a7a4b5c96b252532d68da927c99532eb412a8ca898bb4cec7fa4a4183ce082a47fccb5148231740128cda872f4ff4a4782551ca90a7e6b0829f05660a0c162939f11fe0b141cb48ff849a23fc81e4d61853e0a042c882b31dba24562528b7d27fa523cacb87a3108e396c568880319c6245461b429f85020a7c10584d91b3a013c10581e90506109c21284a11ce23c748df88fd1abd0a7e2c882b305020a7c6b093dd05060b046d98b7d26e211cc5838f1d1eba3a1483f8e6590ea39926b0c2c704ea08ec5b2429f853e0e5e1608d60853f0a041418425084e39f438682c7053e0a847388b83072d4f762e4824ca07b1294986903ca7b717249ecc8fd249d) (ReplayFast.packedGroup 6 0x7de5198c5104b232c20b9c2592bd503a62e680e9005a334c16082c505020074055850d0b220acc9cf96cb1e32040c6f5822b03ee2c1c45f8bed0cc60074197869f02e60e7438484c1032e239c1d7849508fe2dba0b9c30f17aa05cc81c41f79e763c64b65850d0b222c1c9039371273e0cbc1fa830f03ee0e7424d83af139e02b415043f5a8da4e7c331801d062612945f680130e122cac6ea904b204640121d7c9cf14f229ac0128a6e83ef365c5ea40e9805a0b140748afc820716ac78c8f3b01ca597400640e985820b1400e80ab0a1a08ac11396052cae334c16082c5015614342d58f191e76160c072800d1b0a066c0fb4069867a0cec105402d8b9a02ac28685ab02060b1c0118281003a1644016822b04ea01a41ce80e901ca115c150c94b1e9d03a62c880ab02060b1c011802d00d20e74140828b04ea08ac197850d0b56160c2b696cb05be0acc150806322161e340748cb9119a2b12099d2ef0e423c5c0128e2880d328d428685ab0b06164415983b1266e04ca016c0ab02060b1c016850d0b56160c2b68f192c0a5b2c0118281003a2bf49279403045601a2173c47f092a31ca10cd63b088a273ca8194a68267380c26f9487113a16d4173935b052a4ae2081c103075e02aa081c2bf04560fd40ff802d020637bc1ce80ab061e076c140850d0b220accb658f1903fa11ec21183b3043204cc3c68c8b197305ec654c15d1e9d322e46888cd82ba0e2a3c6cfdd20e241d4466906a8433007412d920f13ee1bcca1688290f1a211c22295e106c208646958495155711f4555447b8036076c0ad849b097e05da1fac2bf005a02ac081830f0a1a3c64b0296cb03fa006c5ea41038156040c1d7c33d041503a6903822f075e03a410b885901123fe21d7cf7902ba414a099d14d22763ff44669148820707a40f581ff045600b4140801d015614341138f3b0b565814b65800d0ada01a60d281a104ea481c1f0830f12ca040c716840b2cc201a41d7813301d208bc10b885901123f8c0ae8f568267481c0e887670e820fd40ae813302f63d321fad05b20c6417c3379534875f481c11781d10ebe1d943b88835075e4414874905d1bae440a1d7c21710b20224819402d88f602ac2868313008e00b4009800f278e0a042c882b3058e3c6479d8275075e2bf40fc823b17da4b6457083f5094a2bf4163828b03a20e743af876b08ae412c8028ebb1e9d0ebe23d80ab05020acc1d74c3da7662de21d7c50d0b56160c99b822f0b2230f41d79387270130f628685ab0b064cdc2c88641112d28d61978e1888f702ac2868313008e082c0ed800f05020acc15f8f1908f607f21d7cee7075d0fd68a1906f07ea4532320c8ff1596124c645447ba78e14342d585831e323cec00681a503424cdc11796cb0626011c009801d0b220cbc23d83dd25b2239c21c84730c8232a41d789bb146a33946319643197128d61c581b1146a02b44a5c15d1fb90ebe5658ccd089630f434e9223189e31ec5108c5712960eba666c44b199a31fcb218d029953322c6b08a492662050414d87910f161d3c3d08867142e306c55382971889322e47f8acb08964cc40988c3d0d3a2ef491186f518f530f661a8c23187e00945074acb8896234247fc44b27b923464e08ab115d20094565447b803a16447b28435094611ec45f8d8f18b64e0447f81bd281d11ee2518d8f19fa11ec46890b5217d2fce12c8aa297ab0074197915d07612f3e91a8ffe958b2ba46b982e715611a7e34f9148931707a44c54a5183d22592467c42b14a12336337869f06ea28c46278caf004a322a34fcf91284244d2344c32f13411a164b281fc8b9b0cec055438b9f2e19bc7c942bd823a249a055c0ab06820af2177c0ad26590af678c80ab05de25dc34282bd0566008c505857d2b6a3c642d68591273e1a7c1ce806d071608ac9d4438bac260b9c66e42ef8d0a0af40558083004607fc2e586d7076213040cd822704950af6342857d2b6a4e7c055802303fe1a142be8f190d3e08ac2c880ab17e61a142be8f192b6a5814277822705de0f84011808100f607fc239808305660a0413a8689073a126c2e68d6902063aa415e838b0e424bbc12c8f16857b08bc46788cd1bb653d415e885c919f4cec5628df10cde46f481288cf236523369ee8c3d2662484463d8c5715624dbc63846898dbe00741d884a10732357a177c023010207fc3728083003a01c415982810d120e742e6822f0496034446680bb28660acc6c78c5b17aa29245e782ef147d2f565ea8d29150e426420091bc950f1dc43b5885921ee53bc86346898b5a0ec42e5806d1951184630884328d0b02ac66982830156008c15f828103fe2fcc04185910456089c126868507c22a1c42e933b0d112a1e21383e11e76483c2268c69073a12f425f849b29ee4cec02d92cb085246d456282311be254fc33791b28d0b45cc9858c5d0d0a2a1a6edd33b225536764c0937a9ad302049618a9784362a5a466d03d1199347e36a91ea8d1344ac8978e7720cd0e2e98592fd0d124a2c337838a99fb2f3c62d4cd3858a008a654d48f05ce4ff2618c01d297a2612041c08300452fce19b80aa910332a46254871952a2a8c55f898d15051a26a2f90668d0312bca1246218de623d2223c96b0415096e43895f0815702ac1d5844682eb10343ca40ab850605d4055856904b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xafc15981db12d607f421d815b116218340b3842308e62274701948704321afc3638df518ce4d6c34e8102855317942f6839f07520a0c03282810ace08ac2c882a91a1a2df415981db03fe1e1434b83af15a20fe41fd89231fd23dcc0738ee6875f4ff4401921122b10aa603283a90bca17b41cf828305020acc2b385a70456089c2c8801d07c20aa4034820b1a4e109c212807100f6020423982cb1e3a263c6af80bb113a380ca4383af04a6200c62e843714b50ebe5be8c6726b604a434e86f711462a7a154c4dd16fa0acc0ed896b0f0a14cc34b86a9282e380c44e9487018208642208add26b61bf41298df5253616e40568ac6843304a412988031bea4e542dc8cc68253319c993935a823f12a425684af1979040e40185bf153d01960328103067617ac28281290456089c2c888931a0e581408f857f0e120e744598d4715fa2cac95489c7161214c458780c3004a16cc37a845714d5047e0818065067617ac28281290b223cec4498d072c0a31c41d88bd50afe2bf40d0819b034a06ac37796171a364b143ff8531160e2c344068e84820701942f58dbe80cb008c03282870a1604a408f8103197e2bf4498410380ca0a1c13e850b0252047c11582270b2200742d58d070c260e7459582190686013c0818d3f055221a210cc227045604a4309839d0a1616ac76e82870b22105c2089691075d040e1a192a91a7e039457e406582521a4408f85910fb20e74595810300ca08649808a7b16422dec59983bb092a1bd4a464219ac7619e433981631fb1040e0948591023e1f641ce8b2b0d2208ac431963b0c82307444b850d15fa3c64113801d2c0a341c081924f034228d465c821890c71a4498083bb1fe51f660948691023e08ac113861396ca45a40e483b122ce2b3c5cd8ced15fa21a40568ff2823f04a4011811f0c32169c2d48591003a0ea45be88a512820c04aab9167206e1aec4e1886110c621a43ec87ab070e219c9b9458fa7e22b74659411f803a04a46b9811f025604a42d385a90456089c2f283a92aae459c67689c310d21c648b48137026a02b49ec8ff32b7a547a08fc129051200746b985a70b52089c2f685e50752555c8b39037138621a408f936d0c26183c6a38da50b1e39124e1c01d1a01047e144801d1c1637b408f8b6c8883110456e49238562270c491849514b9270ea6f89c2946712344e1c48b146503a691680e8825304a414180e882530074094828319190ac64de89b90912270a094c3a9058e04a451a8b6483e749845b241298156008c1158227003a0a0413a8283009e0ac42e0933927b206840d28129191a089c055929f0b820b8416381f312f217b430642b185620a0c14080ab29d20ea472d8ad122c637ec9cc42b1850602ac00e8c8d05060a04213801d015616a42d382c70cba0a0c13a82b109ba0ea44ff42b1803a02ac2d485a7058e197413a80230456089c4bc83a91d763e6c6f582b09d770a0c14084249cef556c1894e0d8422082403d8df98f0a07f26f8c65517d937be2aa8cdb83d60822076c1bb01d932fe79d8f19197e0074081933719f60ec2193c33b1bdd035e06b832719b5197e32f8c1503fa17043424def867a0842452c54b03b6056c6f588a512f137ae2a68dd58a6a0d0a68cc5671a32082a6cec253113931fe2268c7e98af40dc62b8a7c83533cd43ca937a82f306a40bc8abd15ce11f456f4d859bda07bcab64d0d9a4e26aa4bfc97f094934065b287191a1a3862467c8cf20052db68f58b6495d7108c4d548cf9e9e3ffc7fb8ffb0bea233a0b8cb6d16662dec5a88b4302e22c8256ed3f115d6122c6804875870e1ae43eb885e8883122c65a844110ea2b7241ec1ef1079315e2458b74907b17b42f2839f006e2be441e8c5693ff12844ff91e887e3450c1f8914c991b16a42d38df8848b09146464d738b52169c2b1897d248d34ae37d86f515d5273e20684a10b860cdc193804f1b390ebe59583af139e02b46794d1f92fa1a4c2a881ac98e30cd49974c3198e210d2402c5690d21036ead380db0271179e27485e68cb7120440245cd9bfe30c20d4c1a90b9903fe16080fe8653196c194498f8afe4a52270c4e1131d03961a780e499a70afc011493388e61c520e7c1cf126532fe0e68cbe92c700741d68962930f00741d689868c931bdc324429385b20a4a4a2c565128933368d5848499731a9492c4aed83962bb257cc1cf15f120160de88049313142c4c4496f806a25ba645c55509d931cea27821117430cd421c406f866a01ba5c3cb87174131c60cf81a52749315e32e8bed9f3a0ab25eac01d12d2456a595cb25166e2d0401289cc95ff4cec8054ac583ce520232cc4dd0cb2053247ec8fd12b2493a555d40303e21b944bd4a5f84ae281a515c6d52021160e5708ad08a6f2bfc15d8af0864b1974276896d0aaa07bc1928536855f0abc9e7954327a21b7437285830ac200da359d1c30d66347a43dc21b10f5288636a95be8f1b0d0c1ce832c88f70e7423d878d11a10aa67ce82a8929740a482094211eb124568d2866f2341233650180ad15391e36056813284c7308c63d8c7118ae098c51045d98df617623abc1ef04110abe9e781e70436081c157808112751736ac6891486530ca4219447b9382297c4f9925b1441115e0da80ad25cd0fd63ab8aa285cf28cc4dc848114550a861738aab1565) (ReplayFast.packedGroup 6 0xdf48e343bb89e63ab21d7c3990cde1a8a1cccfd52a2248021b2d04123fa15048f642e794ee2bec59782e716e10d764aa93c885df07549aa8e8e85cf16d491442af92aa0402154c1bd0376287214fcb71167e166c5ba4273939a27642cd89dc84c712042468b6884330a0410c83a9084a109c4d684a1078e098c138c5670ac62d92131c1c91ce200b4a268c531106098c66980232586026402f42639a322d9210cc02d04c60ea42138425045a02940ef84a1078e0864a2688831bfe52f41d48271057e34640a9804326c909c61d48b64843315342ac821884c72c2c1cf9257253a08b210cc97f094246fc75c41b19fb60de47ea41859f8a1c6c7de416786f20dbc85641339f8a3ef41bb8f548253140c27b912a823719bc08d412580420f2c8e1411ba67644ba074c1e727c5036e1b2846a80d3100c1f5914680cb4ce46bf824c805b01a40168065058a0c9a034c065005a15a406d80ab04220cdc03495b50a160824040807b00e215b46838f191e76198c11582270b220074675828704fa37c40fe822f266e26441d880bb03361c2439884c108e6128c22880e90236057c092825f26864262092d34320b1046e08d81250252057c21f82b505de2a62094c15f087e0bbc55441259376057c177411b98f2046c21f82b513f9046e21f8a1881d303e43af87610ee21c4c0748859042e022480640e9a1de43b4a3c90f281b70194016801d0b4e15a44a08065058a00b2068cc4b145a094c5d6406980ca00b403480ab100901a6016801d1919018e0409432805b00b414380691e323cec016827b044e019403182d501a2076c193812b0456164400e95a701b60e74a7180e9055e046c5658125118a233424881850e9a1d3c3eb8861070e0ff48a086bb11fd04963209616823729244dd811b118a280c60888cd092a06d49c686f526d6306a08dcaff2c2e472c6b08829036202b450b40e9a99607f49358d8f25b6471414f8c5d22824aa4339847a81b7532c1d8933703fa035e93589aa81a30f840328069005a018c19382d50456089c2c8801d026e09ec09a80d1073a3cec78c80d7083e036c2c094f711260f1c09980e90236317498088cd055e11ea08dc06500d200b40318327045600748e282af153a280c60888cd04b21e7c24a8bc881d3585c60e8bef27ba125446840db883e036c07483e127524cec08d83df24d6280c60888cd04b20a8480f411b803a0f1c8e281e927b21b7c66140db883e0eccb0b85e709d204cc1e383f505ce096465140d7873a0f84032806305aa076c0ad8327025608ac2c88473081e12fc24d817701ae036c074c8c524d604ca06dc39d29ee019419382d50456164400e80db18ba45044668673055e49ac23d40db80ca164400e80db055e49ac8e240db8d0a2a745018c11119a16b412c818504c61d3433c883b0bb1035e00e8aff267600e48c99155231624940898c1d1a0a25a4145868481a300b40e480690e1a04d413d813700ca018c16a81db02b60c9c113801d1e763c641d893371346034420f80d7072604944428aed24d60d742b540d7844e0ec499b822b17aa295c5cd8de681a300741d889a300ca0c9c16a822b044e1284068821126224b0c4c08ff081a33cec4648bd480c703a4055402d80d2034476e80d10a160194034802d05aa076c193822b044e164400e863501ae0e746838063066a0d04027811b10ee0d8461883cb0766103447e80db118a21c463b85e719460fd492d848e823701a40168063068224c42c8806500d200b406b839d04560c9c068850b1a0e018c1a0813305aa076c0ad801d238a0abc34384bd01b713a44668cf280c701a4068850b01ae341cb028f19073a18d41f08065005a0b540ed815b064e08ac113801d04224c44040833700c621dc61883cb0d09018e6838f190b2204cc03194f502be4aa2031d1c5250a198403192d109d219e454e88cd26764f7424a901e81af0344285806500d200b419382d50456089c00e8f19076256d406b8d07266e273c0fe887714ad03460328069005a0c9c1158591003a0a2406880db073a3cec09483350682013c08d4129873a0a2400e821101020cdc08dc11b227e35ec51f89bb015a33f462e411b851238646f68e0b0042249a06dc0d100ca01a401682d5044e3cec78c83b1266e076c0ad81c913562e6c139888481a301a4016828900ca0b540ed815b064e109421388ed0236263c6f682a5054631cc65288730e1a07241d886e7073206ba016c2830059026e9ad848918cd01a6032856700d20824108808100f6169c2d48227003a0ea42f2833701364ce46f793d90342069406889790cbe409c138409b80ca159c03482110752072400e85a90412020411385a7045620f419b85ed064e0e7c0ed815b00f607f470684dd0a661aa44c0809b0c7e129406d82891c1636140108365113d026e0e4815b0b220f84a0b81291c06026c274894d153a233499d848b203d026e04d83670042017a094c69716fa11cc44e9487025208641299349129901a614180650502169c2d48227003a0ea41cf85ed0bca01a4170929f2672596c0f581a1034a25e430691eb26f6128457540698bca17b41d48065057e159c2d385a9003a0aa44bc80690206082c19b89ab00c328ac3088060820739dc6f34069803a0aa44bc85e50bda0e7c1d48283050201942c8810300d22662081c1c916fa)) (q (ReplayFast.packedGroup 6 0x175c06590d50a3613f4a5985350a924612259c4fd0966535a29ac0cb21aa217429a8231045243aa29ac0cb21aa14d4438916529ae1d7c3b594ef0fb114d606590d510e245948c185350a36535c3b087130ebe1dac2818cd9262a34b2438c0cb21aa0cec19e91831f520cbc27b851b006601548b88d2d1ba2095c419485d81964354804885d22ca0cf47d480e710e1217642e80cb21aa535c9da87610e2621cc8c1851b25a6112c77448738b024b7242ed00910ba032c86a934322ca0cf47d4887180aa0cecabc918290bb039c7d4833d2686459229ac7cf1f51032e8888855230614d42eb80ca8a6b14d4065d185107a032a29ac53510aa460c42e91711066536a42ec32f0a6b032c06e8855230613dc8b2804129ae1d9c3b187610f6e20c438994c10dc645d48b88ee9060e11641bc900922fe0e44461929d09af116c85c40cba22221548c1885d22ca535c3b1878110e221cc7d495132af245c402885352526487c117825d0196173c8c2802d09ae02ac9354873a22221548c1885d22ca535c3b0871309ee0cdc0419171005a1b8c2eb918490e321748b288711f5207fc8ab88552306535c3b08713066e386c8b84871a22221548c1885d22ca535c3b087131dd23a340388211013600b48c288638bae112c2a3485da9b621548c19513065e45c242ac855201200e442e876703a12176888885520120d047d480e70e4a1f6402b966890ab21541a08fa890ab00cc115918509fa07543b387b70676459442a8163210a0a048ab48558a06356a420c203004520f606e802c906713dc4c944a789ee129c66747ff88b6508a3ecc33522e1167e2eb84f112de13242cf47cf810600b2356c39106850aa6961802281e303c435682a88f3f08746a343f589fa4b920b3d65f02ce42741b9909887e341f41b7907887db12bc2d983f480d30fb403483f08e9b0824011472d822e362a313c5010c4e075238dc4bf084d08661d682188d835344aa6897c8d7f21bc78946bb84022d52354c7330fb64d1a351c29b03b64f8a34bc02d0be11a1e32a88548d0b1bd42cd964e8cd34cf43d487390fc24f84078407780ee008a330c6610e025502330cb710df62dca32fc44916b1190616f8868830f095470281868c7f09540c38841269516ee0df81bd189511e6a758c0b1b0d0d2ea2f9112815f00e4a6780ae83c7148c0f14263869629dc5ba8b61078e098a1a5c34b091a11e45b383c716dd0d2e5398a7d078e0d2a21ec3ad0b7610f44ed45bb875a0ea4419443d875a10f44e9801d0e0e13842f885bb10ca539a21ec63f075a1c1c2f8801d0752275c318843d13a118fe1d684290752232a309c2050045183e0ff80228c1b1f4c82a458789360f1c4ca84c10dba54f22b6c3ad005912d654189b904a62a8a248c3651f250fd606188f485430a841fa4437940a288c4148a6287ab109c4c78424875f4ccc864439991622d521c5cb1d169a2becaaa8b6886cb05748384311878e05e211bd5d7189d026e14082c5057e026c10085610aaa0c441d5833b075a1c3471c80ab045a27541b28427046e25fc2c34365894a1c5468a43118136080406e822b062210ec1b2930b219234b442e436581360c44100822526f20b1415f806d07560eb43868237072d0c4619d809a846f109c2128e35094211741e391d684471434055409b813608ac1d680ab044614348fa820b240e0eac06e82bf04ea3c642d581fd2d9615fc0289273094205e40e887230eca3e8c7e88fd5046e3db2111c50d075a4b5a0bbc15d2181026e1d5809b058a03f407b820b039605dc0f489550fa6048c1128223269a1b9477b86170a5a2564a988511065e256a0bbc20b12d6026c05b82c5057e03f407b81cb01ba09d41888051003605dc1b28efb24723e5c7b18f8507164c921b2c3ad072e2f2ca9883608623072c06e895503fa1f4c194860f1df612d491c8057047f057483442238dbe08949a640cb8bae097204dc09b041608b4123821d2c16071c0f582c523ea072c1d0965904460d0c06583af2a6232e424881791de1088e10e81eb03d2072c197832d009e144451583d510f5032eb0581c7058a0eb4386820b045a091c10e81eb03d24f248fa81cb0686032ca98830f09da21ec3068e2c81970d0c1d680dd094a523c4d584390d821b741888cc302f20d942eb84368137082c13a82bf23ea08b41098e3f0136071c08088850196088a04dc20b12d60b140ed81cb05660e645be91f5075a0e841a183af2a620c3c2488ef10b1e05e4ab3927306c21a5c08f8e0309be227404d823f0b6a19a444a4491861e0f84250840b08a20d84467856d1c050ebe2528ef1117e2b421ccc20b12d60b1415f92072792072c1d680dd06860e5c5e583e12a620c3c97a836103fa12840bc8051075e0e643918613124a1242309c94b086e48bc1b246118bae3f42307c3ad1795179630792970dcd169e58594228adb14cc1bb8f8d02ba41aa2b5c13302ba33c2299d07302ba3e520f1c23100ba078a25acf971f263e2c7ca84b51f1d135e1d0956289233d4404f8fa682672b5c099448fa252471c2eb91c888f71f3c58f44579a9656dc26b43db87b60a22220ceb3042110ee28192a2886f3f4c8ef951323f90b9e173934914d62bc4598872d1649108e57283772371107e055822c87f70fec810904506f241021fdc3fb239a0dec8fe43fb86fe) (q (ReplayFast.packedGroup 6 0xd9c7f78087011a1c3c10b810d019205842bb459d885210ac81d841325b61354b5544d18642132c90443c387860dbc1bb834720420ee47f2833d1eb6058c140901287730cf40ae8f5a868f0ee41e1836f00ea012484f804307dd01d61e1836f077201d48e788ff068e03ec50a84d1213e106cad344d18506057c8c7434787860dbc1dc8075239e016c47f8347213e106c396434787860dbc1dc83ee80eb0f0c1b783b900ea23fc1a3909f07df05747e14347a13e100407d909f00b60d1c2fa85f7238245846e190fb1bda44acaf790dd05464d7425f81c8868f00f46e190fb07de51d44a9822f0a2644acaf790dd12ee19cc8c7407587860dbc1dc805b11fe192409c83e1081e47042fa8075066e15248d7875f08563784004834680eb15bc27e805b0c9204e420791c10bea186417a8fc3006644ac0ea875f0ece1dc43ae87250a26089487d808f042e08bc11890dd09a2037444f887100e913466ff8d3903f10ee647f949109a23d0c19e8fd9292205741dc84190a471924ab844d1867a134427e83c30ade0cbc42687631062148c491859c8a4710040ae8523125a057c49045238d561abc42681570ebe1e0c01e86730cce186c4a98fc91aa23534490851d0a46210cb42931c92471344200884d0eca20d42cd8629061619cc0ae89219f4a09d47da48a789fa522a268c32f11fe229c268833d1edd134627e88ff114e429c02583c300ae248c26883e10816248485b492389fa0084b3344d191fe4834268926509fa229c853804b29220f0c2b789230852386402b803303aa599c3af8087003202543b8871120be085c940822f03fa413a491c05709fa0f0c96c90b7200a24862fa842b068e1d7c95848a78096229a47fc3c306e60dbc8e388ff067a3f440b18281234123fe1e1837321760dbc8e3815d067a3f421a3c7110fca0c6c1a383bc914f1064424c00b0e5b192409c4423aa1e10cc9308927086a3aa436a86dd012602540cc88ed1b550f0e39683c3206a16442119199067a058c7e5472d85021cb23acc3e72b1d1cb62c883c3206a108c42490ae87870f0c8dc872d22f242ba396cf03009219242d881388c93046439694bc8787212485786490826479c20c91ed083a47cc1f087590d620f0a424c15d0eb30cf47e5464980960c4c19e832f09de3f2c8ea80570c92057485794bd0271192606e92388b531d9441a87670bea1d6442444eb9242229a1e8c4fb29810e663748398824b004c092424589d60f42069c0d32c8d019e0338244844716a411142c989521922149c2c9052523f6ac38bec91db0d3c47e43d189ba0f421d2c1cd074923961d5802c8f0f1b743c348d1a686402a467c1c7093658fa453c655114d1946384869319f61942450c48d11334fe43ee882f10221644109874925e608b243dc565058a253a41ec38d0f0f159416294f28cf73a9433d472980924d72385c56119151aee63e848d155d16ae11185aa89af18dc2ae869087d70fac38186f919610fae62686f518a10c7618e90c507d6428c6f4845926864cec7f4836f07c242e472d90b307bb174c22d84e3072a0f746fe87d2863b0c741f580ab212a00b404181631ee50fae19d83ea893b3b8c394887a87d70ee419e8f72877341d486183b9218a175c24e43b9907a0cbca8990aa863b22847b9856d218a41d418e8fe909ae430c1dc90ab0f0e0df41f544d7863a3fa42b690c509ae116485144d7a0ea15b418e8fe911423dcc49580e706625254855431d863a428c4508f730b9e0cec861849d90660cbc855431da0ea15b486288a11ee6173c495803303aa1d8c41894c121663bdc180875f0ed61c449a1933b06f242fc24e90c309ae414402a831d066a42aa18ec523063a542c44c44d79bd2173c2b6892b218a22847b9803303aa1d8c41894c12166025c9a18379217e3b1477b83012676127486185ef0dce0eb46ff86bb02c6425224ec3e10ada14e42f8870b09ae1272450c33721560cf485183412186173c4cf48998712495c8314787865e428a32bc3911ca117b62c0845b1c42228401083dd113213542f68d0685f71c2c17d43d18cae0f42344d26b15f252022cfc1a5055a35fa290c6b10b4513066a2839a87d700d42cf41ab955e05cc4db419d9c264eb4869400b8016568c143819d00b652bc99d400b833a355402d82870082002c7368e431cc217dc290822b1cd5002e0ce805b050e012400581ab07c2100c1f58e151e4906ae0ce8a10801708940ad819d00b6535c3af8771008235541438f371d0638dc118822b1e620a042b88e9d042e0a340058d04833b06744678287009206ac195c1a705be1ba419d946d058e369405a88e5065506ae0ce87870dda06acb4b8688833b1b6c0ce84c124c649f2467c33d06764e3c0ad47878dda1b6c3c388cb8ada17c23c3c56d075a0a1c19d805b0876535c3af87630ee220c446183ad0b9e056c46594c11cd64ddc04a87871c79232e0ad8f091cae4ddc04380951c5e08c473c48bf850a3912459c40d232522be1d685aa914b0cec19a808301ba16c47d587ef230d228e712933b1f5634b486b489f8136084244ac21116c921ee01c94ba90e700e48114871800e014410b822f03f121262fa884890bb0eac66e42b78e060b5c15b864528c60bfa42ac39d1885119e23384328fb3102445745359b761114a3e40cba22214d48c288552306) (ReplayFast.packedGroup 6 0x67459f8a6d168a02dc66e419da5fe0ea441380b4816f123440140b5968606742b1946f07560b8423983ad065602d405b8b4514da0fac5a18b3f05c60c5a170c3ad065602d405b8b4514da0fac5a183b507722cfc17082e3836e03441a793f91006203c40c95ff0f2e1eac49d82e2877338c45a143b5968638c418bc3ad01a229b40d98c4d168a0fac1178b3f05c20c5a195c3ad168a020c0688a6d07d62d0c11792b7279216ec59f82e10976203c40c87970f560b8c6268317897620444238749101e1e5c60b869d02d21f74417944527424a3496388e91cf61dd4a3842e385d20accaff8d0904c2511458b42e1967e29b42468b44851b32d4625423799562b046178cb312ce4e720cecb43033a0eac0ce8b3f051a08dc2248b38851b03449a682130bd108de2e480d0833b51bc06887070b821a5a068c23701a20eac0ce423781a22204146844d046d0b565dc8c4881a30eb416a82e305c20a342b682fb089a0342171c56705a90b86146891085bf0eb42b3802d28990a3616a82df05aa0a3449a883c851b0a3412982d504aa258c16282e11c26159492942e191220b52146c2d5051a0b7e448819c85ab47dc725428d83ba20f2134c2c50e61099e0868db8847341c41dc831c841f0ff41ff831c83cb1dc43b58fa083c351545de885702561e5c8bd828883bf096477041a992d2265a0d3c00b00964d72037c34100dd068e8c68c0882b713f427b914e80b717049e0405987864732005c05902b6076c02d800b067a0cec1058e7c8017002c02c815b03b6069c36d86e905c20cec16a832f0d2610e45b2810787560ea457e405b80b6041c005805902b6076c0d386e905c2068c105940d010610e452a843f2bc1068e02d800b00b20b8457e80231b920eac02580f50655016e08381de8017016c722800b050639b2005c00b1b5a140402d8e4505be10040d18e67109a1d942d488351cba4d64721947102ba198c6918205058d068e0058dad0a0200f440b87650b5220d472e8dd726b2390a005c1a3001639b20d1c05b117d002e00581071cce06a46b641078676016202dc05b1cce016419f81631a45016e29c82b328f6056c29c82b303b60824320405980b2068c0838e4503ca016c01d805902b6068c0838e45102e1d843898f2a8353056c3378872820f07841d680ab020e06a20f0c0590a721bb436d810703521a5c05541a98346016c2ab93428347041c0d4808305c2068c71f805b005a11e401680590a720b8437686db0be206720d4c0590a72056c0ed82e11b9207841058afc8347068c15981a88347068c1078e228347056c118820f034635d419b894900ba3a52107c41f03c3016429c81df8dda1b6c46541a980b214e40ad81db0e9a068e02c853902b6076c170820f0a96372457e4107814a1d2a02cc05903c208e413382e103be029408381a30ada06720d1c1df014a041c170819d05c2077c052810728fe173c17081df014a08b471f8107003a016c0d1855b0aca09a4a2f83e1051a06a4251428d8cb212cc6e584091e1d09a602d82e1096a535c281945f0ec60f8441880290f2a09a432c849324de3bf2134d4d70b421962133c1e103be0294083802d00b60b8431e84788473078402c823903be016c05285570bd609a211cc1e11b5a016c355945e83c3016400582391ada099c735856d03c209a602d83711192395a133c05b00b208e400584591ad908e6005810704f6016c16f82e10502078411c89f704ce0df4016875884730784140827b0016016c11c826706fa15b43ac426782b61dec6b8423982b6076c140854b00b6002c0f094d70ebe1dac29282390672360211cc05b06fa15b419c8eec83c34d0c02d41078106372202cc059050e01640ad81db05020824750887d0c8101660ad805b1cce535c3b288350ece1d043af87830ed61dc41da8ddd108a00ec0528d0b04723d0c20494c5020e3cf41138e3b011208c44a482170012016426484cd0aea15e439f81b303c20c5c310862c8473056c7338d0b03b60b7c30c827d05063a1c1048ea102120a34133876d04d2299c5828b13047217ec0bd82e32b0521163a58d9283cb056c28d805b1aaa443c0ef8041102e002c3af8d9f1ae21dac14681e487a320c41e8475982b63a9c744474b8016077a32ccf47298a378a325c52b240514be0e5893f0b821964297443d887a276228fc64b0e961d1c3c7881b0a3e0a6a396c37724dd1c9610c83b08d5f3abc9cb46ab87fe016a333c4f5210516762b696ca8aef15b405544b185e612c228ecf872226445488e8e9700ae14649eb41e59a0a00240f244d389a60cec83844d3867a3d8c27b832f0e3a41a21e0c32f20d1000628c8dbb2936208c000937487730f041dc90668783143c18e866f065e0cf483494211ec50ee6180861926164cea04fc09f245a134c1dc409f811a0cbc1e1837f0782134c1dc91dd2646106496691db07ce4c7c1bf91dd0ebe1f9413d809f24f65352269c15d065e0cf47e443c1865e478a1dcc32f214d0d16966840b06260044009889a821b13f49dd408d87860ee47f2832f20561674916904709fa043419e808d00ae3d6a086c4fd07c21064209904120761ac42fa8759108a212c3f28769078200140ea408d865e40ac2ce82f31b220d1419e96ab1eb6134c019816303aa404c3af87710e220c6c18f82770712132428e900724ae)))) (q (q (ReplayFast.packedGroup 6 0x523c0d18b7d15a2345438195970f521e8c40a8847256a338c6d48c368aaf224439585568ab71bd4a1e45258a4a318c4488b288aaf0eac5e0454f8b362e9a292c66307564ff2291ca7116ae2ca405b8b5c89b719c431342ef902e0bba1eec20b12d60842005c00b07b9108e0058422896b002c32444b380161ca223cc00b0bd911d6005904888cf002c44f44418016119a04dc00b0135101e005860c87db002c31743cf801611021e5c00b26b90ee6005915e86d3002c800432b80164b8218bc00b06d1048e005812285ff002c203405f8016017a17cc00b1c9d0ba600588d885c7002c6c542cd801619fa164c00b11610a6e005888e8523002c44342518016181a123c00b110908de00587d283ef002c37741cd80161baa0d7c00b0dcd068600581ae81d3020c97c40e5a7fe0f1cb0740318016091c01840db801607348b540d5838209642d980c30cd20bfa068c959269902ee0058522816b004401082e080fb004418b401f81b6035405d83ad07d6034407281a105b207dc0d9816900fa2fa46008bff28262fe434e801f095a190c3d487a1032a519c3cb93e480fb02ec1d680d501ca06840fb81b307d602d406880e903ce176c2d682370f2e1e643d08251189e0ba4159885300f9094616c823b18a2310c623869d095e190c410423b857633da11bc0bb01a202d40f385db0dca4de410981a1075a035407281f702d20b3413082bf055507de1f580b501a22afc5518ac3152a2b0455c81bd01d20aec67b84ad0c862ad4a1287a08343039461784451851039606a80e5016a034425a8be081cb08dc07280d501760eb41f580b501a2068455181bd05d22a543d081e704761e5c17c9378834308dc07280d5017606840fb423781aa02d406884b5180107de06a80b501a212d45f441a1816a0344a7f87a10f2e4e5c109937903ce2ffc22683ab17f5039605a80d105662b1446240d58176035442e80db8176224405a40d5816a02ec44882b5037a02ec1d683eb01a20ba43d0879701aa4de410980db089a0eac19540db958232cc9cb8c2e81ab0ad405d8141075a0fac0de82e90f4a1e3c3d188470f521d3c3d081db10520a6c5608cb30d96259c068822f185e0b241d58caa8177036c06a83eb03ee0ee405d80b501a20b1407289f91462284c00f88290f42076c9f1823681cb035405a80bb26620b140d080db077203441a78291079e313465782510896076c39082e301ca082c0408d69005a54c401083cb0d650f3e05a80bb02820b6c16283eb03ee0acc0688259189e191460b81690d3a2d1c621933727c6084c0ed86ae8343036c06a83eb03ee0ee405d80b501a208049f182c5266206841e78c17189e31345098c4317d205a434e83ec879f02ec15994ff0f4208dc12c829119125654616423793f228245188a2f144a191434041a181aa02d405d80d1040203941a782830e160ee405a80bb02620b8c09582c501a208049f1853903ee0acc0d0940d2a1e1c840ae8e2925de241c78b41a1a63610941d983cd08ea111478b865b1931036e06a80bb057e02d206ac0b501a20d3c2e084b308e603540f3890501ca4a7c4ea81a1034a4a14005854f0ab617bc473865d0bca3b3a06ac3a908f223142598473266203442e085cf016a0d3c11b86fd051a05e4174802d0ace0e7c3d093172c5e1e5c90d8d152a6214940d080d509b6036c9448e07079e382c170830f0431149605a80d1267224f41099257199a0caa26dc1a101aa036c237879506ce0f3c1e3841109b64b0c93b44b3875212ca25ac2bf158912ce23c85cf046e11e405a80d1069e33747018d15005a159c16f9317024a486c96182110416290415981db100620a45fd4479816a034419cc2c500160d3c1c6856511821c1c2e0868d0c0e336c4bc425197fa20a4657407d819e0d3c9e781e71b12086c2ed807d171d067631d868e817702d4068834f0176067494281e7158a09bc0728a290abe1114518419d877202ec5048169145e284c381933113f20ad417487a90e9e094405a80d1069e31dc0ed92ef040e039410483391ad2305438540bb833a313423c8291056a02ea23cc0b501a20d3c94281e7158a09bc0728c9d0abe16220cec0b501a206740f389011ad2081a0cec3b904b2305c0b4829101760674462874f04a10a465f4825917f906761dc816905b21e7405d80d1056a31340ce83eb03ee1a749cb944504260a4499b881f0b66310a05dc3b9017631345fe84790f5253fc6584479989a0ee405a80d10e9e30b40b48251195e20a4225872103b60b8c10382091ad20ce47544251816a15a467581f711d20b8a05dc3b9037602d412c8be9017601c4073820703b659446278c17285a05a43c8815d236d02ee12c814105b624dc1dc81bb01760594097812d182e05a41288213096612d43cd879d0f1e11e40ca44b5a72e3142259c0bd017e383a23cc0d1095e1b343518c4284a305a40dd80d1266e310c25780c30e3e1ccc42b80ed014a05ec116859107d651540fb40bb82820b6c1dc81bb01a21d0c3a2878b0f2e11e40a082db01a2305c0b4819d0e7a02ec2f182510d8a4e0a0cec0d1095e1b240ce8c4288f3172c62184af01861cf420fc169182d0ee655f8bf313710ed6187804e846f08dc518432b98562af49cb8cac862f008454b42e39926335451342e194a225d20ced291266d02d605a86632bd2) (ReplayFast.packedGroup 6 0xd4601c81d7065e0cec19e8eef1e7e05146ab40b183ae12bc25684a906a20cbc19d833d01620e04264866f089e1fc43f987110f7620246f98db50bca19fa264c4af095a3bac6a8805706361f143e087bf0ed2202c3e58db5099217961bf8496870312bc25685e50f821a041c08eea8d0312b4254866f1be6113cb3d8ede8bcb12b425487eb0fea59fc227866f1e3502c61f380b11dbe350c0a28f1a81630fe405884af1a6e35446a48df3068a1efca9c8d3c81630fe420084af095a00bc3408db501621f243de80730636371c02685e48d0312bc25684c90ebe1c44b37867f9db20d1477245e587c23852264c4c929523cb2264c34529523c121a8c1d709f212bc256867f06820cd41a88d311d62015c18d87c50ed200bc0ea43518cfe0cd40eb84f9095612a401d85e506fa0d4448787b51016132476c83fd0cae125c1ce8ee508b63282264c03b06a21ecc41887af0e22075c27c890f06fa179433f8341095e12b418c8641099234f490283fd1a92195c1ce8f9a8cff075c27c84af095612b4254867f1d8e00ec2f2862f06fa0d444878eeb0f5e1ecc782871110620c6426492051e5a5a8c22d8657073a328233fc1d70cfe00ec21c467f83ae13e433f8d31066e3ac46f9866f0e22208c6dd467f83ae52a425784ad09521d7c3b387110f761fdc6f98db51d623adc337844f08020f9c1fc8dc11d7a3b041c896a717ce5a0a334c6411aad195e25784ab095a320c64283c7190118be2f281d709fe243c01d8039095e12ac19a865b1c56195c3da8f3f1e0a202c1be8497072218bc796465b87fa075a32bc1d700760a3a317c45b190917960eb803b2d0200e479083510f5e1c442bb8edf066a10e478d45779be61904266cf1b0682350a21cc3fd051d0e0618d80571aa10dae71396891d6d0d8e00f8e4c851f12b4254836a807308ac01c828f0b020cbc286833d095e12a401683a107564f244b9811f145610e2147c03903ae08ac286833d095e12ac254802d07420cbc1d593c923ea25cc660811f25ea32e4b228cb72d323312057c4ff1c564b3c3d884cb104900e601c8381267500e614786570aee0e041b1859103ae06343618ec71d2213cc338801f044e389c01c862f133602243af8765099a132c3b88835042e410c2f2862904ae02bc24a81e0851f08ac1c0828e8caf0e04115828f0cad19665159416851f12bc25584a9005a020c1d0833507564f2408f8cb7051e330232bc22b0aee35dc0eb84af09523654338802d07420eac3488cc4870315dc1b181d704560ff432b8d7d07c20e0474844db87ce3af21c0c01f08e6164436486c3044e389c01c862f0ebe1eecb448eb70702160423c87d725ba3af442f8ec70bea1ae426d465783ae0ff4b4a462f8a0249c21b1c3630059134e715849da4ea37ca1b5c91f1c550d8e11581d7044e0eb406e8d6f1c3a0dac72c8581093a02ac7268e47112639a43388d411ca60e441b196a72675127606e833d065e34947299513067639a21b5c4af093a5a241b883750fa2393473187692a562134269410bace2042c38b41d783ae3d241b587cf1ab90dae1b58f1103ae3d243178ef50cae0cbc6d08ed326864cec229837b07c23c9c23c8f388c5f19640eb8f4906820cec2f58d5d0156058c755436b8cd23b4c281862f1e8a0d0419a8d5d06d63bd2317c62f1b42075c7a4865b1aba0cdc1148ef51c8237cc91e96888cb719fc32d8e408cff18bc6d081d704523d22334c62f1b42075c7a4833d04520cec6ae8e411e8a196e019881724d25a22317c62f1da60cf4197833b1aba3bd432ccf45295a37ca317c503121d0d4627d8d6a83af0d446d081d70c5d0d461a88e6e8c8312bc256966e86a3075c76986410ebe1eec3248f1106a213f41b58ef50722007c94e83791e72116c2298f268c930dbcb3b464186a200cc9aa41d786a200cc27e81d706763d14257871127460cbc77a43519aba0d446d086410c5f3b4c1be862e8c830d446d0833f1e8a0cbc77a863d9e0e1d7c3888df286a30d4419e8ed286a303ec1a885cd1e2118be00f8e6e86a312bc255856f06de0d443dd87af1d910dae02084af095a015c0ea836b0635189e2eb899e8c430e840164611a89a2e0a306c1c5123a3452303c2b30bf757a48cf95fe86171ac41fc830a8bdb0cec19a85e9a4da17a49098d0f0bda402c99d845307fa0ffc807901724fe3f7a2f6d23301ce17b42818459292a46522f4c8d10bd2039c9a185eda322461c27e94948bd34d0c7d545e58ce21d6c40b45db838258d22d4cdd50f19153eafa8897045e16821c6c54f22c616a40ee854f0b4229541c685db29e60b142d445db8a9e16842d48565a2c6159452a454f978e176c29c85e5178616844f48b99122e1e9c41d854f0bb9176e5cc8bc70bca2f0c38185a113d22e3448b869d0f46211c2ed86190a9e1ad22edc5a91436176a2f2c5a90bb62e6415a8b810caa2bdc15981dd0aca21fc43d863328ae1d5c4bc45db973217941ce83a9176a176c5e145e597822f1c4068ba68bb716842ed89e88bc748341a145a98b521cac1d48bc08bb703545d345a99cbe16a45e18b990b4227a45d380d5073a2ed22d4cb9905762f122d0c5250b420eac5ab45a1967229c41d68b5916ba166c3ee8b188b133f4c3088f908af3048c14445758e2a007a2abcc0510523382292c5570a4a0eac4488b93075a)) (q (ReplayFast.packedGroup 6 0x126440587ac85e302a41ad849b08e60a3c0c6803f05e20dc4b3a801f0f761ebc3e682f707fe36ba17bc03f031a0dc400f80a9007600e430c86cf0d9212bc3178c81192e0bdc1d18c9285e302a41ad849b031a00fc25782a905e23c2c1be839d19010d6e01f818d02160dc41be8f0b05e32394054410b815212bc255810a85530a3c0c683ff1b99042e1ce8c84815312ac25480a915be12bc660803f07420e0465040a98842063418080390152042c20684a4821712b42548c9b095e321c19196bf086632ac372844b01a6324425684a9193612bc64383230b86257c01c8ea90cb2141c1548342815300fc05480ad031a0df4210828f060200e425684a90216007427f8a4b005a0c8c2778de51dde116c1ad96b3021a290c79f85070cb1042e01f80a9031a0df4147808302160bc4b5c8de485e30fe401c410b807e06341b8828f1b9a04c499d40a9895e12a456380a9074226f2054c03f031a12a455e837d095e2b1c2568adb08420a3c01d830105e2037405484ef005a0c8c22d8de51e423bbcb59810b021a015c79f83411aad13fe25784a9158e321c0568a36884313fc1d0828f031a00fc25784a9158e321c210837b0262376227fc587095200b424b84ff1579161e01f818d09520df400f8abd0b0e05ec7314587803e0a3c6d74421851e063418084af095213242108cb689ff0a3c01f8de502f63cca27cc18d007e0dc41bd8efe89df063401f837106fa00b478544d387ee3a7a268c4af095613441c88c850327161c36a819289a310cc5108434892f063401f837d06f63cca1c0c0ad14a5064e36980e4831b00fc1c084971b8212bc255818d073a0eac1d48193156a32140bd8ec1093604c46404193895e064c564802d1d9a166c5664193895e02b451c802d2d3a28f20c6c4af095206345638c87015a28dc04184da831b00e430c86c9031a064c36184a907421344516801f157a05ec65686b702ba1cd2268c39f0952134457186211d9a166c57344d1873e0e8425480ad14b21884b4e8a5c892f0e0424b44c588825afca66449d84f236f224bc33b065e0cf424b803f02ba0cec197833d1aa218f469b44979a2e371c6ef84f70e3910e61978dc6870300fc1c0832f066e0f1469843f98a1615b468343c580720a140b18e90870300e41c0922d1d610e0601c8381078a141c20187c50ed24c7c76683f90bd6341c75b44038c821a321e2c3811d8e37cc3e2876907890fe63df87cb0f8a1da425784ab01160d642629270878b3c1c7634381a45a00e21a9cdf30c82354201fc03f1ac60a3e14380388227180408983c483b310e41ce865683af13d49959670807f075c01f8d7c83af0ffc01f8d7d02ba344419b8d8306823654086c49d1e5d02c66d384bd035d00fe19e815d1a2100e601f80b1021a00e419e8d10807302c4086803f067636540eb80391b3613e4197866f1b0636ec91f8640821b00fc0eb833b021a076419e832f2d1e5ab433784012842371a0ecc10d007e0cec0eb833d065e07640ae8d5106a634da0eccddf06a6371a086c03f06760cf408681d703b20ecc1f3838083b30cbc01f410d807e0cf419d810d0e220cbc0ec96931aa1076601f810d0e220764209804b062613bc197833b03ae190477584ad095237cc33792b10ece1fdc22783f92b463b920ecc03f067a0cec2568d431e3651f41978ede821b00fc19e833b0ebe04346a194a91e3504363af803f067a0cec02581d708260c4c19784ef2562354469b835307f2568c6a4403f83ae043401f96950cb600fe99d81d9021a02c401c81d71afa3b3476084031d6e00fc3af88c3109a370201fc0b11afa075c01c8ecd021a3b042018eb703b2230c6e0803f092e212a01fc1d70e2200e4766810d1d82100c75b86b1007e12bc6e0828f1d620e442138cba851f12bc256805709a100fe0ec810d016200e40eb803f1afa3b347608d31051e100c2e68eb6892f1da4426440386e6201a147c03f021a1aba01fc1d707fa100c0ec810d00720a3c7998d49007e3764020862f11863bfa01fc10d03ae00fc19b8ee509a60d04796428f8072075c24b8d5700820a3c1a08f3e892f075c27f8379092d100e0eb84ff021a02c401c8d9b1b1a0de42018497892e202c3da830283b3043431481d90d2600e433446938162020c68846298d261aac6e086b300723b340eb810d1d821ac427c862910961da401c8ecd2566075a314c62d0c5217dc339964c8d67043435586afad2a075a355c1d70d47485c3dc86978ed2535a334c0fb1a4a19a400f46938256043425784a91cb6109c1d583a1196d19a66a483791aad07660588d7d01f634c2086c1d90cd204346e0869301f6136a349c1d903ae19a40868dc1109a1d7c3dd836b142a136e0ae8d3086d7025c04a836a821b0434ad181d8821b076433481d709b63af4b3f87e90f9600e476682251c4e5a2475b8097122634c4019810c8d1b0d0469846819a2e37946e6864106de000a33fc035007e345a334d61503ad076605881d91af918be32487c72a31076605880410072366c0eb862f1a22076490b462f8162075c02083fd051e0d046ca45e58952179432b41d98f721da40ec45e5873a3242264c4af0952047c1e38cb6887312ac25684a919360f1c6504351895e12b450040b1807202c41a88ecd007618bc777803903ae0ff421c8e2b1e7e1ebc1a087110cd1) (q (ReplayFast.packedGroup 6 0x1a921dbc3dd097216ec2018abf0886112455c8ab71c3249849e68b9b062a0ecc55d8ab5158605e434d85b3288657f41db880e880729b4560870707ba22d4221844915722adc32986310f0e06ba1fcc9b9157e1c0c00f861f15690f765608abd07ba0b1453643dd958229b42b487090e5e2ae421f8ceb156d0f162d99230877f547c4eb43bd844e4d321cac39507d20ffc7df43959ed20f947b543918cde00f4426949b0eca132c41a89508703316451e825919950dae15a8b0286c748dc036435b875a2554b0595c086a75afc304953a86a30d0c28785e28637493c9b143178ac60c162b68d64860707c407f41f5875a0c140fa83a9073e0cbc19a833706060c5c25282830e490c5e112831707ba0c6a190c01f27310c6e15982830432396c2914317875a00b415985c1049a493c0ed930f034a184414182191cb62b442918a4127fa200c2ab4305873e0cbc19b854b261e37ac0fa83a9066a0c0c10893ed24d61c6413e842e83eb0e7c1978335066e0eb4182854b26ee4c3c0488095267208440fa4305865e0a1410c80ba860715b419a8d6485ef06bc352831683c7416484b81e320990186271806085e300cca5542b1856228cc9a28a5c85c7343c15bc01f069505ce0b98c3a855303d4009816e852708bc0ee8958851f4d6c221844d18d5000e001851e84ff000c33d427980060ada0ecc0030525075e0018f00832b000c47a418d8006519a0bdc00327a9047e001881c823b000c3aa411380060652086c0030e3d042e001875281f7000c36840f78006210a054c003103500ee020803d20cd00e6833906b06de41ca004c51921990016283825109d9000e0018005007600e419a8d50800b00146fb800880770cdc001c003007234dc002800907fe0d047748eea807305740024009800a000c0048eb1067a0bda004c32f000a0cdc26d40058006001414784391b8100160028009007600e420a80491c2900260028003007600e46e3800901fa03dc11b83ab01520f84154816f22ee117c21882e281530e8426496868013001401c80fb1a2e00b46f2810b08e6103400480a88217042c0168de5073a00141548dd906f2195a085c10b005a3792085c0031b8e5a1c00284af0952042c08f84c9078e0fdc054836f190d042e0018dc7095a12a41c883231b9a0dbc64d40098f861f1c3244005800600146e38337001103ee00183371b8d002600280031b8e002419a8dde8013001468b8dd307ca00240b18dbc801300e443687af0fca044c13c8db6800b4cec01d83e10175000e0018009062a0d0c0018005007600e425784ad008604340bd8f1b1bbe03ec20a811d003a042c18d80512b4e00aa085c003007605ec0868ddf000a3c6c08587110f5e0854ad183f71e5905ee0858df30f8a1da427a94c6821b042c1ff810d000608543d7815f0e223a8c1a8860f1c21042e004810b1a6205741e28dc0821700240018ec71be61efc3e5803b06d6244a001c00300120d040858d571d9a190434b87c4821708ac01d40038682000a054c03b1b9a002c6ec40038012001401c800301523af4698841502ba3702054c3e1000a13ec054837906061ebc38881d90aed02a61f08005007202a433f83090f5e1c443208d43081a3522054c0390836105478a40038072141c00480050076000c75e8d310c1219043df87cb01523b040058eb72d12389c06d87948153002401d80051d7a0d8c0ae83731b823adc77b80390a0e3b5423281f70f29000e00280030216350c05483f706f21792085c00309f6164432087110f5e216c1bc80350c821c443d78309007600e40bd8d5b031a002c085418d8c821c443d78d5b00721a0414281631d3105ee32087110f5e001401c8d5b02c6374c1428e9a82173764142816309a502a601d8d431a92002c69e403f86da007a001c4af095a13ec1b7864900061eec18d87af2961002619e80390a1e001401d922d241a10441824005800a00e400483e107d200fc08581130151002600280090fce1ef4085817b1b8205746988df306823b1a0bdc0090fce1ef419d833d06a5042e3f387bd000a00e49168df308063b1a004c005095e12ac256967102260efc1de800909960c843e087f5007212b4254844f021605ec6e08db70676377c33c849c82f700e420e827f1ce9042e01c803f015309fc9168e74807f00ec01c829d1b81001625784ab095a0f9401f83bf077a0014178403f895e12b43f387eb0f7a1ed418c831b0986347201dc0a90216075c01f818d007612bc25584ad07ca05ec1df83bd05e300242638939063505ee0c6810b03ae02a41f2803f007612bc25687e70fd61ef43da93b7063102a608581d7007205ec17880a9097e0d6c147818d1ba60ffc0ae810d0999042e01c817b05e202a425f835b051e0cdc08583059ba605746a1410b815205ec1c882f1075600b4147818d007e12bc1f283051bca0df4085849b19010c1605483ab005a0cdc0c6803f2ce605741be8d5683af00e40bd82f1015212fc1ad828f007e063401d8dc7060a3b7c1ff81d71dd50d6e22d8395080d0c161478dc706820bde0ae8d3685e30bc40bd80a9095e12b41ce83ab005a125c640865709a2320a178c28f055206320bdc28f031a0bc40bd82a987fe0fdc6ec417b807e0bc427c817b2cea1eec3d78305031905ee17884f9051e063401f84ab09523bfc6e682a902f6) (ReplayFast.packedGroup 6 0x66a101d36303961424026819b8056086c0cd406f86760c1c2b4806f0406159c08b806b0b4a06940cc833504ce22941f642678396012401580972b4e0f8418988e5003e242413d933b2b463eac8c3918b2322455401982668627072c024802b012e0ec492695e2860f080c110c5a5034a066408082cc80df080c03585a5039615842b381170332067c1838151079e01bc0268331005656bc22084e3044223b2037c1a50332444c99d83f707c2446c1f6806f24d90c1e19d83072226187499d83fd22410c1e88c845322250b9e88983f326750b4e4aa960a859b00b42f642938526493a15cc3472181078e84c90a10ade078a0c9c49b0325088e061810c83e71bfc37c8d0283c30f0c8fe40ab91ca00b405581711122088c0f0850d06760cbc34892c919d60c4c00985292c8a5afc0cf927322ed07860558171044601bc11581e109d2007c21641e1805a020c11593c9057202ac0b88223112201bc47281e11b6607cc113c01f1261088e2c08d07112655320f9d3a90a9e396c273887725c507865be8f1909b2164413d82871a121a44aff8b0d0a62141495091ef264e341c4738b1a82e302ac0168f1909b23cec11380830c4201bc472859105720784285898901a207cc0bc821102e2459c226838a83c300b4041822b27920ae40558f190c4201bc47281f308ce0784b6594e329ee0d0c00c832d274e1c620f0c08308ce23948b39557206e19845be84d91e76164411181e12236058c7c84223844e16441de80d10dbe143423784570bce19e40b841e188f60784b1241f3805a020c15c822b11ca1c3405584d91e76089c06e806f0a0a0cec4498dbf12d2341c068857f040e11bc0bc832127520e5c5e583e107f21fe46fc80510e4502ae01685ab11ca07cc1119605077a15fc055833b1a0e020c03782b908de05e4141809b058e0a0413a828b146a2f2c88541f3805a088cb0283bd0b5615fc055832f0676341c159808300de239433182cd013608ac15c93c908de59140bc869f2aee200c74240a382920d72037c02d060e020c03788e5094a103ca9584a11e320f8420d84d90146141446482d281471a4406e808306860e841088d2f114607cc434406f91ca08ac71c8f3b1e3201bcb46859d1e3901be01680830456239425283b51c7212841ab8d97044e0ae44b080a3005611c4206937d1e764f241d0830708e616441448e0b1556282c1b48539066a01bc4b883c70de22df4173962508f6078483f436981061a4444a43578afe56d4b1083d4860f00b404188e5044602ac252840b0942136478c8d0705a74dec15cc22b23e90a6e15c83dc84530a3c26f8259290d066eb2a93631ace356447695652afd01963c48e8080c317bc032856d0b820eb400e854d033608740028065045215b41ab85c1075a007419a85590a9a0cec1cf83a90336086c10e925709da018414d93770ab215341d6801d09da15b42b388690c0e19744ff871485370e7c92b83a9067615b411292131c05066e1d69339045a066c0d284b280cb08a4144834106760eb41ab85070ace0ea42e08251003a152c29584ed043a08a4032926b16c908a62b385c104520d0414d801b2caa0cec2a54229868217041ab83ad003a0cd42ac854d06760ea470c854b054a06bc13d827d0d4a53f4212937e834f05a4089879d05a5051616d82d705b22f7a023c4a12c5e49ca01fc047212613f401f9087067a1072023c7cf1ece069c01fc145212241941838047212608a47ef801f06e2422c2c095b51dd200fc023909306020f8423c8e8a860f011c2b690928453011c1159092828b011c84985eb26760f848c08edd0d0619f41b4404789f605148fc945d008d05160a28341212105162c88539084100fe0a28f67007e3f7c8479065003e0dec0d3d0870676101c27b9090828b1f3c19e83370682424c8438307211100fe84781a7210e05140d39087211e18847289065007e422a0a2d09306f205120d3c33b2122069c18e866f065e422419e8f670676508484841a7a11e10bc84582290096143c07a841108d211ac3538197033e10c40d388af212508a619e8f6705ea0cec848843121264f1c11490570af652b419790890a320cf47b396cd28fa4234214841129fa0c7483b84f3296d10c61b98144885f5a5c19e8f67065e422419d87732121108619b9089067a421c8498307a122189c832404789f60c1c0238308828b007c8324047828a0f84023908706fa0dbc1bc8fdf2116423c00586bc808f0c7407a804709fa10767b38407865e0cec844871d2121051630c840706760cf419790911ece0514844440787c2421c7458ce906fa0dbc7ef800b2115100e129828e87f352040f7868885730aec15c43dd955a308a1e3c52b0a0a2be21dbcb870576527a1abc3ad005a158c4464279a78a0472045c3b70116111455c408b876e4c0c1d4801f15460f1c0de83b70dfe0aec17687a710761ea43f089b9073a2ad40618429116e2afc1fc85b32c9e4d84a868dc50bb615bc29d853d062a51f40458e190f7e1ef454a87cb099e0d5c13c43c7876e0eac98143b795820f7425c8403076e110c55c8449156e101c45a86530566007c1e38b111545101e2ae8637061a02ac28843b79546100c55f83dd003e0edc54a82b5205a1ea440a84b90b761c0456088b50886112455c8ab70ca6135c25d83c788e605e407283c70652))))) (q (q (q (ReplayFast.packedGroup 6 0x8de0dc83a916e506e653d8b7b164208f45bb869d037208da11eca7b164205a45bd86f7075a276c2df8b42846f2d0c115c4892ba5089e37b890c844318cc31c893c84073b849df88e8818f4a6406341e58676078e19e811f003e078c916930104222d0a0f1c33d044d047e19e833b0d2248b41134075a6822b4202fc59b0ab500e6a5f8341010600b401c833d0086017c140809500ea0ae48bc91cc812b007c127405fa34e01d400f911c8073017c041833d004600b401c81ff08aa10b201cc08300460cf402f8a15005a0cdc04a84f703c60a0401d81d50ebe1dc4388876b00724494865912d1c92438c891923b20ce490454392c1204612c41a483910c8a08f433a82650d42180c08f4039a6864cec1ff803883c714e4104405f8106285404a8087067a008c02f802d050207fc27b833703c61d7c3b0871303ca3ba4141820e83cb0794101851b0462385c87e4203a1be573c86c41e5950e46ec86d81e521f1078ea6b8ccf03c5017e00f8083142a024c0488095010e37fca5e833d09ee14e401180a50456242419b8221046e007c19b90f5121208bc92795430dca016c25f805f0866568c01f8203199e43c4b60875e846f14e4104823728b219444d042378a720824af191c5241e12fc70c844b0cde091c7748a5511660ca2110d339128a0b7c07487ed094212942f894170de2521c44e9251051d08361ff803e840746448bc803e83f703040e087032c6e061c3d085392532213c106419d85762ba20cdca03076e23146088a9d052a25320a9c1d7103104dea2f8f8881af066c2a540ab993e071200dc137032e0a0402680150092006c25284e5008a09ec0559651167e121419040ab885a035c462401b809208b400a804d073a495c03c8015008a0134140827b050e10b400d95e91b6257fa00dc2110ad223149358d8e802b01140268049002a00440078e070502006c103821102a617b411680ab003e0e7492b8163026502ae108855502a615a41b1822d0ac23c8c38684a50aea163417b8a2b1355006e02482870502003c00a80111c0e0114026812b00360eb41d583a1094a02ac080c19d0459006e016822d042607e42a5801b1e520ea41cf92f711ba007c92b8d212aad006eb2a85590202006c9b141f9a662153c61e81c7039629ac53c82591361072e24993f2838f272458a8259163d06b61b58b14833b495c2ba4197805a05c61d680aa82a715a40374149a1ce428420091d0824f1c1c6474123803e3e1a090d21f1ace4a4a074c56705f50346a2c88b8819f19e4a9a406f8ada05c2035c1f50685006eaaf83a4801b0034463833b207d00361f0800d003601ac0378127241a3a2a037c00d051101ae006803f0a1201ba00dc00d07c2231c00985ed0512049c9898e8a801b003446382cd003659541f0806b0ad25ac2035c00d000a004c30581970795003603580d10a0e14ac00d81fd019e231c00291f50c1600342f640d1803614ac0fe806b0a0e072c0748609044a0342074c6bd07c2004c96f406b803614ac03581fc80df570c093828880d70f8401f801300d6071c96f95c31ce233a2035c0cf046e0cec74540058396067c0cc85a500d601bc00280e90292595446382f9045e048c16985250676048474541238332001403785a5034a15e40a480e90246040400285a500de076c0a982891c160cec130861505ce472c0d68829033a301a0d6cbeb18362a9c4718c64833b20a412c89fa82a700fc19d82891c161854ae141498546001403785a505110406035810082470014037806b0b4a14ac2b4812281d30014037806b0b4a14ac07481239e8207ea074c00500de01ac2d281a5033203a40f38289024624bc7058ded084a0cc4a8740e9800a16940378199033e14ac7a08246800b0cec28386190b4a01bc03581a50332067c0ed81cb0a7200140a8814b2caa231c17c8567127a0b4c30482cd0ad20b9c9988635044a493c2d686bd01d231846728829180d03a6074959704b21c0c3d289fb093e291a074c14517d6318c60d8c650c8a1bec34e827e800b01ac00296550a0e06940cf819905f224f431a85a5033201ac002819f05f2054c090822f118e01bc35e85a1005a52f42f640058a0e067c29581cb0292001410185a5033201ac42081490a0e01bc29581cb03f21af40ce85c710ca17142be835b0aca03a20cec50703f21b5c2d2852b039606740d641f9854601bc2d281f90a5e4bea0fcc1e700da0b9a0cec06f00d6169429585c503f203a40ce806c840718240b7840d07be13b42c288e6800b0a9c0a4850700d616940d28199033e14ac0e580050c1205bc20682e907be0f84341898911ce4bb492785ef05c64d5c4aa91c4800b052403581cb000a094411089550a561a0c037806b0b4a069492781f90ace080a128c22504432104110419b80c24d8a002c2a7035e14ac0e580050b16141c2bf8251029201bc03585a5034a066c49e822d12aa159c2b48203a38a0b9a0cdc1cb0a560a9c0d780050b1601ac0d2831a8203159c9b185a500c103a65a4935681630e74058406f80d601bc9b185a500c21694035811700de080c07481a50332066c0248101005a03a41168267085a03a4116801f04cf484c93385e88337072c08b806b0056169403782030a5607ec0a880e926c6086c4b2922103361414283822d0d1e303cad383e104ce4d5a0cdd3630396) (ReplayFast.packedGroup 6 0xacc13a8225094a128c22f845d011e0c741f8909920b217dc01c828b04761d7c25f84bd12a61dc42898859045e08c49848dcf0491023e72d90b907c20314251845d08be12941128275032e083c21d82b3080246f406590ff05ea042401c828b011e3f1c3af84bf097a1ddc3b890e110b209243c2822f1b9d031600f819701f208b414190b91cb61ffc062409b8106026a07cc0f9003e065c159822d050638fc92b89d50b4e08bc2d082e703fe080435642e794e22ca45ae8b1913a206dc161c16903b103e600f819719e21c9c07c87670eca1edc41a82e705863ba413a82831156375c1f142e7803e065c2b542c3a872065c3098058854b030412b899c854723141a541ef85120a8c70540d1858607bc068429986622e2452f83311841062627b862b03110a2e11d81d484df166c2448eb483ef10fc2258a4e835f057401f40b1838206dc4df4065803e096c24a8172800b065c7db812306760cd47d592331f5a0de41b78f531f663ebc04b8ef71d8a07dc1218fb1000a10ac03280b1035e17bc26f859b19f2113467a4065832e048c19a8fad067648cc7a98fb71f560de47d9836f1f5e090c7d8842b000a0f9477b80971d8a07dc3028527051609bc15280651f3109be0cb8123067648cc7a98fb71f560dbc7d78ef706f23ecc04b8ec503ee1814002852705160cd47d682431f6210ac3b78f74800b065c091833b1f5648cc7a98fb706f23ecc1b78faf04863ec41f283351f5a10d40028f75069a09f47cc4243881a002a06bc3ad1bfe035a120c86f0a7d080e32a924482fb49e40ea417b800a0ab208fc0df02f90326630817b040633bc064811e82f7080c5228ad3036a339c0bd81d900c5080e1018c61057600b44488ce4840731841d58cdf15a602dc67341a782d2069c336827883e3065c11641d9815a0b7a0bdc1691871047e5228c6114aa339c0e0817b0df230e417687a90e9e047c569417b948a09fc0608a5503820acc0ec8ad319ce3b8467787a10caa30e434e816902f5076615d8ce4823f0a5c03140c9930e0acc15d802d19ca4a149e7826f043a157a063c20f2675018e62280630566007c06381c116720b1464a94d30f4a1e3c3d087a90dfe0afc5fb80c91a29031e5138063167202ae04182fa80c7311400f81bd018e3244382806303b24a643d082ea80c72ce413f85a1018e32444ab801f038a18342218d150ca62b14ab58569023e2fdc05a82b50156018c28e41d9988a031c59c801f03b2076c99a8c81038a34544028653064655ac2b4811f258a0d4c1a1814b01a64b0a0eccc4503b22fdc0639481038907660638c91003e0ad494180c719222ce43068d15192615a464b82432b12289a063c1bd003e0ea46498703018e2fdc15a82ed0f4a1ea43d0878f0192047c21640c9a5321f841d48c93192a111414c942d073a32042d980c90b4254fc6e28a268193007c064824103b2309a063c1bd1672007c3438c951b1e0aeca69839d158a52043d08c81018e09fa0e5c6191151050e77c808a81330264050839a823b095c62a89af18dd00b65bc834913b206ec0168b59166229e458f86f90262124c22581690d3a072c9828695004a080c109874705662c3c57e93370caa2d3c061817a805b2de41a489d9005a2dc40e18b41044e20443a48a79052e2c7a016c2e714f20d240168b7902862dac08e8b41069227645bc8b1f26ce25720a1c34913b22d045bc816b03e251443a387970ff622b45a793370426506a08ec19316c60d244ec8b4116620b5c0da8225163e05a414b81f10e924cdc5a780c3028604721a4cb3107562dc4226802507562dc41a48b4101aa200a1a4c2b316f2197c675833514f202dc5878e192c0d0b9e06a8b4083f70b9c77041f181ba2bf45988b410df20354b5a41ab8f5207ec39c93de8033003c00c81f112f505ce0b981aa868f39cca6b9453213d05ce0b9922a866348545c88253141909c62b18567058e0cd470c83a904e105be0b783da865b0cc4022833d23a20cb499d4331867a47440a4933a865b0f8470a91fa8653509c3488024863713f4aee42fb8506026a046c08d20890bc624a89a481df1cdc07742e985861a1a03ac485232e01d2076c1b500db02b402f405b80b601b206acc5701aa0c6c1788a7d08fe2dbc07682e885e3315c06a831b08fa125453a82f101db233c17d40d58636315c0768a7d08fa035453a40ed8636125423f80ed16dd0c6e5708a71092a2d72076cc5701da0356535831b01aa0ad41608a6681ab26c41d48a7901aa0c4a18dc45105f60bc2189c39d14dd03b624a89dd015a315c59a89dd08a20ba418980ed02d22c8a189c9dd01860c1e1ce8b5285f7111401240ed82860b5c0da810d0e661d1c0be815d01d90be615d80d485ef064c59d42f194e6064c53a42e996de064c5b342e7a9f64d7a160c6550c760b04a2542e3889a009216fc49529b10af695e82bc85a72e6c1d842bd9eb246247e9402180420af2154c67900490a9e1bc8e9284930e6412441f38e0607ca14ac411055101de03b8dfe847701041784125837a08ea013c0270249091626a824484ff16841c6426789ba27fa132c3fd096d098e35f81ae84a3098c2c1424984920ee211ec4d71a3d08de04d82c68373411404683fa804b2d0c11e89db166606e45b9823716ee2dec2cd8025073a2d4211ec1b907562dca03fc07f2bf5)) (q (ReplayFast.packedGroup 6 0x10f2220c0050e49108e00e842282e700140b9443f800a30f221cc01d098103c600280f0886f00743604435800a10da139c00504e510c600295e284cf007413342b1800a0ac2192c01d064908f600e823c80cf0014033442f800a4712210c0051a650f2e00283ca84b7001412d441d800a2332207c00527b9103600e8e06880f00144c143fb800a271a0d6c00503590fe600e8926806f007401b43f3803a34ea1f8c005290d0fb600e8cd087c7001463c43df803a18c21eec01d13510f6e00288c287ab00149bb43cf800a58ea1e3c01d13090ef6002969686c300741b043b9803a25f21dbc0052c510ed60028afc876300144fb43ad800a29521d5c00514050e960028dfe87430014634439b803a50ca1ccc005241d0e5e00e896c871b0014a5e40b9800a02e20e4c00503910e2e00289e080570074015437b800a274a1b8c00513890dae00289cc86d300144d84363800a272a1aec00514190d6e0028a0e86af00145034353800a27221a7c01d09d90d3600289ec869700144d94349800a277a194c00513e90c6e00289e485f700144f142ed800a27ba175c00513cd0b8e00289d0856f001450f42af800a28c2136c00513ad095600289ea84a300144f94237800a2772110c005137d083e00289b4840700144e041fb800a29820fbc00513e107b60028a1283d300141d8401d800a00720bec17d0b4507765a58a6f16a63b4459341b7aa120752006c00d00c506c6af28b9e80330b6400c41ad83ee28fa0d5cd1306fe489a0d4d42908dd06763298569058a22a463981a5044106660cb9456830f4b640028ca5076100c60c3852b0061061e101864a830b065c2e784f70a8620b43b48ccf29523dc20b8c03b02e2199c4d390cc82e300ec0a7d019219504a60cb944c822706dc76881fb06ee4e4a04ec093013a08b2082c5c115b2008c040896481fb065c786405380a6041438740f98a720acc33c94f30049017602e885081bb02b49de40cd838203040d582ea8157146428d90d881471184250409b825252d46ed40838a020c6a03fc16905bd01be0c287d9036101b6036801e80a30acc0cb822d2b2e084ca04404f852e007a00cc1690225005e1078f9e801f2b5400b400d8262022a002c3ab16fa0034002800f00320144027806e801b006400282e300a20064007800501060bec10885390c7e01fc5ee8b931476003203fc44d000901be171806f089a3102037c44d154202dc246829b26922e4cae44051875600645be8005001e014454f8c25162a308c60b93f9102620ec041859b11be08ac30c86c708ce14e42ec40518032001463f83ab16fa0014027800e803300641d58b7d000a224459a8b15114229aa027c69d04562284045401991220014028806f091a4d241d58b7d1132003c12a81dd016e0acc04d808315de06b432a801901464a1caaf826d04fa09ec4aa804f01f2359c0d48c0e80df01441d58b7d000a003c4488a690d3a052a028c051112229f2028c89100a200140078701075614c4591816902be41fc221926104a223ba028c0051006122c2438b4501360b1415b400f800a0eb4016805111220eac5be83ad001e06740a788a1075a113461f400f900611340074051800a0eb41d58b7d18fa2abc35d88991841003e1d5858e800b0eac0078005165d003e1d5800516ea00141d58a77001e53fc3d0879703322df40cb8b1d272e084c11680a500be2cfa007c005075629dc470800f0332026c04183ad05662c3432a80512aee095400c80a3250e557c58e826104da05a4a2289550f3a03e43a78011043623a447684d70b41014600283ab056629dc007819916fa0eb477087a710760a7c1d5807f0bba21e42c1400f800a0eac5978005001e0eac92e8b7d075a0a7c1a59166801f0eac5ba4005810622440f480ab040e0844295800503fa14e41d58b7d075a0cd470c8186800b020c1038211075607b44a6806f0756020c10381ed129a0334028800f01fa001404d83ab075a05c423a839724490016041821101ba1c8c00241e98756020c5c9894d05f600365c9834f0106084410381e9046e255425a800c846f020c108806f80de17b20ccc353075a0eac63a8083112233fc22582bb01920bec0b8c083114a08420a7c3ad089a340a0a5c22b011503fe7eb8f5b0a823f2a07cc0ff01f2013a04dc3490296026c176832f02e20cec1d5925f010608dc194414b865e0d34b228199034a053c0a583570106235c157435781360d3451a832f2c8a06641a9814b029e069404182af03ba263446a4353875a00b21a6c33b05da026c34882b30756234c1d5907f1d0a0eac5be834b81aa399204dc3ab01360d2401283ad089a0a7a1a4c08306760bb4233409b85da0cec1d583ad0d22026c016834911a6166c83f434985da0cec348809b065e020c1d69645033206940a7814b117a0aba198d43722950c4670084491fcd0bb6141850f065e0eac041832705da48349e485292c8a1c62176c1e5064e0cec06a83ad005a0cbc0b883ab082e0b9c31d92ea85cf468488d85d723450aae329835285270c4403a428b87861dfa124c59b00fd08c61088024839f1c442b9418789be0a3c0c3889c806319f431980310b3e0a4a0bdc089279639ea07cc01b039d023e0bd82aa80170a0c0628e5b21720f84005808e8197159c6d1408f832e05241078e5b217210ec1f080c5003e) (q (ReplayFast.packedGroup 6 0x25d2029c287045a086c00a830300a501be1b4825914d5014eb2a822d043a532c02981c90e1208f2029d655065623cc1ee864f2ae9011e16e80c1021500461bc8062801701dc1e340038006011c140800b05060814008930b267619aa008c33b0017000c14082750506002c9858ddb0236354a005c33d04c6065c159907100163d8c0ad875f0ec21c44389832f0a6a41a2005d071007252a47b14005a68644b2001c06f00a6000c0218011000a011c1408225074a0a0c00585a90415002e0cb82c501d210bc99b822f04020d548be81970876002c03e8a871a5101f67de815d2131002e005933a80df000c0218005008e0a04112828300dd014e0018043000a007c0238281044a02940cb82b308860a0c16282bf00de03a403e820b03b6014c1a1831500fe085469580b11562096410140b1828a02c454f8ab315262a9434e8645285a16cc3c980f6816320a412c820e80ff02c4207811d18f601fc61f411d80be308c61a8ecb06b502c6058811d02ce2f7c02f8bf082cf0b7c225816917ca064c5f1411d98262fd421a8ecb070102c6a1688290f221d3c3f0844b016205a40c18473092a109c63240b186ae30846e28c1880a7014c105407d832e03a4100839d0886007c159807d004205cc12d8399053205f4379844b02d24dac1d682df032606c408e82b680fb092c12681a50dca2e82037c2c500de159c218933703d101be15f820b00a607a422085cf03ea129403a80b100de42744cf90a480df129c8d695d123c101960b38ccf094e1d8c8d691d307a2477a029d33715e9000e05c8097012200140238281071a0e940cb82c500060a0c13a82bf194e0a440e480e9085e01f410081970a2202d403781eb0dca1b7c30b84bf07da1c6c1ec400381720a0c1598039000a0a0411d8197087607543af87670ec21edc3898197000a10ec02382c5012e024c048801f050208941d280a5056609d415f8443028a014c0328473030e05cc12d829907620e640be86f30d3a05a49b593a10db2238c0a082df0b2e000c2fb89470eb9061e05a806f0dca1b7c30b82450792128a0bec17304b6017c14c406f832e01f449e82010a21019604b801f032e059c0ae806e80a7007c2e793390ace58bc074875126fa07f425081790a26150c0f04005867605f40328087077a007c0238281044a0e340528197030e08bc99b921b016a01f437285ad03b607fc0f381dd042e00141e1815d1fad00160cb800509ee333c3af877100a621640ae8fcc80a7065c0ae8f80800b13c42eb82b3007a333c96a875f0ec600143b8878104ba014c73c815d1efd014e2788ccf0ebe00f42eb82f50ade0fd443386f90f4a1ea43c787e100a63afc9a78cc918060644a154053807a20cc02980e3071e3324a158c02842f0ef40cb82b9048e175c27882171ec220cc92442178ae2540410b42479ee242c483083d72951085654d8aaf10522ba20eec04b27b60a743454187808e0b140be8173003e011c05282b3030e11cc12d82bf0532110c1d8814500be05a40a082df04f22e7c06082b6830f05f41cc83bd014a007c0cb825b0042078437981730532110c33786d882fb019404983bd003e011c0cb8567060a58bc0749273094205e40f084f700ca024c023822501224ce42e7833d0ea20afc0e482470a26387a023c047067608940ee82e3076a4cdc21f8283003e05f40118281014a08542a78425030e198c00f8283087e08542398197047600b499d859b0dea21d48e8869928e9061e161804705060a041c68477030e386416342e382fa0ea4141821909490b0e19a8046842b065c0a4859b0059011e0ee80230502011c14181f5005a065c1978215063a08e460f85d7214108e600b933b213d085601682152ba20e441f74215807a10ec17787670f6e08540a4830923a108562eb815d1fb1011e0ee817d0046011c016801f08e6029421f81c70b361bd434e958510e9011e0cb839f0752011c1a141dd85860a040ee8023032e056c01d81d50ece1edc141930b042a19aa0eec32f02fa012c0c582c300460a040ee920d0472098e0ae8f9707223e4a0eec2c302fa065c13a840b00ca0244025818b077a0c04239838d074a02941868439008e12fc24d83a9097a0a440ee802d04c6009437d82e306c60d4ca46836885c73b2c0618a6b164a0e0c596404780ca024c1de804703d1098e9cf937104c50b0e19d819705063bec140803b03aa1d9c3db817d00460e34161930b042a0bf2161c283032e3d8c83990670f864cec83592f10ba6138c17f821929b90606b188f9482fb06040118281044a065c16180d505063bec1718f971f2a3de47b186b1007a05f2171cefb006607543b1883102ba41cc18e852120a50b0e140818100463bc20c0c0230502065c00f818105060b0c1de833b03c20b8c0168305004a19bc23642e38bae16240ae90bc85870a0c00f8281084e396c53882e3036a0acc58c8b2905862d7222ac43b047607543b387b708aa115c85d8d5b238d115e22b806b0059115e2eb848f1ab642f222acfc122f23db20c0c0d5003d02c60c08c6c800b00140584299800a0a62114c0050451019600296c880430014032401d803a008202dc00500b50b4e00282d2838f00140e341f9800a07e2093c005024d066e002819a859b00141664381800a0e021dfc005077d113e00e84c488870014998443d800a) (ReplayFast.packedGroup 6 0x16c7918283014e159c036832f00b60ea409480b300a213dc2e7807d1e0e1d8438985470dc619bc8f040a78ace01b41d48129028a11cc0bc807505620394201889c80db250c036405b832e0ea402d822d033202fc1cf8337067a495c03c8d151c060f8470c82a303fe029a05fc1970752016c0cc856702520e7c19b833d020202ce25284a1282e0a3c6ce83f080b70cdc1d48197045a016c19e93891c32250c3f6920a80b71b5c2b381451c1a16f46bc833707520cf40598e3300b502ce1d48197045a4e2436b8567028a383403c8e33014f159c09480510b9e345470183e1043210cc20a8170812b1ea43d087e125324e14940933480fb13dc7ac8993205101b609b807d067206642b3833d273e1d44287810280a30e7c0598031017e029c00f8567032e02cc1d4809500da0f0c028811b02ed02fe04a80030ace065c053801f073e00c414540a7812a000c0cb8567073e02fc7ff914f0b9e07c492b80a6817f453c41583c28167000c04a40a7923644f204bc097017102567918567075202540cb839f067a029ca5f882a814f01641e191f106da07842d884a4812b159c0f28094809b001c1a0804c81130184027404d809a001c889918f032e46442eb8e25231e0cdca519186809b0cf4003c0b3017e3ed427e80a71f5602247bd804d1ea6012c060922d01ea00fc1978411199e3eb47d884a70ebe0bcc28c842b0baa175c3b887111cfe0c7c94083190bfa17e4003909b1cf1030605f8fb51f721a443378230809b02fc0268fb4817f029c19d8faa811301341128f52809b01340538fab0112062c7d9837f03c902260538fab065e3eb498f87610e2613f47798fb8809b02240538fab009a00fc19784a71f59029e05380b3832e3eda053c0a701660f6c7d7836f0245029e18080a681670c040538fab007e02cc1538fb281673eac05995d11f7102ce7d5812306de3ebc1218fb108a63eaa053c591202a048a044c5d71f0d01b61e1808d03c20dd48f8406980d213940314055964a00be01780891e2d00be01783a9189a022462382e917d2193416d81ed014e0c5460b8055188616cc6e287df18a20fac03640a78ad2029c16281e2814f00bc0448c4705d22fa40a382db0ad207b400f8343073a01c462180c3037603cc399810d083e022a044c0a700c602fc04440a7814e00bc93083b31c320c541ce8c43011607b40c98c4918a22ee440087df1b8a02ca05fc0a7005e02fc1608062817f029c04581b302a204c49438c1704c255f462840a7805e029c059c3a91899029e0458b25005e029c0178c4f017e2fa432285cf07d631440598b970b6a0b6c017869b01ee030442a40bf9892064c2258062816700bc1d48c4d17d207b405980bf18920e7462193470fc6022c060c1ed018606cc0b581d6817f00bc0c98063164a112c0538c4e81672c9411780b31892097c01781930116018c6288493033a305c6278623243902ce02a808b03da06cc62180c3032e2fa416d845118a20a8434d8c170282069a053c56904d102262258c4e80ab0e74017c02f18962934627844900fa018a017ccdd164a15a40178b9718965824224865300c6009c2e482e103d24cdc31d830f00360c8c2d3924c805f07b462581c3003e0b7406080550e7600bc07981590215015662581ed189a20641469320805f312c00f81ed126e31342da80c10e02070c3be873b257621ac07880f3011201540178c51014e203c41b93f927ea04540b680b2814f312c0f68c4d0892018cb048cdd0ca6029c3ed87fb1b8a310c191958b282e0ecc16a808a814f022c18a81ed0182312c626870103863374b0484490ca63864031941717d23124231816b02a5011e24693211022211c3a4880f0f2e206437b82d928aa51140b493a10d3a20bc05386b70bee04f4023810d017e05ea089c1971d71037623f811281a306d406e401d8aa60342009c013003903a60cb80e882fb00541e74167865a3f6a0adc197248505160cb962e826f065c2704127859a084208ec4d504cd046e252841b08320862083c9150cf219cc8ff40fb82fe063c16840dba66604da058c5cb2b5501fe980802480fb1c1c0cb856307be17c203bc653073501be8019153263e11643af8761225e1c44389832f067a44e429a8f9680db1a7407d4051aa520cf4145404f802a01b403b8169009e0dc40da8af100de007c29b81d8809f01b403b804f00fe094c59a404f82d21a7403f81b5002a00943798257005a0304129844d077e0e8c59385b9032a2c140288747009d014600a80250de61e5c03e94450c8609842f0805080ff00540128107089a09b203ec69d05ba1e5c0548235272d01de5328a6b04a60da2037cb351602094c11b406d962a2bbc129835280a323e41bd4015862e00541da4031832e20aa00ac015062e10fc01681c70006110c037805100da0d8a00ac01528b201dc018870919f61e7c21b4031806218ec18b854f0892014c5b84077802a4b22018c691002b00c4112801504fa4cdc09388f30d1e09041264053aaf609b2018c443062e10fc00a802d00de00c410981f080630c5c0e381690d3a0984167879d0f2e1d3c3d0882f11d2153c018836304da219c16083fa80630c5c0e3806d0059005600a82890a0e18cc01880db117500561438053044a0e3400a868f27b1014e0cb8287045a084c00a812b062e014c0fc81350d1e)))) (q (q (ReplayFast.packedGroup 6 0x29e0028398813700143864093800a0d72044c005173d02160028bba80ff00145e6407d800a0ada03ac005044101be0028bd880db00140fd406b800a07da032c005172101860028bd280b700145464057800a2e12028c0051215012e0028bae80870014657403f800a2f6a01ac00517a100c60188197002100c60258035067600fc0188043007e2f3c028833d1e9d0146019832f2a6a3fda018c04b006a0cec01f804309e20ddc01894a90ebe1d943b08711106a1c4c29a8051068a0cbc89991390cde17d41f385470b360eea028c32f226100c61bb80350062014419e83451f1900c6018833d065e3e2a018c04b006a0cec01f804309e21644312803080a30cf47c7404b806a222c916833b007e010c0258fdd1ec60ddca54906b0ebe0cbc1a2871120d25b34836404b806a222c19d803f009632a4028834502ba3e3a028c37702ba3e32025c0050a1e00d420b888b07d203242cd832f009605747c5404b87d20ecc215844f19ad00fea48803e8087010c19d8035245a222c248404386763ffc98f875f0fca00d404f83c3068a451401e9151114e0f9c8388db904ee443201ac33b006a00fc916833d092200d401f833d065e48b4021823f1f15010e2c88035007e0cf41de8181014a010ca8988330b2a0dcc0dd86a9277900d601a804b245a3f7419e8ca8809700d41978ff70b2206e419e8f4f179e508201ac37f22920cbc02180350cde0cf434f4043a45a0cf4778403f800600f619e8691260208c201ad00306fe4532018c06f22a1009e00281e88023009c8968011067a3e52013c0111f2a0104013911f0682453c33c9535066e44da013d61522a60a140134011804e004491691530062453c337832f284244da018c33b0021009e2999073006a453c0138333226e146401e8031223d00f6839803d0c1e434401a914f004e0ccc89b88172a6a073c3af4027804e44b201ac33f22f244b2018c03d0cf2526a013d17920e500468968503002241cc6ad87b90ed2140c01a81d480230044143915280231a8c8964009818a01e2002c011007e09c401f8129000a1c1c9fd4005801200fc00282c7146a0ea40028b6480130ea4021803f056600c40048005032e173c4998079009e08bc11695d91a9e084c3708803004d010e02a801f007e0acc0048005037a07c410982e50f421e5ca0a403f807e079400f8011006200142fd81970b9e001c88b9113223e15bc494403f806200fc0218009032e484c19d80050252051405f804f120600540368b648087065c004807d0356468a01fc03f0a7203f400282a9007f00fc0188009000a065c2e7804306760f0c046914f01ce10f2021c009000a065c145808900f100fe018819700120044099833b025200240188011032e04cc19d9529000a03e2018c39f001200c2014c48b01dd009e53b826d16ea257458e4023841a0132004c00900230014011400980060c5c002800901ae01ac004c009000a012c008804f0b8201841d48e0902522d94013839b02424ca2008c33b000a0094980922d1261002600280090022012c2db80f500fd0046a7480bb071a00240028197002221a45ad80292c1a21dc0b74011a226447c01f911b080a0042004c005009e002403081f506a10026002804f00c2001402785c11c1202e400d83a90b06012c0cb84a508a9001600285cf00120ea42528075071a07d402b80510ace065c7918327008652fcaec83210272019202bc00300090026004805705023c8a02bc00500060ea40028317014a0e340828057051e0fc419888391139015e00280090752065c02482870ace54c46e194bf041207d40a280512a1e0d84211829302264ba408385132949002602b805b07c2001402885670b9e07d419e803b00124d5c0af80848013026c0ff800880b7001400181970ace015c19e95d9003e00140fa831701d2010c0a280510b9e08240e48913297e0e341e5809300b60b2c0bc806480b711c41e681a903dd015e00280031e4500161cf80b300b6015c2e081970b9e02d4116821d06ce01e40029343014e3fd2059c0b31e460acc02d8d4f032e159caec805702b61bc41d4822f00a2173c116801f073e495c09989331066205c96a87630ec2200c3c0871304ba151c2a180e301d633dc28b85150f521e843f0838f1866063466340b381020e7c02d856700ae17041d48145032e08b417092570a5a365c0bc85750e2a4e62053c91b2249016e193832f00b501b62508b83033e49ca02dc33d032e016c116839f24ae007c1408275050601b402884f7240e173c40b87610e26151c371866f23b20ddc817406da40e01440cb8817030a1d9428c883523ca42a46eb916e80b7014402d84f100ae08bc2e7839f016601b40538f4e81673fdc98f875f0ec61dc44188e7b0e5a439492b9130814f13c44c9406d89e2043c371405b80a2065c2e78f95106644da02bc051032e173c02d806d014e015c197913709ee1b8c4168769036d015e06080b300da016c02880570a3203940658ff681cb014428c85cf019644c41bb891a8197159c223405780a213c4053806d00b60ea42b381290b9e150c19788230e22032c7a78ff72d9a015c18f8ffb02ba10a414a8fdd1106104c4d540cb89e2043c2a140098a360022060c197210102fe88f8ff306ee445a059c05b1e4501b603680a780b6032a03ec4730356344c1ba919a80db) (q (ReplayFast.packedGroup 6 0x96421083e2803b516431992c9032e492c2758655003a0c9410f8099020a09f447e402f8556034c03b402d8622166c06040298886107401e8a9d0536017c05f4025845a38fc01840198156529200acb7d0166032c075889901ed003e0128019002a03640de802d26a61ea40078a7d005e2d12007c0d9037a006400a8025006a022c0078663037a00d4016839d00f200a201ac02d01aa0922017c0d5134900a601680c311b606f49a9839d00962cda012c019032e00540834019803208dc06c8025057606f401488670f46211c016836b01c603541db40298032009406c82bb037a00b49b487a3108e08dc1b580d51d860d4a00cc0d9001e00940168019168a0be4183401981b2003c0128029005a0e9c3d3883b04b21c0c9c6844b00c600bc59b85b3078a006459e844505ed00be1ce800e805300b404582f9062500663d188470f420b5c34d80a911f5003e06c802d001e00641b581431689006600780d901aa006415d80c92691006606a880301b1003e0cb802d01ca014c008400d801a013c01782fb01122e8c54080ed005100360078bb3001e00fc1948019001a2f7417c807c801f00340078047175a0034007804705da00d400c4047837a006438182d7008e0964028805703be4e34240816b1da21ea43d089190e72037c03a4057801a2a3c023801901160be4049405180a2011c02d805700c2064c2228a8880c300641ce8bab05f22eda02dc019008e4e345d580510326011c00c938d00b611145d4405b801a2ec2028c019008e003413f8051271a112c5d8405180a209fa02bc00d151d0146006844b151d011e0068251008e112c13f4047801a094402880470696037418d405181d6006400f859b001a094415d849524461a6c023c445008d012e0399228808f09540c9834c801b013c2b480190e06014413f800d0652072c1a5802902d21a74956400d80321c0c12c96370f4a1d140e08051009e15a401f82e900962dfc00682b50282059416288a9050e043201fc047007e2eb2028c04700321c0c028831b003e2eb4b1b804f05d22dfc47b831b1766198c00c839d056a042c5d240518032013c01f82e900960ca41a58349092a015c1a6849b00a1015e00c936f073a0baa028c569032e0ad416282e68097006438182592c6e1e9c41d804b15221a14049404b80321c0c12c96370f521ce49c680d100f900fe00c8bd705da00d69c68a8a803300fc02d804b00ae0ad400c80b700c1006600c804b00ae0ad4a7f87a1028201ac0e082d7009e0b14037844b04fe00d4222807e806b01ac0c9839d006a02140b582228033012c02b82b529fe1ea40a0806b0382008c035815d00320192025c06b009e0144038965100de04943d4874f00520a5c0254051808e018402782bf009e008c15d868700dd011e02380cb17462a444758bb2808f00a4023806b00a202ba023c1bf005202f407d88f1008e2a0207dc69d1df2052a05ec1bf00521a74115831a801f113400740afa73a016a014cb9514fe2e24032838b271a2e2a007cbdd001e1134128400f801e1134547400f801e012c007804f1df200ba007c00f089a029a007c00f089a01ba007c6f700524e6c01980bd015a501c24680fb0386089c40887d50b3609bc444800f070e0e1436385af0fb210243d780af0f761f9430d8359088a177c2e84093873a2a1203ec39d177d01d695f839d1749013e0278197002200b4580859b15e5006e1a0807501260a1c347944b003617cc1438569002a065c331833b04f60474986807d07b60f540138091243101f607e90ce803701d40498569002a15442ae819706760f7400d822d00fa09ec10e814d16bd006e03a83dd032e006c14388f30d1e101a049c01b0ad200542a8855d032e0cec36e86e50c9e19541dc8b5f080e01f611692ed006101d62b48015126101b603a809300da569403e410d82c606ba085c0732a19041e071801081871bd42cd8495018500a60e18028805700ac1e983f881bf037c0aa810c81b300b459a8363162a2c940768a6a808f05a437a848d008d030e178883f10c24d42054c665015101ce06185b30e0609640e082d70f521e843d387390fc220ec95f838f2c9e01cc28c85990b264f4c2a28699104602a43888647063d011e023812d11dd011e99088110e92070c023812f2609008e011800680f316cc59b4031806201e2041c01b0b9603649f181cd0592259201ecbc9057628ea00bc017007a4c2c99d912f22560e448334017832e020c083833d002e175c0a441078106008c348802d020e008c19e8679002d020e01181970106074c3b288350ec21c4c026833d02be08e2083c0bf2a86029a026c04d0ce2495478f404d832e01c40888166804701c4026933b00e20134180819700460ff41fb8107235204fc8d28071009a568c22c9016820f01c402683e507ee008c1f08301032e041c8d1919d2686568c93f9212820f041c0228848820f01c40268301268611649098d3524fe403a082c34f06be009a081c673225d00663a78169023e006207ec03109c903e62cd8010800b001410a40f7800a0a6207ac005045100860028020805b001401640f3800a0b4a078c005033503be00281f281d700140b940e9800a0faa072c005053d038e002827281af001421740cb800a096a064c00502f903060028c0c817f001460840bb800a137a059c0050741) (ReplayFast.packedGroup 5 0xc2c45384010bee09ac7e88fcf02ae18b495783450bfe06cc07f80e1034d001600185490ec21c4c3b188310eca20d427e80130676000410581db057e0b141598283002a00642eb81f1000a084c03680ad0ef1006600580011ec63e146eb8f968027000c19d8197002605dc27b8197002600cc0e887610e261d7c388853502ba0cbc85440138676004c1b2801f0676065c046809f01ce1fba009c283006607443b087130eca20d40098863006607443af87110ec21c4c27e853502ba0f02009c15d00260c7200bc00b0002059c7eb8f711bae3e9a00ac00b00023d7c7a58dd71ea1002e007800b067600046cc40138cde0622008c0291189002e13d827d0016000c063800100134aac0048006801709d406381970002003c10885ed255600260af8f6880030cf400082810002065c0078341008a08241438011073a002442481391c2a08b408b811900ce068425f810100d1002600083370682065c00782870d2201c401195d903a61d843898765106a01ec02283e1081a04d499d80090016004c00f804d00b1004e89193011b76376a004c0710046003c1a082092bb208b44c580a10012007c026828a8013003401280088023000419b8341050e1a4402280110272004c4d54011804e00040cb800f0682072419b82870d2201c4011807b081a0274041800d01e2386400e400980aa00b407482af019a010a000c33d00020acc1a08337002a0e740088039032e08b492b80088023003c1a3875f0ed61c440ff82b3003e01549a1802b049e005c008902d0032111404a4015866e003c0008341068e1d7c38881ff032e0acc013838927c600ac01c822d13aa00944998014805707fc00f9343049e448c02e90ca802f4d0c0ff803b029e093a008d343224653bc8654001867a0d041a387670f6e065caec801700e2008c007807b01021d340178031066e0004020830922f2004405f803d0b36430406790a88023065c70c9543007e0034008837d0055000600781972bb200d401f84291c3202fc01e859b239a46c433c8000807f035c9428028806b00ec89180cf225500c600f934302be419a017c197086e51649648651043a101c116402b87c2316c0d680ef24a1005e19e8016803b380c1f880bb051e0cc45ce87fc802f0d043a68337004e0074007808100f601c40118017005e03cc46283ab129a068c05f80b109060a9400680b500563952017c017003a26aa00bc337004e00740078081032e01c40118341002e54c431a8397005e03cc75482e101e100be70180f5017603e4198402d8576015200ec341001e02040cb80710046005c6759459004e0cdc01781c5003a030462f802d0022))) (q (ReplayFast.packedGroup 4 0x400280088027000400f8012802f00542b080030036003419d8001000e005c15e813300320e744154019804e0e4c00c401d801a00041d74019845a026c051858d006e004200bc01f002d002600a833b0002000c0044017801a000406d40139d923e22006c197002e0a1c00680130066000c21d81d50ece1edc0b19030801b004c01993550ece1edc3af8771002e000c143801900920894006822f0172025c0438e79003a1f0c90b9100803b058c876400d8006000400c8207042214ac112801700920294143801300664d543b288350ece1edc27e812b0016003416e8097074a15840fe83f31092110c04782ad07c204ec184801d019603ac07b802102d209e411993f2803b44bc883810328e1006600180010422081c00c81e7003600440934019845a084c0098017025638fc00c80251266058406580eb27e603da00cc22d1c7e084c00b80130006007400c8574803b058c216401988e604ac06580eb01ee06cc9f940178006043200ac00300020842009c32700070a040014005872a4cea001c0030506031c0008005002603147c4401382ba00140629066800b0a0419d80010026065c0028fd71ce61d9441a8283002d0016009833b000200147b780030a921d9441a875f0f06000419d8f5b00163e940848f931a9a13f40cb82831fb2) (q (ReplayFast.packedGroup 2 0xc0008211067610ec0e9875f0ee200342b0822f127a17cc0058e792a45002e0018001001a001ca828f7d04ca3e0a004c0030002084400d833b040e0034003800b002249ac0f380d71f123d8c1ff90c8800b065c00a85610006006c00b800d067600046a781d10ece1edc00982bd02ea0a1c00a833b001a) (ReplayFast.packedGroup 1 0xf032e001411280030002084400d833b014a0034003800907b60f5414380870122007400580a701d6032c07b80210cee19cc0d986d88017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35666 : (runProg 6 (evenMask 217) (s35666,get4 s35666 0) p35666).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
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
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h20 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35666 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3738,(R Z6957 u88 88),(R u1 Z3 1)⟩,⟨Z1005,Z4835,Z7851,Z1005⟩,⟨(R u44 Z2152 44),(R (R Z5624 u102 102) u126 126),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u49 Z2932 49),Z6260,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3998,Z7103,(R u100 Z183 100)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5091 u78 78) u96 96),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2358,(R Z5789 u102 102),Z2358,Z2358⟩,⟨Z3106,Z6426,Z3106,Z3106⟩⟩,⟨⟨(R Z400 u88 88),Z4348,Z7467,(R Z400 u88 88)⟩,⟨Z1712,(R (R Z5221 u20 20) u126 126),Z1712,Z1712⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z5871 u126 126),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u63 Z3272 63),Z6616,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4652,Z7630,(R Z694 u30 30)⟩,⟨(R Z1945 u40 40),Z5436,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2732 113),Z6066,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3547,Z6791,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3774,Z6998,(R u65 Z28 65)⟩,⟨Z1065,(R Z4857 u96 96),Z1065,Z1065⟩,⟨(R Z2184 u108 108),(R (R Z5660 u93 93) u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2976,Z6300,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z239 65),Z4042,Z7135,(R u65 Z239 65)⟩,⟨Z1376,(R (R Z5136 u78 78) u93 93),Z1376,Z1376⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z5807 u102 102),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3137 63),Z6482,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4460,(R Z7511 u88 88),(R u65 Z447 65)⟩,⟨Z1791,(R (R Z5256 u20 20) u93 93),Z1791,Z1791⟩,⟨(R u49 Z2608 49),Z5972,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3351,Z6667,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z748 79),Z4710,Z7682,(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5462 u96 96),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z2777 u22 22),Z6099,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3614,Z6812,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3832,Z7031,(R u18 (R u1 Z45 1) 18)⟩,⟨Z1153,Z4884,Z1153,Z1153⟩,⟨(R u44 Z2248 44),(R (R Z5707 u93 93) u126 126),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3018,Z6347,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),(R Z4168 u78 78),Z7170,(R u15 Z308 15)⟩,⟨(R u90 Z1424 90),(R (R Z5163 u78 78) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2503 u108 108),Z5828,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3234 63),Z6555,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4538 u96 96),(R Z7545 u88 88),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5282 u20 20) u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2669 u20 20),Z6006,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3418,Z6704,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z766 15),(R Z4766 u78 78),Z7756,(R u15 Z766 15)⟩,⟨Z2107,Z5490,Z2107,Z2107⟩,⟨(R u127 Z2841 127),Z6131,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3647,Z6844,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,Z7080,(R u65 Z116 65)⟩,⟨Z1235,(R Z4902 u126 126),Z1235,Z1235⟩,⟨Z2329,(R Z5735 u96 96),Z2329,Z2329⟩,⟨Z3068,(R Z6386 u88 88),Z3068,Z3068⟩⟩,⟨⟨Z356,(R Z4238 u20 20),Z7361,Z356⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5186 u78 78) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z5848,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),Z6580,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u44 (R u12 Z583 12) 44),(R Z4608 u102 102),Z7594,(R u44 (R u12 Z583 12) 44)⟩,⟨Z1917,(R Z5299 u20 20),Z1917,Z1917⟩,⟨(R u100 Z2689 100),Z6030,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3489,Z6733,Z3489,Z3489⟩⟩,⟨⟨(R (R Z939 u17 17) u20 20),(R Z4801 u93 93),Z7793,(R (R Z939 u17 17) u20 20)⟩,⟨Z2136,(R (R Z5589 u93 93) u102 102),Z2136,Z2136⟩,⟨(R Z2884 u40 40),Z6160,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3686,Z6891,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3745,Z6970,(R u1 Z9 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4840 u93 93) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2156,Z5636,Z2156,Z2156⟩,⟨(R u113 Z2946 113),Z6272,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4008 u96 96),Z7109,(R u1 Z200 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5096 u78 78),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2362,(R Z5793 u102 102),Z2362,Z2362⟩,⟨Z3115,Z6442,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z414 1),Z4358,(R Z7495 u88 88),(R u1 Z414 1)⟩,⟨(R Z1736 u36 36),(R Z5239 u20 20),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2570 113),Z5915,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3296 127),Z6622,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4664,Z7644,(R u15 Z726 15)⟩,⟨Z1977,(R (R Z5443 u93 93) u96 96),Z1977,Z1977⟩,⟨(R u113 Z2743 113),Z6072,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3560,(R Z6796 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,Z7005,(R u65 Z32 65)⟩,⟨(R u86 Z1112 86),(R Z4870 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2189,(R (R Z5674 u93 93) u102 102),Z2189,Z2189⟩,⟨(R Z2988 u26 26),Z6312,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z251,(R (R Z4122 u20 20) u78 78),Z7143,Z251⟩,⟨Z1388,(R (R Z5142 u78 78) u96 96),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5811 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3175 u93 93) u126 126),Z6490,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨Z455,(R (R Z4472 u93 93) u96 96),(R Z7527 u88 88),Z455⟩,⟨(R u100 Z1799 100),(R (R Z5261 u20 20) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2623 113),Z5978,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3372,Z6672,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z753 79),(R Z4720 u126 126),Z7687,(R u79 Z753 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5475 u102 102),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u86 Z2792 86),Z6110,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3618,Z6817,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,Z7036,(R u65 Z66 65)⟩,⟨Z1174,(R Z4888 u126 126),Z1174,Z1174⟩,⟨(R u44 (R u12 Z2255 12) 44),(R (R Z5720 u96 96) u102 102),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u63 Z3031 63),(R Z6361 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4178 u78 78),(R Z7308 u88 88),(R u15 Z320 15)⟩,⟨Z1464,(R Z5169 u78 78),Z1464,Z1464⟩,⟨(R u49 Z2514 49),Z5835,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),Z6560,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4544 u96 96),(R Z7561 u88 88),(R u79 Z550 79)⟩,⟨Z1874,(R Z5286 u20 20),Z1874,Z1874⟩,⟨(R (R Z2673 u20 20) u36 36),Z6015,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3452,Z6711,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R Z4772 u20 20) u93 93),Z7764,(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z2112,Z5494,Z2112,Z2112⟩,⟨(R u127 Z2850 127),Z6136,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3663,Z6853,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R Z7086 u88 88),(R u65 Z127 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R (R Z5061 u20 20) u78 78) u93 93),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2342,(R Z5740 u96 96),Z2342,Z2342⟩,⟨(R u44 Z3079 44),(R Z6391 u88 88),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z367,Z4318,Z7419,Z367⟩,⟨(R Z1629 u30 30),(R Z5190 u78 78),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2537 113),Z5853,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),Z6590,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4616 u102 102),Z7599,(R u15 Z621 15)⟩,⟨(R Z1922 u102 102),(R Z5303 u20 20),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u100 Z2693 100),Z6040,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3496,Z6738,Z3496,Z3496⟩⟩,⟨⟨Z949,Z4806,Z7806,Z949⟩,⟨(R u44 Z2140 44),(R (R Z5599 u96 96) u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2896,Z6166,Z2896,Z2896⟩,⟨Z3701,Z6900,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z6978,(R u65 Z20 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4848 u93 93) u126 126),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2170,Z5650,Z2170,Z2170⟩,⟨(R u113 Z2955 113),Z6283,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4020,Z7115,(R u65 Z221 65)⟩,⟨Z1345,(R (R Z5101 u78 78) u126 126),Z1345,Z1345⟩,⟨Z2366,(R Z5798 u102 102),Z2366,Z2366⟩,⟨(R Z3121 u108 108),Z6455,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u1 Z424 1),Z4363,(R Z7500 u88 88),(R u1 Z424 1)⟩,⟨(R u100 Z1754 100),(R Z5245 u20 20),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2593 u82 82),Z5955,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3318,Z6627,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),Z4680,Z7650,(R u15 Z735 15)⟩,⟨(R u104 Z2004 104),(R Z5451 u93 93),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2753,Z6089,Z2753,Z2753⟩,⟨Z3578,(R Z6802 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,Z7010,(R u1 Z37 1)⟩,⟨Z1130,(R Z4874 u102 102),Z1130,Z1130⟩,⟨Z2230,(R Z5680 u93 93),Z2230,Z2230⟩,⟨Z2994,Z6320,Z2994,Z2994⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4146 u78 78) u96 96),Z7150,(R Z270 u22 22)⟩,⟨Z1393,(R (R Z5146 u78 78) u96 96),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5815 u102 102) u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3194,Z6535,Z3194,Z3194⟩⟩,⟨⟨(R u12 Z472 12),(R Z4500 u93 93),(R Z7531 u88 88),(R u12 Z472 12)⟩,⟨(R u100 Z1847 100),(R (R Z5265 u20 20) u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2634 113),Z5991,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,Z6694,Z3380,Z3380⟩⟩,⟨⟨Z758,(R (R Z4751 u20 20) u78 78),Z7739,Z758⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5479 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u63 Z2811 63),(R Z6116 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3633,Z6823,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7067,Z88⟩,⟨(R Z1180 u88 88),(R Z4893 u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2295,(R (R (R Z5724 u96 96) u102 102) u126 126),Z2295,Z2295⟩,⟨(R u127 Z3049 127),(R Z6366 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4188 u78 78) u126 126),(R Z7318 u88 88),(R u79 Z340 79)⟩,⟨(R Z1470 u30 30),(R Z5174 u78 78),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2525 113),Z5839,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),Z6566,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4551 u96 96) u126 126),(R Z7565 u88 88),(R u79 Z557 79)⟩,⟨Z1892,(R Z5290 u20 20),Z1892,Z1892⟩,⟨(R u100 Z2681 100),Z6019,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3458,Z6718,Z3458,Z3458⟩⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R Z4777 u20 20),Z7768,(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2121,Z5500,Z2121,Z2121⟩,⟨Z2860,Z6146,Z2860,Z2860⟩,⟨Z3670,Z6878,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z3886,(R Z7092 u88 88),Z141⟩,⟨(R u90 Z1271 90),(R (R Z5066 u20 20) u78 78),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2347,(R Z5745 u96 96),Z2347,Z2347⟩,⟨Z3086,Z6409,Z3086,Z3086⟩⟩,⟨⟨(R Z377 u40 40),(R Z4327 u96 96),Z7426,(R Z377 u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5211 u20 20) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),Z5857,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3264,Z6596,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z634 15),Z4628,Z7604,(R u15 Z634 15)⟩,⟨Z1931,(R Z5307 u20 20),Z1931,Z1931⟩,⟨(R u49 Z2707 49),Z6050,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,Z6746,Z3517,Z3517⟩⟩,⟨⟨Z960,Z4810,Z7815,Z960⟩,⟨Z2144,(R Z5605 u96 96),Z2144,Z2144⟩,⟨(R Z2907 u88 88),(R Z6240 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3725,(R Z6946 u88 88),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,Z6992,(R u65 Z24 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4853 u96 96),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2180,(R (R Z5655 u93 93) u96 96),Z2180,Z2180⟩,⟨Z2965,Z6292,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),Z4034,Z7129,(R u65 Z232 65)⟩,⟨Z1364,(R Z5121 u78 78),Z1364,Z1364⟩,⟨Z2370,(R Z5802 u102 102),Z2370,Z2370⟩,⟨(R u63 Z3125 63),Z6463,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4436 u102 102),(R Z7506 u88 88),(R u65 Z437 65)⟩,⟨(R Z1786 u36 36),(R (R Z5251 u20 20) u93 93),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2597 49),Z5960,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,Z6662,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),Z4696,Z7664,(R u79 Z743 79)⟩,⟨(R u104 Z2013 104),(R Z5457 u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2764,Z6094,Z2764,Z2764⟩,⟨Z3591,Z6806,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3827,Z7015,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1136,Z4880,Z1136,Z1136⟩,⟨(R Z2240 u108 108),(R Z5690 u93 93),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u90 Z3006 90),Z6336,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4156 u78 78) u102 102),Z7162,(R (R Z295 u78 78) u102 102)⟩,⟨(R u12 Z1404 12),(R (R Z5159 u78 78) u102 102),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2454,Z5821,Z2454,Z2454⟩,⟨(R Z3201 u30 30),Z6540,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4520 u96 96) u102 102),(R Z7538 u88 88),(R (R Z507 u76 76) u78 78)⟩,⟨(R u100 Z1854 100),(R (R Z5278 u20 20) u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2647,Z5996,Z2647,Z2647⟩,⟨Z3397,Z6699,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4759 u78 78) u102 102),Z7745,(R u15 Z762 15)⟩,⟨Z2095,Z5484,Z2095,Z2095⟩,⟨(R u63 Z2826 63),Z6120,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3641,Z6828,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,Z7072,(R u1 Z100 1)⟩,⟨Z1202,Z4898,Z1202,Z1202⟩,⟨Z2319,(R (R Z5731 u96 96) u126 126),Z2319,Z2319⟩,⟨(R u127 Z3057 127),(R Z6371 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4218 u20 20) u102 102),Z7353,(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5178 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),Z5843,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3251 127),Z6571,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4596 u102 102),Z7588,(R u44 (R u12 Z574 12) 44)⟩,⟨Z1897,(R Z5295 u20 20),Z1897,Z1897⟩,⟨(R u100 Z2685 100),Z6024,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3464,Z6727,Z3464,Z3464⟩⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z4781 u20 20),Z7775,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2131,Z5506,Z2131,Z2131⟩,⟨(R Z2880 u40 40),Z6155,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3677,Z6882,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z3980 u78 78),Z7097,(R u100 Z174 100)⟩,⟨(R u90 Z1318 90),(R (R Z5070 u20 20) u78 78),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2352,(R (R Z5749 u96 96) u126 126),Z2352,Z2352⟩,⟨(R u44 Z3091 44),Z6414,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4336 u102 102),Z7445,(R u104 Z386 104)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5216 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),(R Z5862 u126 126),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3268 63),Z6606,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z676,Z4640,Z7620,Z676⟩,⟨Z1941,(R (R Z5311 u20 20) u126 126),Z1941,Z1941⟩,⟨(R u49 Z2718 49),Z6056,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3525,(R Z6779 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z966,(R Z4829 u102 102),Z7841,Z966⟩,⟨(R u44 Z2148 44),(R Z5619 u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u49 Z2926 49),Z6248,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3732,(R Z6951 u88 88),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R Z6958 u88 88),(R u1 Z4 1)⟩,⟨Z1006,Z4836,Z7852,Z1006⟩,⟨Z2153,Z5629,Z2153,Z2153⟩,⟨Z2935,Z6262,Z2935,Z2935⟩⟩,⟨⟨(R u100 Z186 100),Z4000,Z7104,(R u100 Z186 100)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5093 u78 78) u102 102),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2359,(R Z5790 u102 102),Z2359,Z2359⟩,⟨Z3108,Z6434,Z3108,Z3108⟩⟩,⟨⟨Z406,Z4352,Z7483,Z406⟩,⟨(R Z1733 u36 36),(R (R Z5235 u20 20) u93 93),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z5872 u126 126),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u63 Z3273 63),Z6618,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4656,Z7631,(R Z695 u30 30)⟩,⟨(R Z1946 u40 40),Z5439,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2733 113),Z6067,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3553,Z6792,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,Z6999,(R u65 Z29 65)⟩,⟨(R Z1075 u93 93),(R (R Z4858 u96 96) u126 126),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2185 u108 108),(R (R Z5661 u93 93) u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2977,Z6302,Z2977,Z2977⟩⟩,⟨⟨Z244,Z4044,Z7136,Z244⟩,⟨Z1381,(R (R (R Z5139 u78 78) u96 96) u102 102),Z1381,Z1381⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z5808 u102 102),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3140 63),Z6483,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4464,(R Z7522 u88 88),(R u65 Z449 65)⟩,⟨(R u100 Z1796 100),(R (R (R Z5257 u20 20) u93 93) u126 126),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2610 49),(R Z5974 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,Z6668,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),Z4712,Z7683,(R u79 Z749 79)⟩,⟨(R u104 Z2064 104),(R (R Z5463 u96 96) u126 126),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2778 u22 22),Z6100,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3615,Z6814,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,Z7032,(R u65 Z62 65)⟩,⟨Z1154,Z4885,Z1154,Z1154⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z5717 u96 96) u102 102),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u63 Z3024 63),(R Z6350 u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4172 u78 78),Z7171,(R u15 Z309 15)⟩,⟨Z1429,(R (R (R Z5164 u78 78) u102 102) u126 126),Z1429,Z1429⟩,⟨(R u49 Z2509 49),Z5830,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),Z6556,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4540 u96 96),(R Z7553 u88 88),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5283 u20 20) u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6007,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3432,Z6706,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4767 u78 78) u126 126),Z7757,(R u15 Z767 15)⟩,⟨Z2108,Z5491,Z2108,Z2108⟩,⟨(R u127 Z2846 127),Z6132,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3649,Z6845,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3879,Z7081,(R u65 Z117 65)⟩,⟨Z1247,(R Z4903 u126 126),Z1247,Z1247⟩,⟨Z2330,(R Z5736 u96 96),Z2330,Z2330⟩,⟨Z3071,(R Z6387 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z359,(R Z4242 u20 20),(R Z7401 u88 88),Z359⟩,⟨Z1624,(R Z5187 u78 78),Z1624,Z1624⟩,⟨(R u113 Z2534 113),(R Z5849 u126 126),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),Z6586,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4610 u102 102),Z7595,(R u44 (R u12 Z585 12) 44)⟩,⟨(R Z1918 u102 102),(R Z5300 u20 20),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u100 Z2690 100),Z6031,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3491,(R Z6734 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z4802 u96 96),Z7795,(R (R Z940 u17 17) u20 20)⟩,⟨(R u44 Z2137 44),(R Z5591 u93 93),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2885 u40 40),Z6162,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3688,Z6893,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3746,Z6972,(R u1 Z12 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4845 u93 93),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2167,(R Z5637 u126 126),Z2167,Z2167⟩,⟨(R u113 Z2947 113),Z6278,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4014 u102 102),Z7110,(R u1 Z201 1)⟩,⟨Z1341,(R Z5098 u78 78),Z1341,Z1341⟩,⟨Z2363,(R Z5794 u102 102),Z2363,Z2363⟩,⟨(R Z3118 u108 108),Z6444,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4359,(R Z7497 u88 88),(R u1 Z415 1)⟩,⟨Z1737,(R Z5240 u20 20),Z1737,Z1737⟩,⟨(R u113 Z2572 113),Z5943,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3298 127),Z6623,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4668,Z7646,(R u15 Z728 15)⟩,⟨(R Z1998 u40 40),(R (R Z5445 u93 93) u102 102),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2744 113),Z6080,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,(R Z6797 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,Z7006,(R u65 Z34 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z4871 u102 102),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u44 Z2191 44),(R (R Z5676 u93 93) u102 102),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z2989 u26 26),Z6314,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z256,(R Z4130 u78 78),Z7144,Z256⟩,⟨Z1389,(R (R Z5143 u78 78) u96 96),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5812 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3182,Z6491,Z3182,Z3182⟩⟩,⟨⟨Z459,(R (R Z4478 u93 93) u102 102),(R Z7528 u88 88),Z459⟩,⟨(R u100 Z1800 100),(R (R Z5262 u20 20) u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2624 113),Z5980,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3373,Z6690,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z754 79),Z4724,Z7733,(R u79 Z754 79)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5476 u102 102),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R (R Z2800 u102 102) u126 126),Z6112,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3619,Z6819,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3849,(R Z7054 u88 88),(R u65 Z68 65)⟩,⟨(R Z1176 u88 88),Z4890,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R (R Z5721 u96 96) u102 102),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u63 Z3036 63),(R Z6362 u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4180 u78 78),(R Z7310 u88 88),(R u79 Z328 79)⟩,⟨Z1465,(R Z5170 u78 78),Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R Z5836 u126 126),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),Z6562,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4547 u96 96),(R Z7562 u88 88),(R u79 Z551 79)⟩,⟨Z1875,(R Z5287 u20 20),Z1875,Z1875⟩,⟨Z2678,Z6016,Z2678,Z2678⟩,⟨Z3454,Z6713,Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4773 u20 20) u96 96),Z7765,(R u113 (R u65 Z853 65) 113)⟩,⟨Z2113,Z5495,Z2113,Z2113⟩,⟨(R u127 Z2852 127),Z6138,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3665,Z6860,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R Z7087 u88 88),(R u65 Z128 65)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R (R Z5062 u20 20) u78 78) u96 96),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2343,(R Z5741 u96 96),Z2343,Z2343⟩,⟨(R u44 Z3083 44),(R Z6394 u88 88),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z370,Z4320,Z7422,Z370⟩,⟨(R Z1630 u30 30),(R (R Z5192 u78 78) u126 126),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2538 113),Z5854,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3260 127),Z6591,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4618 u102 102) u126 126),Z7601,(R u15 Z622 15)⟩,⟨Z1923,(R Z5304 u20 20),Z1923,Z1923⟩,⟨Z2695,Z6042,Z2695,Z2695⟩,⟨Z3498,Z6742,Z3498,Z3498⟩⟩,⟨⟨Z950,Z4807,Z7807,Z950⟩,⟨Z2141,(R Z5601 u96 96),Z2141,Z2141⟩,⟨(R u104 Z2897 104),Z6168,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3703,Z6922,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,Z6979,(R u65 Z21 65)⟩,⟨Z1023,(R (R Z4850 u96 96) u102 102),Z1023,Z1023⟩,⟨Z2171,(R Z5651 u126 126),Z2171,Z2171⟩,⟨(R u113 Z2956 113),Z6286,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4024,Z7116,(R u65 Z225 65)⟩,⟨Z1355,(R (R Z5116 u78 78) u96 96),Z1355,Z1355⟩,⟨Z2367,(R Z5799 u102 102),Z2367,Z2367⟩,⟨(R Z3122 u108 108),Z6456,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4364,(R Z7502 u88 88),(R u1 Z426 1)⟩,⟨(R Z1763 u102 102),(R (R Z5246 u20 20) u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2594,Z5956,Z2594,Z2594⟩,⟨Z3320,Z6628,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z739 15),Z4684,Z7651,(R u15 Z739 15)⟩,⟨(R u104 Z2006 104),(R Z5452 u93 93),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2755,Z6090,Z2755,Z2755⟩,⟨Z3579,(R Z6803 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3817,Z7012,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1132,(R (R Z4875 u102 102) u126 126),Z1132,Z1132⟩,⟨(R Z2236 u108 108),(R Z5683 u93 93),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u90 Z2995 90),Z6326,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4148 u78 78) u96 96),Z7151,(R Z272 u22 22)⟩,⟨Z1394,(R (R (R Z5147 u78 78) u96 96) u126 126),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5816 u102 102) u126 126),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3198,Z6536,Z3198,Z3198⟩⟩,⟨⟨(R Z484 u26 26),(R Z4502 u93 93),(R Z7533 u88 88),(R Z484 u26 26)⟩,⟨(R u100 Z1848 100),(R (R Z5266 u20 20) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2635 113),Z5992,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,Z6695,Z3392,Z3392⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z4753 u78 78),Z7740,(R u15 (R u12 Z759 12) 15)⟩,⟨Z2083,(R (R Z5480 u102 102) u126 126),Z2083,Z2083⟩,⟨(R u63 Z2814 63),Z6117,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3635,Z6825,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R Z7068 u88 88),(R u1 Z90 1)⟩,⟨Z1190,Z4894,Z1190,Z1190⟩,⟨Z2300,(R Z5728 u96 96),Z2300,Z2300⟩,⟨(R u127 Z3050 127),(R Z6367 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4194 u20 20),Z7322,(R u79 Z341 79)⟩,⟨(R Z1471 u30 30),(R Z5175 u78 78),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2526 113),Z5840,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),Z6567,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4552 u96 96) u126 126),(R Z7566 u88 88),(R Z562 u76 76)⟩,⟨Z1893,(R (R Z5291 u20 20) u126 126),Z1893,Z1893⟩,⟨Z2682,Z6020,Z2682,Z2682⟩,⟨Z3460,Z6719,Z3460,Z3460⟩⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R Z4778 u20 20),Z7772,(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2122,Z5503,Z2122,Z2122⟩,⟨Z2863,Z6147,Z2863,Z2863⟩,⟨Z3671,Z6879,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3915,(R Z7093 u88 88),(R u12 Z146 12)⟩,⟨(R Z1287 u93 93),(R (R Z5067 u20 20) u78 78),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2348,(R (R Z5746 u96 96) u126 126),Z2348,Z2348⟩,⟨(R u44 Z3087 44),Z6410,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4328 u96 96),Z7431,(R Z378 u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5213 u20 20) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),Z5858,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3265 63),Z6598,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4634,Z7609,(R u79 Z657 79)⟩,⟨Z1932,(R Z5308 u20 20),Z1932,Z1932⟩,⟨(R u49 Z2712 49),Z6052,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3519,Z6747,Z3519,Z3519⟩⟩,⟨⟨Z961,Z4811,Z7816,Z961⟩,⟨Z2145,(R Z5606 u96 96),Z2145,Z2145⟩,⟨Z2912,Z6242,Z2912,Z2912⟩,⟨Z3727,(R Z6947 u88 88),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,Z6993,(R u65 Z25 65)⟩,⟨(R u86 Z1052 86),(R Z4854 u96 96),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2181,(R (R Z5656 u93 93) u96 96),Z2181,Z2181⟩,⟨Z2966,(R Z6294 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z233 65),Z4036,Z7131,(R u65 Z233 65)⟩,⟨Z1366,(R Z5124 u78 78),Z1366,Z1366⟩,⟨Z2375,(R Z5803 u102 102),Z2375,Z2375⟩,⟨(R u63 Z3127 63),Z6471,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4454,(R Z7508 u88 88),(R u65 Z440 65)⟩,⟨(R Z1787 u36 36),(R (R Z5253 u20 20) u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2598 49),Z5966,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,Z6663,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),Z4700,Z7665,(R u79 Z744 79)⟩,⟨Z2029,(R Z5458 u96 96),Z2029,Z2029⟩,⟨Z2767,Z6095,Z2767,Z2767⟩,⟨Z3593,Z6808,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,Z7024,(R u1 Z42 1)⟩,⟨Z1141,Z4881,Z1141,Z1141⟩,⟨Z2241,(R Z5699 u93 93),Z2241,Z2241⟩,⟨(R u90 Z3007 90),Z6338,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z300,(R Z4158 u78 78),Z7167,Z300⟩,⟨(R u12 Z1413 12),(R (R Z5160 u78 78) u102 102),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R Z2478 u40 40),(R Z5822 u126 126),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3202 u30 30),Z6546,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z512,(R Z4522 u96 96),(R Z7542 u88 88),Z512⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5279 u20 20) u102 102),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2652,Z5998,Z2652,Z2652⟩,⟨Z3399,Z6700,Z3399,Z3399⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z4761 u78 78),Z7746,(R u15 (R u12 Z763 12) 15)⟩,⟨Z2096,Z5485,Z2096,Z2096⟩,⟨(R u127 Z2834 127),Z6122,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3642,Z6839,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,Z7073,(R u1 Z102 1)⟩,⟨(R (R Z1204 u20 20) u22 22),Z4899,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2326,(R Z5732 u96 96),Z2326,Z2326⟩,⟨(R u127 Z3061 127),(R Z6372 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,(R (R Z4219 u20 20) u102 102),Z7354,Z349⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5179 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),Z5844,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),Z6572,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4600 u102 102),Z7589,(R u12 Z579 12)⟩,⟨Z1911,(R Z5296 u20 20),Z1911,Z1911⟩,⟨Z2686,Z6026,Z2686,Z2686⟩,⟨Z3465,Z6728,Z3465,Z3465⟩⟩,⟨⟨Z917,(R Z4782 u20 20),Z7784,Z917⟩,⟨Z2133,(R Z5507 u126 126),Z2133,Z2133⟩,⟨Z2881,Z6156,Z2881,Z2881⟩,⟨Z3680,Z6883,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z3982 u20 20),Z7098,(R u100 Z177 100)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5071 u20 20) u78 78),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2353,(R Z5750 u96 96),Z2353,Z2353⟩,⟨Z3093,Z6416,Z3093,Z3093⟩⟩,⟨⟨(R u104 Z392 104),Z4340,Z7450,(R u104 Z392 104)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5218 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),Z5864,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),Z6608,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z689,Z4644,Z7622,Z689⟩,⟨Z1942,(R (R Z5312 u20 20) u126 126),Z1942,Z1942⟩,⟨(R u49 Z2719 49),Z6062,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3536,Z6781,Z3536,Z3536⟩⟩,⟨⟨Z967,Z4831,Z7842,Z967⟩,⟨(R u44 Z2149 44),(R Z5621 u102 102),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u49 Z2927 49),Z6254,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3733,(R Z6953 u88 88),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,Z6961,(R u1 Z5 1)⟩,⟨Z1016,(R Z4837 u126 126),Z1016,Z1016⟩,⟨Z2154,Z5634,Z2154,Z2154⟩,⟨(R u113 Z2940 113),Z6264,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4002 u93 93),Z7106,(R Z188 u76 76)⟩,⟨(R u90 Z1330 90),(R Z5094 u78 78),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2360,(R Z5791 u102 102),Z2360,Z2360⟩,⟨Z3110,Z6436,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z408 1),Z4354,Z7485,(R u1 Z408 1)⟩,⟨(R Z1734 u36 36),(R (R Z5236 u20 20) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2568 113),Z5879,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3274 63),Z6619,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4660,Z7632,(R Z696 u30 30)⟩,⟨(R Z1948 u40 40),Z5440,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2738 113),Z6068,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3555,(R Z6793 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,Z7000,(R u65 Z30 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z4868 u102 102),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R Z2186 u108 108),(R (R (R Z5662 u93 93) u96 96) u126 126),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2986,Z6310,Z2986,Z2986⟩⟩,⟨⟨Z247,(R Z4046 u126 126),Z7141,Z247⟩,⟨Z1382,(R (R Z5140 u78 78) u96 96),Z1382,Z1382⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z5809 u102 102),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3162 127),Z6484,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4468 u126 126),(R Z7523 u88 88),(R u65 Z450 65)⟩,⟨(R u100 Z1797 100),(R (R (R Z5259 u20 20) u96 96) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2621 113),(R Z5975 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,Z6670,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),Z4716,Z7684,(R u79 Z751 79)⟩,⟨(R u104 Z2065 104),(R Z5473 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2779 u22 22),Z6106,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3616,Z6815,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3842,Z7034,(R u65 Z63 65)⟩,⟨Z1167,Z4886,Z1167,Z1167⟩,⟨(R u44 (R u12 Z2252 12) 44),(R (R Z5718 u96 96) u102 102),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u63 Z3025 63),(R Z6354 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4174 u78 78),Z7172,(R u15 Z315 15)⟩,⟨(R u90 Z1435 90),(R Z5165 u78 78),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2510 49),Z5833,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),Z6558,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4542 u96 96),(R Z7554 u88 88),(R u15 Z525 15)⟩,⟨Z1871,(R (R (R Z5284 u20 20) u102 102) u126 126),Z1871,Z1871⟩,⟨(R (R Z2671 u20 20) u36 36),Z6008,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3434,Z6707,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z768 15),(R Z4769 u20 20),Z7758,(R u15 Z768 15)⟩,⟨Z2109,Z5492,Z2109,Z2109⟩,⟨(R u127 Z2847 127),Z6134,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3651,Z6846,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R Z7083 u88 88),(R u65 Z118 65)⟩,⟨Z1248,(R (R Z5058 u20 20) u78 78),Z1248,Z1248⟩,⟨Z2338,(R (R Z5737 u96 96) u126 126),Z2338,Z2338⟩,⟨Z3073,(R Z6388 u88 88),Z3073,Z3073⟩⟩,⟨⟨Z364,(R Z4246 u20 20),(R Z7402 u88 88),Z364⟩,⟨(R Z1627 u30 30),(R Z5188 u78 78),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2535 113),Z5850,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3257 127),Z6587,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u12 Z586 12),(R Z4612 u102 102),Z7596,(R u12 Z586 12)⟩,⟨(R Z1919 u102 102),(R Z5301 u20 20),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2691,Z6032,Z2691,Z2691⟩,⟨Z3493,Z6735,Z3493,Z3493⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z4804 u102 102),Z7796,(R (R Z941 u17 17) u20 20)⟩,⟨(R u44 Z2138 44),(R Z5593 u93 93),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u104 Z2888 104),Z6163,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3697,Z6898,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3756,Z6974,(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1020 u82 82),(R Z4846 u93 93),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2168,Z5647,Z2168,Z2168⟩,⟨(R u113 Z2952 113),Z6280,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4016 u102 102),Z7112,(R u1 Z211 1)⟩,⟨Z1343,(R Z5099 u78 78),Z1343,Z1343⟩,⟨Z2364,(R Z5796 u102 102),Z2364,Z2364⟩,⟨Z3119,Z6446,Z3119,Z3119⟩⟩,⟨⟨(R u1 Z420 1),Z4360,(R Z7498 u88 88),(R u1 Z420 1)⟩,⟨(R u100 Z1752 100),(R Z5243 u20 20),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2573 113),Z5950,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R (R Z3316 u96 96) u126 126),Z6624,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4672 u126 126),Z7648,(R u15 Z730 15)⟩,⟨(R Z2001 u40 40),(R Z5447 u93 93),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2745 113),Z6087,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3574,(R Z6798 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7007,Z35⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4872 u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u44 Z2192 44),(R (R Z5677 u93 93) u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z2990 u26 26),Z6316,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z262,(R Z4140 u78 78),Z7148,Z262⟩,⟨Z1390,(R (R Z5144 u78 78) u96 96),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5813 u102 102) u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3185,Z6492,Z3185,Z3185⟩⟩,⟨⟨(R u12 Z460 12),(R Z4488 u93 93),(R Z7529 u88 88),(R u12 Z460 12)⟩,⟨Z1817,(R (R Z5263 u20 20) u96 96),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z5982,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,Z6691,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z755 79),(R Z4726 u126 126),Z7737,(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5477 u102 102),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2806,(R Z6114 u88 88),Z2806,Z2806⟩,⟨Z3620,Z6820,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,Z7058,(R u65 Z70 65)⟩,⟨(R Z1177 u88 88),Z4891,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z5722 u96 96) u102 102),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u63 Z3037 63),(R Z6363 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4184 u78 78),(R Z7311 u88 88),(R u79 Z331 79)⟩,⟨(R Z1468 u30 30),(R (R Z5171 u78 78) u126 126),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2518 49),(R Z5837 u126 126),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3242 63),Z6563,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4548 u96 96),(R Z7563 u88 88),(R u79 Z555 79)⟩,⟨Z1879,(R Z5288 u20 20),Z1879,Z1879⟩,⟨(R u100 Z2679 100),Z6017,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3455,Z6716,Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4775 u20 20) u102 102),Z7766,(R u113 (R u65 Z856 65) 113)⟩,⟨Z2115,Z5496,Z2115,Z2115⟩,⟨Z2855,Z6139,Z2855,Z2855⟩,⟨Z3666,Z6861,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R Z7089 u88 88),(R u65 Z130 65)⟩,⟨(R u90 Z1264 90),(R (R (R Z5064 u20 20) u78 78) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2344,(R (R Z5742 u96 96) u126 126),Z2344,Z2344⟩,⟨Z3084,(R Z6398 u88 88),Z3084,Z3084⟩⟩,⟨⟨(R Z375 u40 40),(R Z4322 u93 93),Z7424,(R Z375 u40 40)⟩,⟨Z1631,(R Z5209 u20 20),Z1631,Z1631⟩,⟨(R u113 Z2540 113),Z5855,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3261 127),Z6594,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4620 u102 102) u126 126),Z7602,(R u15 Z630 15)⟩,⟨Z1929,(R Z5305 u20 20),Z1929,Z1929⟩,⟨Z2700,(R Z6046 u88 88),Z2700,Z2700⟩,⟨Z3500,Z6744,Z3500,Z3500⟩⟩,⟨⟨Z951,Z4808,Z7812,Z951⟩,⟨Z2142,(R Z5603 u96 96),Z2142,Z2142⟩,⟨(R u104 Z2899 104),Z6234,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3704,Z6936,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z6980,(R u65 Z22 65)⟩,⟨Z1037,(R Z4851 u96 96),Z1037,Z1037⟩,⟨Z2172,(R Z5652 u126 126),Z2172,Z2172⟩,⟨(R u113 Z2958 113),Z6288,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4028,Z7117,(R u65 Z226 65)⟩,⟨Z1356,(R (R Z5118 u78 78) u102 102),Z1356,Z1356⟩,⟨Z2368,(R Z5800 u102 102),Z2368,Z2368⟩,⟨(R Z3123 u108 108),Z6458,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z429,(R Z4366 u126 126),(R Z7503 u88 88),Z429⟩,⟨Z1765,(R (R (R Z5247 u20 20) u93 93) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2595 49),Z5958,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3321,Z6659,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z741 15),Z4688,Z7658,(R u15 Z741 15)⟩,⟨(R u104 Z2007 104),(R (R Z5453 u93 93) u126 126),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2756,Z6091,Z2756,Z2756⟩,⟨Z3585,(R Z6804 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,Z7013,(R u1 Z39 1)⟩,⟨Z1133,Z4876,Z1133,Z1133⟩,⟨(R Z2237 u108 108),(R Z5685 u93 93),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u90 Z3001 90),Z6328,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4154 u78 78) u102 102),Z7159,(R u86 Z276 86)⟩,⟨(R u12 Z1400 12),(R (R Z5157 u78 78) u102 102),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5818,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3199 u30 30),Z6538,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4518 u96 96) u102 102),(R Z7535 u88 88),(R u90 Z495 90)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R (R Z5267 u20 20) u96 96) u126 126),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2636 113),Z5994,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3393,Z6696,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z760 15),(R Z4755 u78 78),Z7742,(R u15 Z760 15)⟩,⟨Z2086,Z5481,Z2086,Z2086⟩,⟨(R u63 Z2815 63),Z6118,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3637,Z6826,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,Z7069,(R u1 Z91 1)⟩,⟨Z1191,Z4895,Z1191,Z1191⟩,⟨Z2317,(R Z5729 u96 96),Z2317,Z2317⟩,⟨(R u127 Z3051 127),(R Z6368 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4202 u20 20),Z7331,(R u79 Z343 79)⟩,⟨Z1553,(R Z5176 u78 78),Z1553,Z1553⟩,⟨(R u113 Z2527 113),Z5841,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),Z6568,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4592 u102 102),Z7568,(R u12 Z567 12)⟩,⟨Z1894,(R Z5292 u20 20),Z1894,Z1894⟩,⟨(R u100 Z2683 100),Z6022,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3462,Z6721,Z3462,Z3462⟩⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z4779 u20 20),Z7773,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2125,Z5504,Z2125,Z2125⟩,⟨Z2870,Z6148,Z2870,Z2870⟩,⟨Z3672,Z6880,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3931 u96 96),(R Z7094 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5068 u20 20) u78 78),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2350,(R Z5747 u96 96),Z2350,Z2350⟩,⟨(R u44 Z3088 44),Z6411,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4334 u102 102),Z7432,(R Z379 u40 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5214 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),(R Z5859 u126 126),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3266 63),Z6599,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4636,Z7611,(R u79 Z659 79)⟩,⟨Z1933,(R (R Z5309 u20 20) u126 126),Z1933,Z1933⟩,⟨(R u49 Z2713 49),Z6054,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3522,Z6767,Z3522,Z3522⟩⟩,⟨⟨Z964,(R Z4812 u126 126),Z7817,Z964⟩,⟨Z2146,(R (R Z5607 u96 96) u126 126),Z2146,Z2146⟩,⟨(R u49 Z2920 49),Z6244,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3729,(R Z6949 u88 88),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,Z6995,(R u65 Z26 65)⟩,⟨(R u86 Z1053 86),(R Z4855 u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2182,(R (R Z5658 u93 93) u96 96),Z2182,Z2182⟩,⟨Z2968,(R Z6295 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z237 65),Z4038,Z7133,(R u65 Z237 65)⟩,⟨Z1369,(R Z5125 u78 78),Z1369,Z1369⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z5804 u102 102),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3128 63),Z6478,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4456,(R Z7509 u88 88),(R u65 Z441 65)⟩,⟨(R Z1788 u36 36),(R (R Z5254 u20 20) u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2606 49),Z5968,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3326,Z6664,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z745 79),Z4704,Z7676,(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5460 u96 96),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2775 u22 22),Z6096,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3595,Z6809,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3830,Z7025,(R u18 (R u1 Z43 1) 18)⟩,⟨Z1142,(R Z4882 u126 126),Z1142,Z1142⟩,⟨(R u44 Z2243 44),(R Z5700 u93 93),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u90 Z3011 90),Z6342,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4160 u78 78),Z7168,(R u15 Z302 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5161 u78 78) u102 102),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u104 Z2494 104),Z5824,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R Z3203 u30 30),Z6547,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4524 u96 96),(R Z7543 u88 88),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5280 u20 20) u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2658,Z5999,Z2658,Z2658⟩,⟨Z3403,Z6702,Z3403,Z3403⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z4764 u78 78),Z7747,(R u15 (R u12 Z764 12) 15)⟩,⟨Z2104,Z5486,Z2104,Z2104⟩,⟨(R u127 Z2837 127),Z6123,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3644,Z6840,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,Z7078,(R u1 Z104 1)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z4900 u126 126),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2327,(R Z5733 u96 96),Z2327,Z2327⟩,⟨(R u127 Z3062 127),(R Z6378 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,(R Z4227 u20 20),Z7359,Z353⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5182 u78 78) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z5845,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),Z6578,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4604 u102 102),Z7591,(R u44 (R u12 Z580 12) 44)⟩,⟨Z1912,(R (R Z5297 u20 20) u126 126),Z1912,Z1912⟩,⟨(R u100 Z2687 100),Z6027,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3467,Z6729,Z3467,Z3467⟩⟩,⟨⟨Z937,(R (R Z4783 u20 20) u126 126),Z7791,Z937⟩,⟨Z2134,(R Z5508 u126 126),Z2134,Z2134⟩,⟨(R Z2882 u40 40),Z6158,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3682,(R Z6887 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z179,Z3990,Z7099,Z179⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R (R Z5072 u20 20) u78 78) u126 126),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2356,(R (R Z5751 u96 96) u126 126),Z2356,Z2356⟩,⟨Z3099,Z6418,Z3099,Z3099⟩⟩,⟨⟨(R u104 Z394 104),Z4344,Z7451,(R u104 Z394 104)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5219 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z5865 u126 126),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u63 Z3270 63),Z6614,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4646 u126 126),Z7627,(R Z692 u30 30)⟩,⟨Z1943,(R Z5432 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2727 113),Z6063,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3543,Z6783,Z3543,Z3543⟩⟩,⟨⟨Z969,Z4832,Z7849,Z969⟩,⟨(R u44 Z2150 44),(R Z5622 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u49 Z2929 49),Z6256,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3735,(R Z6955 u88 88),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3742,Z6968,(R u1 Z8 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4838 u93 93) u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2155,Z5635,Z2155,Z2155⟩,⟨(R u113 Z2943 113),Z6270,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z194,(R Z4006 u96 96),Z7108,Z194⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5095 u78 78),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2361,(R Z5792 u102 102),Z2361,Z2361⟩,⟨Z3112,Z6438,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z411 1),Z4356,(R Z7491 u88 88),(R u1 Z411 1)⟩,⟨(R Z1735 u36 36),(R (R Z5238 u20 20) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2569 113),Z5891,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3295 127),Z6620,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4662,Z7643,(R Z697 u30 30)⟩,⟨(R Z1950 u40 40),Z5441,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2739 113),Z6070,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3559,(R Z6794 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,Z7001,(R u65 Z31 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z4869 u102 102),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R Z2188 u108 108),(R (R Z5673 u93 93) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z2987 u26 26),Z6311,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z249,(R Z4048 u126 126),Z7142,Z249⟩,⟨Z1387,(R (R Z5141 u78 78) u96 96),Z1387,Z1387⟩,⟨Z2401,(R (R Z5810 u102 102) u126 126),Z2401,Z2401⟩,⟨(R u127 Z3164 127),Z6486,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4470 u93 93) u96 96),(R Z7525 u88 88),(R u65 Z452 65)⟩,⟨(R u100 Z1798 100),(R (R Z5260 u20 20) u96 96),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2622 113),(R Z5976 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,Z6671,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z752 79),(R Z4718 u126 126),Z7685,(R u79 Z752 79)⟩,⟨(R u104 Z2066 104),(R Z5474 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u86 Z2783 86),Z6108,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3617,Z6816,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,Z7035,(R u65 Z65 65)⟩,⟨Z1168,Z4887,Z1168,Z1168⟩,⟨(R u44 Z2254 44),(R (R Z5719 u96 96) u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3030 63),(R Z6355 u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4176 u78 78),Z7297,(R u15 Z318 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5168 u78 78),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2511 49),(R Z5834 u126 126),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),Z6559,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4543 u96 96),(R Z7556 u88 88),(R u15 Z531 15)⟩,⟨Z1873,(R Z5285 u20 20),Z1873,Z1873⟩,⟨(R (R Z2672 u20 20) u36 36),Z6014,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3451,Z6710,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z793 79),(R Z4771 u20 20),Z7763,(R u79 Z793 79)⟩,⟨Z2110,(R Z5493 u126 126),Z2110,Z2110⟩,⟨(R u127 Z2849 127),Z6135,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3661,Z6847,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R Z7085 u88 88),(R u65 Z126 65)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z5060 u20 20) u78 78),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2339,(R Z5739 u96 96),Z2339,Z2339⟩,⟨(R u44 Z3074 44),(R Z6390 u88 88),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z365,(R (R Z4250 u20 20) u126 126),Z7413,Z365⟩,⟨(R Z1628 u30 30),(R (R Z5189 u78 78) u126 126),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2536 113),(R Z5851 u126 126),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3258 127),Z6588,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z618,(R Z4615 u102 102),Z7597,Z618⟩,⟨(R Z1920 u102 102),(R (R Z5302 u20 20) u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u100 Z2692 100),Z6038,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3495,Z6736,Z3495,Z3495⟩⟩,⟨⟨Z948,Z4805,Z7805,Z948⟩,⟨(R u44 Z2139 44),(R Z5596 u93 93),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u104 Z2891 104),Z6164,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3699,Z6899,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,Z6976,(R u65 Z19 65)⟩,⟨(R Z1021 u88 88),(R Z4847 u93 93),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2169,Z5648,Z2169,Z2169⟩,⟨(R u113 Z2953 113),Z6282,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4018,Z7114,(R u1 Z213 1)⟩,⟨Z1344,(R Z5100 u78 78),Z1344,Z1344⟩,⟨Z2365,(R Z5797 u102 102),Z2365,Z2365⟩,⟨(R Z3120 u108 108),Z6454,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z421 1),Z4362,(R Z7499 u88 88),(R u1 Z421 1)⟩,⟨(R u100 Z1753 100),(R Z5244 u20 20),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2575 113),Z5954,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,Z6626,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),Z4676,Z7649,(R u15 Z732 15)⟩,⟨(R Z2002 u40 40),(R Z5450 u93 93),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2750,Z6088,Z2750,Z2750⟩,⟨Z3575,(R Z6800 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,Z7008,(R u1 Z36 1)⟩,⟨Z1129,(R Z4873 u102 102),Z1129,Z1129⟩,⟨Z2229,(R (R Z5678 u93 93) u102 102),Z2229,Z2229⟩,⟨(R Z2991 u26 26),Z6318,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4142 u78 78) u93 93),Z7149,(R Z268 u22 22)⟩,⟨Z1392,(R (R Z5145 u78 78) u96 96),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5814 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3188,Z6534,Z3188,Z3188⟩⟩,⟨⟨(R u12 Z470 12),(R Z4498 u93 93),(R Z7530 u88 88),(R u12 Z470 12)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5264 u20 20) u96 96),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2633 113),Z5990,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,Z6692,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),(R Z4732 u126 126),Z7738,(R u79 Z757 79)⟩,⟨(R u104 Z2076 104),(R Z5478 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z2808 63),(R Z6115 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3632,Z6821,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3860,Z7065,(R Z87 u82 82)⟩,⟨(R Z1179 u88 88),Z4892,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z5723 u96 96) u102 102),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3045 127),(R Z6364 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4186 u78 78) u126 126),(R Z7314 u88 88),(R u79 Z334 79)⟩,⟨(R Z1469 u30 30),(R Z5173 u78 78),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5838,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3244 63),Z6564,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4550 u96 96) u126 126),(R Z7564 u88 88),(R u79 Z556 79)⟩,⟨Z1885,(R Z5289 u20 20),Z1885,Z1885⟩,⟨Z2680,Z6018,Z2680,Z2680⟩,⟨Z3456,(R Z6717 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4776 u20 20),Z7767,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2116,Z5497,Z2116,Z2116⟩,⟨Z2859,Z6140,Z2859,Z2859⟩,⟨Z3668,Z6871,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z139,Z3885,(R Z7091 u88 88),Z139⟩,⟨(R u90 Z1265 90),(R (R Z5065 u20 20) u78 78),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2345,(R Z5744 u96 96),Z2345,Z2345⟩,⟨(R u44 Z3085 44),(R Z6399 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4326 u96 96),Z7425,(R Z376 u40 40)⟩,⟨Z1659,(R (R Z5210 u20 20) u93 93),Z1659,Z1659⟩,⟨Z2541,(R Z5856 u126 126),Z2541,Z2541⟩,⟨(R u127 Z3263 127),Z6595,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4624,Z7603,(R u15 Z632 15)⟩,⟨Z1930,(R (R Z5306 u20 20) u126 126),Z1930,Z1930⟩,⟨(R u49 Z2706 49),(R Z6047 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,Z6745,Z3505,Z3505⟩⟩,⟨⟨Z952,Z4809,Z7813,Z952⟩,⟨Z2143,(R Z5604 u96 96),Z2143,Z2143⟩,⟨(R u104 Z2902 104),(R Z6238 u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3706,Z6943,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z6981,(R u65 Z23 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4852 u96 96),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2179,(R (R (R Z5654 u93 93) u96 96) u102 102),Z2179,Z2179⟩,⟨Z2961,Z6290,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z227 65),Z4032,Z7128,(R u65 Z227 65)⟩,⟨Z1361,(R Z5120 u78 78),Z1361,Z1361⟩,⟨Z2369,(R (R Z5801 u102 102) u126 126),Z2369,Z2369⟩,⟨Z3124,Z6460,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),(R Z4428 u96 96),(R Z7504 u88 88),(R u65 Z434 65)⟩,⟨Z1783,(R (R (R Z5249 u20 20) u93 93) u102 102),Z1783,Z1783⟩,⟨(R u49 Z2596 49),Z5959,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3323,Z6660,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z742 79),(R Z4692 u126 126),Z7663,(R u79 Z742 79)⟩,⟨(R u104 Z2009 104),(R (R Z5455 u96 96) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2761,Z6092,Z2761,Z2761⟩,⟨Z3589,(R Z6805 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,Z7014,(R u1 Z40 1)⟩,⟨Z1135,Z4879,Z1135,Z1135⟩,⟨(R Z2238 u108 108),(R Z5689 u93 93),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3005,Z6334,Z3005,Z3005⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4155 u78 78) u102 102),Z7160,(R u86 Z285 86)⟩,⟨Z1401,(R (R Z5158 u78 78) u102 102),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5819,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3200 u30 30),Z6539,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4519 u96 96) u102 102),(R Z7537 u88 88),(R u90 Z505 90)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5277 u20 20) u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2645,Z5995,Z2645,Z2645⟩,⟨Z3395,Z6698,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4757 u78 78) u96 96),Z7744,(R u15 Z761 15)⟩,⟨Z2093,Z5483,Z2093,Z2093⟩,⟨(R u63 Z2824 63),Z6119,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3639,Z6827,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,Z7070,(R u1 Z92 1)⟩,⟨Z1192,(R Z4897 u126 126),Z1192,Z1192⟩,⟨Z2318,(R Z5730 u96 96),Z2318,Z2318⟩,⟨(R u127 Z3056 127),(R Z6370 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4210 u20 20) u96 96),Z7333,(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5177 u78 78) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),(R Z5842 u126 126),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),Z6570,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4594 u102 102),Z7577,(R u44 (R u12 Z569 12) 44)⟩,⟨Z1896,(R Z5294 u20 20),Z1896,Z1896⟩,⟨Z2684,Z6023,Z2684,Z2684⟩,⟨Z3463,Z6723,Z3463,Z3463⟩⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R Z4780 u20 20),Z7774,(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z2130,(R Z5505 u126 126),Z2130,Z2130⟩,⟨Z2872,Z6154,Z2872,Z2872⟩,⟨Z3675,Z6881,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z173,(R Z3978 u78 78),Z7095,Z173⟩,⟨(R u90 Z1317 90),(R (R Z5069 u20 20) u78 78),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2351,(R Z5748 u96 96),Z2351,Z2351⟩,⟨(R u44 Z3090 44),Z6412,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4335 u102 102),Z7444,(R u104 Z383 104)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5215 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z5860,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3267 63),Z6600,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z4638,Z7619,(R (R Z669 u78 78) u93 93)⟩,⟨Z1934,(R Z5310 u20 20),Z1934,Z1934⟩,⟨(R u49 Z2717 49),Z6055,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3524,Z6769,Z3524,Z3524⟩⟩,⟨⟨Z965,(R Z4827 u96 96),Z7839,Z965⟩,⟨(R u44 Z2147 44),(R Z5618 u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u49 Z2921 49),Z6246,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3730,(R Z6950 u88 88),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,Z6997,(R u65 Z27 65)⟩,⟨(R u86 Z1059 86),(R Z4856 u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2183 u108 108),(R (R Z5659 u93 93) u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2971,Z6298,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z238 65),Z4040,Z7134,(R u65 Z238 65)⟩,⟨Z1375,(R (R (R Z5127 u78 78) u93 93) u96 96),Z1375,Z1375⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z5805 u102 102),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3136 63),Z6479,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4458,(R Z7510 u88 88),(R u65 Z446 65)⟩,⟨(R Z1789 u36 36),(R (R Z5255 u20 20) u93 93),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2607 49),Z5970,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3327,Z6666,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z747 79),(R Z4708 u126 126),Z7677,(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5461 u96 96),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z2776 u22 22),Z6098,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3613,Z6810,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,Z7026,(R u1 Z44 1)⟩,⟨Z1151,Z4883,Z1151,Z1151⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5705 u93 93),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R Z3012 u126 126),Z6346,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4164 u78 78),Z7169,(R u15 Z305 15)⟩,⟨(R u90 Z1422 90),(R (R Z5162 u78 78) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u104 Z2495 104),Z5826,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3232 63),Z6548,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4536 u96 96),(R Z7544 u88 88),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u100 Z1860 100),(R (R Z5281 u20 20) u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2668 u36 36),Z6000,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3417,Z6703,Z3417,Z3417⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z4765 u78 78),Z7755,(R u15 (R u12 Z765 12) 15)⟩,⟨Z2105,(R Z5487 u126 126),Z2105,Z2105⟩,⟨(R u127 Z2840 127),Z6130,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3645,Z6842,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3877,Z7079,(R u65 Z115 65)⟩,⟨(R (R Z1208 u20 20) u22 22),Z4901,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2328,(R Z5734 u96 96),Z2328,Z2328⟩,⟨(R u127 Z3063 127),(R Z6380 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z354,(R Z4232 u20 20),Z7360,Z354⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5183 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),Z5847,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),Z6579,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z4606 u102 102),Z7593,(R u44 (R u12 Z581 12) 44)⟩,⟨Z1913,(R Z5298 u20 20),Z1913,Z1913⟩,⟨Z2688,Z6028,Z2688,Z2688⟩,⟨Z3488,Z6730,Z3488,Z3488⟩⟩,⟨⟨(R (R Z938 u17 17) u20 20),Z4800,Z7792,(R (R Z938 u17 17) u20 20)⟩,⟨Z2135,(R (R Z5587 u93 93) u96 96),Z2135,Z2135⟩,⟨(R Z2883 u40 40),Z6159,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3684,Z6889,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3992,Z7101,(R u100 Z180 100)⟩,⟨(R u90 Z1324 90),(R (R Z5090 u78 78) u93 93),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2357,(R (R Z5752 u96 96) u126 126),Z2357,Z2357⟩,⟨Z3101,Z6420,Z3101,Z3101⟩⟩,⟨⟨(R u104 Z397 104),Z4346,Z7452,(R u104 Z397 104)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5220 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),Z5869,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3271 63),Z6615,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z693,(R Z4648 u126 126),Z7629,Z693⟩,⟨Z1944,(R Z5434 u102 102),Z1944,Z1944⟩,⟨(R u113 Z2731 113),Z6064,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3546,Z6785,Z3546,Z3546⟩⟩,⟨⟨Z1004,Z4834,Z7850,Z1004⟩,⟨(R u44 Z2151 44),(R Z5623 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u49 Z2930 49),Z6258,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3737,(R Z6956 u88 88),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35666 ok35666)
