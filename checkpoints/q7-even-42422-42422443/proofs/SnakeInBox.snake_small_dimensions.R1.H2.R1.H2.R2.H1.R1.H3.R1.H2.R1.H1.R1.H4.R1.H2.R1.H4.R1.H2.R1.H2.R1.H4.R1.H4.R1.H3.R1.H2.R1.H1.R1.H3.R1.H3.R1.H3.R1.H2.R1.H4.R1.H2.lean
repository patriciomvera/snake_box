import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s19690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136351925076026) (lf 57349) (lf 57349)) (node (lf 9076653869361651925158) (lf 7453331363877431509012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 106390194929471084095471648) (lf 3490079)) (node (node (lf 14161207443) (lf 9150539929242110165056) (lf 14161207443) (lf 14161207443)) (node (lf 869299194305118368) (lf 990895278289027120) (lf 869299194305118368) (lf 869299194305118368)) (lf 7181262891) (lf 3359067)) (node (node (lf 8117414157133615939732) (lf 860280998456541222) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 59929625468941) (lf 8707800060372300988486) (lf 59929625468941) (lf 59929625468941)) (lf 1990867) (lf 12886237248)) (node (node (lf 10994736881380117200906) (lf 1062957277017636932) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 65426781003847) (lf 139105067180253) (lf 12482723864))) (node (node (node (lf 4765048839) (lf 16107044940) (lf 4765048839) (lf 4765048839)) (node (lf 16711688377) (lf 7674728330355460833316) (lf 16711688377) (lf 16711688377)) (lf 1892547) (lf 3211569)) (node (node (lf 116558702747794) (lf 9298239996915272777818) (lf 116558702747794) (lf 116558702747794)) (node (lf 97926681115943859833552900) (lf 1062963868517138480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13429788193594314358860) (lf 3482023)) (node (node (lf 1564815) (lf 860290894329774122) (lf 1564815) (lf 1564815)) (lf 1712209) (lf 8121147479) (lf 16644333688)) (node (node (lf 91277957943850287122169894) (lf 1062977068226936936) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 104576584825608357357961242) (lf 2105591) (lf 102265050841116))) (node (node (node (lf 1206980094170578948) (lf 16107044960) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9224227824150620029082) (lf 6936804525309719674918) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1908965) (lf 3277117)) (node (node (lf 1269787) (lf 1044940126306500620) (lf 1269787) (lf 1269787)) (node (lf 180326886932550) (lf 7748515317645549535288) (lf 180326886932550) (lf 180326886932550)) (lf 16040943823) (lf 3441023)) (node (node (lf 1351843) (lf 120959097602096) (lf 1351843) (lf 1351843)) (lf 102158438020455122562727954) (lf 16712130793) (lf 1116999922454822970)) (node (node (lf 12550856883) (lf 8117396131735627300876) (lf 12550856883) (lf 12550856883)) (lf 68725718605909) (lf 8658034801) (lf 85768350040092))) (node (node (node (lf 13892968591) (lf 9297996782744185028662) (lf 13892968591) (lf 13892968591)) (node (lf 1135012671898730652) (lf 7453331375972059414570) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16577781959) (lf 3162443)) (node (node (lf 51129237020685) (lf 1044940126843371540) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535388921869) (lf 8560172059089269456956) (lf 44535388921869) (lf 44535388921869)) (lf 111225898279995991730552880) (lf 878304192388087836)) (node (node (lf 12282355879) (lf 936853738202202168) (lf 12282355879) (lf 12282355879)) (lf 1531274456545771540) (lf 16980598971) (lf 1135024766928781398)) (node (node (lf 1515685) (lf 8707854071681992327180) (lf 1515685) (lf 1515685)) (lf 139103053717661) (lf 3293443) (lf 102266795671606)))) (node (node (node (node (lf 1335435) (lf 116561118134336) (lf 1335435) (lf 1335435)) (node (lf 1515577) (lf 8117459186528457113620) (lf 1515577) (lf 1515577)) (lf 942181) (lf 3260709)) (node (node (lf 7748434236364146507923) (lf 113256140750924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1153027620231119008) (lf 990899676335603760) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 15906726059) (lf 3408225)) (node (node (lf 221207) (lf 860290894061338662) (lf 221207) (lf 221207)) (node (lf 100949364644900102929465414) (lf 8707800062571324244042) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2040051) (lf 1597516)) (node (node (lf 837765199679471754) (lf 990900782491205702) (lf 837765199679471754) (lf 837765199679471754)) (lf 14430134471) (lf 141304224653533) (lf 14227767320))) (node (node (node (lf 5033517067) (lf 131955220676686) (lf 5033517067) (lf 5033517067)) (node (lf 33539064487979) (lf 7674737337554715590692) (lf 33539064487979) (lf 33539064487979)) (lf 1925283) (lf 3227955)) (node (node (lf 3691192343) (lf 860277698176778252) (lf 3691192343) (lf 3691192343)) (node (lf 1630279) (lf 7231970451485188653106) (lf 1630279) (lf 1630279)) (lf 131957302051044) (lf 3375481)) (node (node (lf 4362346525) (lf 990896932791222314) (lf 4362346525) (lf 4362346525)) (lf 7583965263) (lf 16712130743) (lf 878301994572759086)) (node (node (lf 1071961176664260750) (lf 7231889365801174908940) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 138003542139083) (lf 2056439) (lf 117658213859356))) (node (node (node (lf 1207006483456303108) (lf 138554572243056) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 35738222026781) (lf 8707745999584586399782) (lf 35738222026781) (lf 35738222026781)) (lf 15906676901) (lf 3440961)) (node (node (lf 10537361555) (lf 860280997248581652) (lf 10537361555) (lf 10537361555)) (node (lf 99740291179273090748661770) (lf 7674737348549831868472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040714415) (lf 1597464)) (node (node (lf 1351717) (lf 860290894866645042) (lf 1351717) (lf 1351717)) (lf 120410819158163) (lf 2105593) (lf 119859854393420)) (node (node (lf 8929061901273685835922) (lf 7674728317161321299980) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 53332555767885) (lf 8657969217) (lf 1134992876326617116))) (node (node (node (lf 1712269) (lf 9298023804341949300790) (lf 1712269) (lf 1712269)) (node (lf 516151) (lf 8707854088174666743850) (lf 516151) (lf 516151)) (lf 1908841) (lf 3359055)) (node (node (lf 85837127663781805736280084) (lf 105014366699556) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 59929625469003) (lf 8560226102284798001212) (lf 59929625469003) (lf 59929625469003)) (lf 141303419347153) (lf 981891931620196380)) (node (node (lf 1368229) (lf 1062954527768805432) (lf 1368229) (lf 1368229)) (lf 14295916693) (lf 16846250171) (lf 131952334995552)) (node (node (lf 1548437) (lf 828743699055116308) (lf 1548437) (lf 1548437)) (lf 1135028616763703452) (lf 3293453) (lf 116560447045686)))) (node (node (node (node (lf 106663500726410) (lf 131954281152576) (lf 106663500726410) (lf 106663500726410)) (node (lf 66524816023577) (lf 828752495148138532) (lf 66524816023577) (lf 66524816023577)) (lf 106994141370981130044981282) (lf 3211559)) (node (node (lf 46731190542357) (lf 119853210615884) (lf 46731190542357) (lf 46731190542357)) (node (lf 680003) (lf 990900775847247920) (lf 680003) (lf 680003)) (lf 16846250155) (lf 3514795)) (node (node (lf 1319063) (lf 936853736994242598) (lf 1319063) (lf 1319063)) (node (lf 131405666967755) (lf 8707854109065387671632) (lf 131405666967755) (lf 131405666967755)) (lf 16980582613) (lf 14362632278)) (node (node (lf 8633913991695749628042) (lf 1062960575552520266) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 16577650839) (lf 16980353213) (lf 16107044888))) (node (node (node (lf 13624254603) (lf 136353669906516) (lf 13624254603) (lf 13624254603)) (node (lf 67623924949035) (lf 8560226089090658467876) (lf 67623924949035) (lf 67623924949035)) (lf 1876069) (lf 3424567)) (node (node (lf 14429642899) (lf 860285394758287372) (lf 14429642899) (lf 14429642899)) (node (lf 127008023109831) (lf 7748515314347014651954) (lf 127008023109831) (lf 127008023109831)) (lf 1957999) (lf 3539321)) (node (node (lf 6510092321) (lf 105015708942384) (lf 6510092321) (lf 6510092321)) (lf 62128917192781) (lf 16577781943) (lf 107214598144054)) (node (node (lf 1369155863667154990) (lf 909804095509233676) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 9224371956933029675162) (lf 1958111) (lf 138548935098396))) (node (node (node (lf 3154239499) (lf 7822257252446690033710) (lf 3154239499) (lf 3154239499)) (node (lf 1423205656265465884) (lf 846770192460939306) (lf 1423205656265465884) (lf 1423205656265465884)) (lf 7047274567) (lf 3178821)) (node (node (lf 12550627475) (lf 846758098034458644) (lf 12550627475) (lf 12550627475)) (node (lf 129206509461643) (lf 8707773031077955321912) (lf 129206509461643) (lf 129206509461643)) (lf 70926084186217) (lf 119859854393368)) (node (node (lf 1315106069256880132) (lf 909832140035276850) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 8929188018558074372242) (lf 2056315) (lf 136350381572172)) (node (node (lf 12685041829) (lf 7674755338759085572108) (lf 12685041829) (lf 12685041829)) (lf 53332555702301) (lf 17249050817) (lf 11677564974))) (node (node (node (lf 3422724115) (lf 7822284280641524072506) (lf 3422724115) (lf 3422724115)) (node (lf 1564855) (lf 936846584397054000) (lf 1564855) (lf 1564855)) (lf 16175145191) (lf 3162451)) (node (node (lf 121506840682645) (lf 882810541331480612) (lf 121506840682645) (lf 121506840682645)) (node (lf 59928820162629) (lf 8560199085085080240196) (lf 59928820162629) (lf 59928820162629)) (lf 1153054011731804368) (lf 1135014318951071772)) (node (node (lf 15637880997) (lf 990896933999181884) (lf 15637880997) (lf 15637880997)) (lf 1810645) (lf 68727732019261) (lf 1135043458626453624)) (node (node (lf 31339772796967) (lf 7231925398996240449556) (lf 31339772796967) (lf 31339772796967)) (lf 778327) (lf 3293461) (lf 131953610063926)))) (node (node (node (node (lf 2483200005) (lf 14227767372) (lf 2483200005) (lf 2483200005)) (node (lf 16711622839) (lf 7674674287159932289060) (lf 16711622839) (lf 16711622839)) (lf 1876163) (lf 3244331)) (node (node (lf 10182981046450943836164) (lf 1117024657037197388) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1728707) (lf 1062960569982206000) (lf 1728707) (lf 1728707)) (lf 13429788193594314408036) (lf 3244397)) (node (node (lf 1269903) (lf 1062954526560845862) (lf 1269903) (lf 1269903)) (lf 8191291231262545068174) (lf 2072789) (lf 1335392)) (node (node (lf 26941189316623) (lf 1044950575089516626) (lf 26941189316623) (lf 26941189316623)) (lf 16644751572) (lf 1007735) (lf 113254932774936))) (node (node (node (lf 13624369291) (lf 138552827412566) (lf 13624369291) (lf 13624369291)) (node (lf 103916399583387) (lf 846767993437683750) (lf 103916399583387) (lf 103916399583387)) (lf 7315693637) (lf 3211577)) (node (node (lf 1261025489527685140) (lf 891817738975625228) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 5436399685) (lf 8707800049377184710706) (lf 5436399685) (lf 5436399685)) (lf 16175194347) (lf 3391869)) (node (node (lf 303139) (lf 108864469516336) (lf 303139) (lf 303139)) (lf 1728595) (lf 1693423836756623416) (lf 1135014320695902262)) (node (node (lf 63225878470707) (lf 7231925394598193938444) (lf 63225878470707) (lf 63225878470707)) (lf 53332555817045) (lf 8658067577) (lf 9150404801462079504412))) (node (node (node (lf 1433743) (lf 7084387493895012302902) (lf 1433743) (lf 1433743)) (node (lf 12953559197) (lf 7231925411090868355114) (lf 12953559197) (lf 12953559197)) (lf 6912794663) (lf 3342661)) (node (node (lf 14698373275) (lf 936853735786283028) (lf 14698373275) (lf 14698373275)) (node (lf 1053962173196812426) (lf 8707908139066776682552) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 62129454063665) (lf 10940022812)) (node (node (lf 56628540203047) (lf 1062954527366152242) (lf 56628540203047) (lf 56628540203047)) (lf 51132995624981) (lf 8255135803) (lf 113262784675918)) (node (node (lf 12685090981) (lf 8117504218126684389388) (lf 12685090981) (lf 12685090981)) (lf 68725718556701) (lf 3162371) (lf 11677728814))) (node (node (node (lf 10403094675) (lf 8855419042361449857082) (lf 10403094675) (lf 10403094675)) (node (lf 70922862567473) (lf 936849882931986480) (lf 70922862567473) (lf 70922862567473)) (lf 1117024664621465828) (lf 3424597)) (node (node (lf 121508719730837) (lf 945860936114782244) (lf 121508719730837) (lf 121508719730837)) (node (lf 59928820162573) (lf 8707800059272789360708) (lf 59928820162573) (lf 59928820162573)) (lf 8255332403) (lf 13087719478)) (node (node (lf 1400875) (lf 936856487451033668) (lf 1400875) (lf 1400875)) (lf 14832804037) (lf 114852675792889672121417788) (lf 85768349646872)) (node (node (lf 93696104730989123407855638) (lf 8117396136133673811988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827023) (lf 3391773) (lf 12482871354))))) (node (node (node (node (node (lf 90117) (lf 138550948364346) (lf 90117) (lf 90117)) (node (lf 9076653869361651925142) (lf 7748479269057321205780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12987084341976450596896) (lf 3178789)) (node (node (lf 12013756563) (lf 9298113881832055013440) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620231151800) (lf 891820483057057840) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040960235) (lf 3391835)) (node (node (lf 8117414157133615939724) (lf 105014500917286) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1695823) (lf 8707854103567829532742) (lf 1695823) (lf 1695823)) (lf 1990835) (lf 12885450816)) (node (node (lf 102816082649227) (lf 909835989198389318) (lf 102816082649227) (lf 102816082649227)) (lf 47834326425623) (lf 139105067049149) (lf 12885426200))) (node (node (node (lf 1138699) (lf 16643981388) (lf 1138699) (lf 1138699)) (node (lf 2039993) (lf 8117450188125295378468) (lf 2039993) (lf 2039993)) (lf 1892515) (lf 3244337)) (node (node (lf 1237015) (lf 1117024657037197408) (lf 1237015) (lf 1237015)) (node (lf 14228693186) (lf 1044956066809086000) (lf 14228693186) (lf 14228693186)) (lf 139104396091627) (lf 3506545)) (node (node (lf 8191210140627507527822) (lf 1004406082405629994) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 5436465229) (lf 8121147447) (lf 16644595832)) (node (node (lf 91277957943849737030778894) (lf 666609713886167052) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 104576584825608357357895706) (lf 2105583) (lf 105563585773596))) (node (node (node (lf 1207006482449645572) (lf 16643981408) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9224227824150619963546) (lf 7231952430489609371686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15638241477) (lf 3350935)) (node (node (lf 3959660571) (lf 1062954524816015372) (lf 3959660571) (lf 3959660571)) (node (lf 180326886932548) (lf 8117450199120411656248) (lf 180326886932548) (lf 180326886932548)) (lf 16040943791) (lf 3506559)) (node (node (lf 1368227) (lf 127556167467056) (lf 1368227) (lf 1368227)) (lf 102158438020456222074355730) (lf 2040055) (lf 1135014320964337722)) (node (node (lf 12282388627) (lf 8560117989505461846028) (lf 12282388627) (lf 12282388627)) (lf 68725718605901) (lf 8658034785) (lf 1134992876326453276))) (node (node (node (lf 1171597) (lf 864791189114060854) (lf 1171597) (lf 1171597)) (node (lf 1564735) (lf 7453367404769078444074) (lf 1564735) (lf 1564735)) (lf 16577781927) (lf 3244363)) (node (node (lf 51131384569877) (lf 1062954525352886292) (lf 51131384569877) (lf 51131384569877)) (node (lf 51132458688581) (lf 7674737350748855124028) (lf 51132458688581) (lf 51132458688581)) (lf 132507192107217) (lf 107212853313564)) (node (node (lf 15503581351) (lf 945860937456959544) (lf 15503581351) (lf 15503581351)) (lf 14832804051) (lf 16846315739) (lf 119859854442586)) (node (node (lf 1515669) (lf 8707908114877520871436) (lf 1515669) (lf 1515669)) (lf 138553297944788) (lf 3318163) (lf 105565330604086)))) (node (node (node (node (lf 1597579) (lf 117660629778496) (lf 1597579) (lf 1597579)) (node (lf 35737953558553) (lf 8117477200926966628372) (lf 35737953558553) (lf 35737953558553)) (lf 876647) (lf 3309861)) (node (node (lf 1220629) (lf 981901273039798348) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 1044942872669356080) (lf 565315) (lf 565315)) (lf 16040943819) (lf 3440993)) (node (node (lf 188431) (lf 882810541465698342) (lf 188431) (lf 188431)) (node (lf 100949364644900102929465358) (lf 8560280153176907939914) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980533461) (lf 13825761358)) (node (node (lf 1053944579064422562) (lf 1044943978019749958) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14430134423) (lf 141304224522429) (lf 14362001432))) (node (node (node (lf 9597722763) (lf 136353267253326) (lf 9597722763) (lf 9597722763)) (node (lf 33539064422427) (lf 8560181053094384680996) (lf 33539064422427) (lf 33539064422427)) (lf 1990851) (lf 3309875)) (node (node (lf 5838675991) (lf 860278797688422412) (lf 5838675991) (lf 5838675991)) (node (lf 5839118407) (lf 7305793456577180106802) (lf 5839118407) (lf 5839118407)) (lf 138554573168874) (lf 3424633)) (node (node (lf 6509830173) (lf 1044940128319766570) (lf 6509830173) (lf 6509830173)) (lf 62128917192783) (lf 16577880279) (lf 878304193596047406)) (node (node (lf 1071961176664227982) (lf 8117333081340843999244) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 121510733373595) (lf 2056431) (lf 10469769244))) (node (node (node (lf 10537246859) (lf 138555109113976) (lf 10537246859) (lf 10537246859)) (node (lf 68723839311931) (lf 8707773021182350671910) (lf 68723839311931) (lf 68723839311931)) (lf 1876165) (lf 3506497)) (node (node (lf 10537361547) (lf 105013292957716) (lf 10537361547) (lf 10537361547)) (node (lf 99740291233316286277107722) (lf 8560181064089500958776) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 8855513644349823500462) (lf 107214061027352)) (node (node (lf 160531180961796) (lf 882810542271004722) (lf 160531180961796) (lf 160531180961796)) (lf 120410953375891) (lf 2040041) (lf 10939531340)) (node (node (lf 12685090995) (lf 8117450174931155845132) (lf 12685090995) (lf 12685090995)) (lf 68725987057749) (lf 8657838145) (lf 100067235512366))) (node (node (node (lf 1712289) (lf 1080963973643862070) (lf 1712289) (lf 1712289)) (node (lf 516143) (lf 828760191729549360) (lf 516143) (lf 516143)) (lf 8121098345) (lf 3408207)) (node (node (lf 85837127663781805736280076) (lf 860285396368900132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 51132458688525) (lf 8117513251714218213436) (lf 51132458688525) (lf 51132458688525)) (lf 1153054011731837160) (lf 107212853477404)) (node (node (lf 1515687) (lf 882810542942093372) (lf 1515687) (lf 1515687)) (lf 14832804051) (lf 16846119099) (lf 136350381572192)) (node (node (lf 1351829) (lf 846758097833033748) (lf 1351829) (lf 1351829)) (lf 138553297895580) (lf 3326221) (lf 117659958689846)))) (node (node (node (node (lf 1409392645) (lf 136352327729216) (lf 1409392645) (lf 1409392645)) (node (lf 1405189058732695606) (lf 936838887815643172) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 1892581) (lf 3227943)) (node (node (lf 46730922074117) (lf 1135026961187029068) (lf 46730922074117) (lf 46730922074117)) (node (lf 1614019) (lf 1044943972181000240) (lf 1614019) (lf 1614019)) (lf 15772246187) (lf 3539297)) (node (node (lf 1319055) (lf 945860936248999974) (lf 1319055) (lf 1319055)) (node (lf 114912858300559) (lf 8707908152260916215888) (lf 114912858300559) (lf 114912858300559)) (lf 2072825) (lf 14362894422)) (node (node (lf 1433647) (lf 945870283775557712) (lf 1433647) (lf 1433647)) (lf 9076798001593970114710) (lf 139104127525053) (lf 16643981336))) (node (node (node (lf 11476787339) (lf 14362083414) (lf 11476787339) (lf 11476787339)) (node (lf 94905178124558541550665754) (lf 8707854084876131860516) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7315726437) (lf 3506487)) (node (node (lf 14429905047) (lf 860288693293219852) (lf 14429905047) (lf 14429905047)) (node (lf 117661570228418) (lf 8117450195821876772914) (lf 117661570228418) (lf 117661570228418)) (lf 7584211023) (lf 3187075)) (node (node (lf 1319069) (lf 101161445556272) (lf 1319069) (lf 1319069)) (lf 7584096337) (lf 16577650871) (lf 927848737836482614)) (node (node (lf 167133284016174) (lf 936825693676109836) (lf 167133284016174) (lf 167133284016174)) (lf 9224371956933029609626) (lf 1958079) (lf 7084333436405832597532))) (node (node (node (lf 3154239495) (lf 7822284274044454305838) (lf 3154239495) (lf 3154239495)) (node (lf 12953559227) (lf 936842186350526506) (lf 12953559227) (lf 12953559227)) (lf 7047274535) (lf 3227973)) (node (node (lf 14698111123) (lf 860290892853379092) (lf 14698111123) (lf 14698111123)) (node (lf 1053962173398212802) (lf 8560226100085774745656) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 62129722695729) (lf 131954482479128)) (node (node (lf 1876133) (lf 945860937054306354) (lf 1876133) (lf 1876133)) (lf 8929206032956583854226) (lf 8389615731) (lf 136352529055820)) (node (node (lf 1548467) (lf 8117477196528920117260) (lf 1548467) (lf 1548467)) (lf 68725987057693) (lf 17249018097) (lf 113261375242286))) (node (node (node (lf 5570207763) (lf 864793389479493690) (lf 5570207763) (lf 5570207763)) (node (lf 1564847) (lf 846777889042399280) (lf 1564847) (lf 1564847)) (lf 16712016103) (lf 3227987)) (node (node (lf 103914654638221) (lf 891817740586237988) (lf 103914654638221) (lf 103914654638221)) (node (lf 44535388872717) (lf 8707773037675025088580) (lf 44535388872717) (lf 44535388872717)) (lf 1153054011597586640) (lf 11678277678)) (node (node (lf 1908901) (lf 1044940129527726140) (lf 1908901) (lf 1908901)) (lf 14832803989) (lf 68726792364093) (lf 10469212184)) (node (node (lf 65424767508519) (lf 8117369114535909539860) (lf 65424767508519) (lf 65424767508519)) (lf 778319) (lf 3375385) (lf 136351656640566)))) (node (node (node (node (lf 4630683653) (lf 14362001484) (lf 4630683653) (lf 4630683653)) (node (lf 12953526455) (lf 8560118002699601379364) (lf 12953526455) (lf 12953526455)) (lf 1876131) (lf 3309867)) (node (node (lf 10537312403) (lf 1135039055815114828) (lf 10537312403) (lf 10537312403)) (node (lf 1613893) (lf 945870276460675120) (lf 1613893) (lf 1613893)) (lf 13429734148749317144652) (lf 3342701)) (node (node (lf 1564827) (lf 105014769352746) (lf 1564827) (lf 1564827)) (lf 8781650092566125297806) (lf 1876181) (lf 1597536)) (node (node (lf 25841409253391) (lf 1062964973599031378) (lf 25841409253391) (lf 25841409253391)) (lf 2031830) (lf 974959) (lf 138546787221528))) (node (node (node (lf 13624500363) (lf 131956025983066) (lf 13624500363) (lf 13624500363)) (node (lf 138001394393259) (lf 936839987327270950) (lf 138001394393259) (lf 138001394393259)) (lf 7315693605) (lf 3359035)) (node (node (lf 10330428900450345598996) (lf 909832137485139980) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7047012421) (lf 7305793459875714990136) (lf 7047012421) (lf 7047012421)) (lf 16175194343) (lf 3416479)) (node (node (lf 319523) (lf 111063492804656) (lf 319523) (lf 319523)) (lf 50033618231379) (lf 1693419988264484920) (lf 927848738104918074)) (node (node (lf 11289668611578869858322) (lf 7231952416195958210572) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 53332555817037) (lf 8658067569) (lf 837755297698627612))) (node (node (node (lf 1695887) (lf 837769591349788726) (lf 1695887) (lf 1695887)) (node (lf 16980123837) (lf 6936804527508742930474) (lf 16980123837) (lf 16980123837)) (lf 15638257863) (lf 3162439)) (node (node (lf 1286173) (lf 945860935041040404) (lf 1286173) (lf 1286173)) (node (lf 44535388921925) (lf 7305793462074738245692) (lf 44535388921925) (lf 44535388921925)) (lf 111225898279995991999184976) (lf 13087506460)) (node (node (lf 10847144912193109418018) (lf 860290895269298232) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 46734814781461) (lf 16980599027) (lf 1135020368882270286)) (node (node (lf 12685090965) (lf 8560226075896518934540) (lf 12685090965) (lf 12685090965)) (lf 68725718491165) (lf 3187075) (lf 131953073193006))) (node (node (node (lf 12013707411) (lf 1135009369001033786) (lf 12013707411) (lf 12013707411)) (node (lf 96718788228421268288241696) (lf 1044936275599491120) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1925227) (lf 3359063)) (node (node (lf 121508719730829) (lf 990896932388569124) (lf 121508719730829) (lf 121508719730829)) (node (lf 59929625468997) (lf 8560280149878373056580) (lf 59929625468997) (lf 59929625468997)) (lf 7718199347) (lf 12483584058)) (node (node (lf 32438747488267) (lf 945863686705791044) (lf 32438747488267) (lf 32438747488267)) (lf 121510330671253) (lf 14020102025498287898684) (lf 1134992876326060056)) (node (node (lf 93696104730989123407757334) (lf 8560117993903508357140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12987084341976450695248) (lf 3490077) (lf 116560715481146))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12885524544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653869361651826838) (lf 8117414150532183326740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 843877) (lf 3195173)) (node (node (lf 14161240211) (lf 1135012667535917120) (lf 14161240211) (lf 14161240211)) (node (lf 9445602264933595545760) (lf 909834881834975280) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16846266603) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 860285396503117862) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 61028197556295) (lf 8117504252211544850506) (lf 61028197556295) (lf 61028197556295)) (lf 16309182643) (lf 13087801408)) (node (node (lf 129205167055019) (lf 936857586962661446) (lf 129205167055019) (lf 129205167055019)) (lf 12618104422856248672278) (lf 17249050861) (lf 622616))) (node (node (node (lf 2885787659) (lf 16912449612) (lf 2885787659) (lf 2885787659)) (node (lf 16711688377) (lf 8560172045895129923620) (lf 16711688377) (lf 16711688377)) (lf 1990891) (lf 3162419)) (node (node (lf 1677910035) (lf 105014501302310) (lf 1677910035) (lf 1677910035)) (node (lf 15302435010) (lf 1062970465587003440) (lf 15302435010) (lf 15302435010)) (lf 139104396091621) (lf 3539313)) (node (node (lf 1318945) (lf 882810541734133802) (lf 1318945) (lf 1318945)) (lf 53331750412365) (lf 7986667575) (lf 16912769148)) (node (node (lf 855780147877691534) (lf 6789068428839538032652) (lf 855780147877691534) (lf 855780147877691534)) (lf 121510733439179) (lf 2105567) (lf 10469605404))) (node (node (node (lf 1207006483456303114) (lf 16912449632) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 9224227823600260169882) (lf 7674674288259443916838) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1941733) (lf 3375425)) (node (node (lf 6107144219) (lf 860277698713649172) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 8560172056890246201400) (lf 1663051) (lf 1663051)) (lf 16040911055) (lf 107212852920344)) (node (node (lf 1400995) (lf 129755190755376) (lf 1400995) (lf 1400995)) (lf 120410953392339) (lf 16712130793) (lf 954868679756505152)) (node (node (lf 16308953267) (lf 8707691942095406694412) (lf 16308953267) (lf 16308953267)) (lf 51133398229021) (lf 8658034753) (lf 981870487116922908))) (node (node (node (lf 1712271) (lf 7822284278442500816950) (lf 1712271) (lf 1712271)) (node (lf 532543) (lf 8707746001783609655338) (lf 532543) (lf 532543)) (lf 15503777959) (lf 3293515)) (node (node (lf 51131384569869) (lf 860278799299035172) (lf 51131384569869) (lf 51131384569869)) (node (lf 59928551710789) (lf 8560181066288524214332) (lf 59928551710789) (lf 59928551710789)) (lf 132507192074449) (lf 927848736091652124)) (node (node (lf 15503646887) (lf 990896933730746424) (lf 15503646887) (lf 15503646887)) (lf 14295916741) (lf 16846315707) (lf 1117012567442522202)) (node (node (lf 12684927125) (lf 8117306064141126238228) (lf 12684927125) (lf 12684927125)) (lf 121510666338460) (lf 3326211) (lf 12214435894)))) (node (node (node (node (lf 1335443) (lf 119859653066816) (lf 1335443) (lf 1335443)) (node (lf 66524816023607) (lf 8117513229723985657876) (lf 66524816023607) (lf 66524816023607)) (lf 942183) (lf 3326245)) (node (node (lf 15944596496403) (lf 116554675683404) (lf 15944596496403) (lf 15944596496403)) (node (lf 581699) (lf 1062957271447273520) (lf 581699) (lf 581699)) (lf 16040943787) (lf 3473761)) (node (node (lf 86441664369572614215221262) (lf 891817740720455718) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 100949364644900102929432590) (lf 8707854105766852788298) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2072819) (lf 13826023502)) (node (node (lf 1053937981793255562) (lf 1062958376529264710) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 16577650887) (lf 16980484317) (lf 14630469656))) (node (node (node (lf 10403029131) (lf 138552290541646) (lf 10403029131) (lf 10403029131)) (node (lf 67624059232299) (lf 8117477209723059650596) (lf 67624059232299) (lf 67624059232299)) (lf 1990819) (lf 3326259)) (node (node (lf 5838921751) (lf 860280996711710732) (lf 5838921751) (lf 5838921751)) (node (lf 5302181895) (lf 7453367409167124955186) (lf 5302181895) (lf 5302181895)) (lf 138554371817700) (lf 3449251)) (node (node (lf 4362346521) (lf 1062954526829281322) (lf 4362346521) (lf 4362346521)) (lf 6510223437) (lf 16577880247) (lf 981891932828155950)) (node (node (lf 62126769446959) (lf 846753699786522636) (lf 62126769446959) (lf 62126769446959)) (lf 9224371956933029675210) (lf 2056383) (lf 131951865233436))) (node (node (node (lf 10470137994) (lf 7822239238048180518958) (lf 10470137994) (lf 10470137994)) (node (lf 68723570860061) (lf 8707800042780114944038) (lf 68723570860061) (lf 68723570860061)) (lf 15369543845) (lf 3522881)) (node (node (lf 12550643867) (lf 860285395295158292) (lf 12550643867) (lf 12550643867)) (node (lf 99740291233317385788735498) (lf 7674755362948341383224) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1974385) (lf 107214597963800)) (node (node (lf 160535408844834) (lf 1004410480989077554) (lf 160535408844834) (lf 160535408844834)) (lf 133605092909203) (lf 2039993) (lf 131952334995532)) (node (node (lf 12416606357) (lf 8560172032700990390284) (lf 12416606357) (lf 12416606357)) (lf 53332555767837) (lf 17249050873) (lf 102266258800686))) (node (node (node (lf 114359947870348) (lf 9150539923744552026166) (lf 114359947870348) (lf 114359947870348)) (node (lf 1581247) (lf 846774590507466800) (lf 1581247) (lf 1581247)) (lf 13282196226605860044900) (lf 3440975)) (node (node (lf 121506572230805) (lf 860288694903832612) (lf 121506572230805) (lf 121506572230805)) (node (lf 59928551710733) (lf 7674755369545411149892) (lf 59928551710733) (lf 59928551710733)) (lf 1085498367919587536) (lf 1080971123422527516)) (node (node (lf 1908903) (lf 891817742196850748) (lf 1908903) (lf 1908903)) (lf 14295916693) (lf 9298289549712696230074) (lf 138551552344160)) (node (node (lf 846777896962130068) (lf 936830091722620948) (lf 846777896962130068) (lf 846777896962130068)) (lf 794719) (lf 3178773) (lf 119858981978166)))) (node (node (node (node (lf 2483134469) (lf 138551351017536) (lf 2483134469) (lf 2483134469)) (node (lf 12953526455) (lf 1062939679261065252) (lf 12953526455) (lf 12953526455)) (lf 1925349) (lf 3162411)) (node (node (lf 10182728842672787832836) (lf 136347495694412) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1630403) (lf 936859778536783920) (lf 1630403) (lf 1630403)) (lf 1941613) (lf 3342691)) (node (node (lf 1564833) (lf 990896932522786854) (lf 1564833) (lf 1564833)) (node (lf 131405666967751) (lf 8707908158857985982556) (lf 131405666967751) (lf 131405666967751)) (lf 2040037) (lf 14631067738)) (node (node (lf 26941189349415) (lf 1044949475577888848) (lf 26941189349415) (lf 26941189349415)) (lf 16711868629) (lf 9445872513899808129212) (lf 16912449560))) (node (node (node (lf 13624270987) (lf 131955757547606) (lf 13624270987) (lf 13624270987)) (node (lf 94905178124558541550600218) (lf 6936741474914936373286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7047258181) (lf 3522871)) (node (node (lf 117659959222418) (lf 860290892316508172) (lf 117659959222418) (lf 117659959222418)) (node (lf 126457663250626) (lf 8560172053591711318066) (lf 126457663250626) (lf 126457663250626)) (lf 7584210991) (lf 3219847)) (node (node (lf 12953329821) (lf 105015977410608) (lf 12953329821) (lf 12953329821)) (lf 16174948559) (lf 2039929) (lf 107214598307894)) (node (node (lf 167133284139057) (lf 990868890009862156) (lf 167133284139057) (lf 167133284139057)) (lf 9224371956382669815962) (lf 9445859000902036996286) (lf 6863008536317934354460))) (node (node (node (lf 5301985295) (lf 9298023799943902789678) (lf 5301985295) (lf 5301985295)) (node (lf 12685107357) (lf 1062942977795948586) (lf 12685107357) (lf 12685107357)) (lf 7449927751) (lf 3260741)) (node (node (lf 12550627467) (lf 882810540257738772) (lf 12550627467) (lf 12550627467)) (node (lf 981897982089117834) (lf 8707800052675719594040) (lf 981897982089117834) (lf 981897982089117834)) (lf 62129722499121) (lf 136352529055768)) (node (node (lf 1368103) (lf 990896933328093234) (lf 1368103) (lf 1368103)) (lf 1744981) (lf 8389615707) (lf 138551552344140)) (node (node (lf 1466533) (lf 8560199054298754662412) (lf 1466533) (lf 1466533)) (lf 68725718556749) (lf 17249018049) (lf 116559910174766))) (node (node (node (lf 5570453523) (lf 9298023806540972556346) (lf 5570453523) (lf 5570453523)) (node (lf 1581121) (lf 882806686598234160) (lf 1581121) (lf 1581121)) (lf 16712016101) (lf 3277139)) (node (node (lf 103914386137229) (lf 909832139095752740) (lf 103914386137229) (lf 103914386137229)) (node (lf 59929625501773) (lf 8117504248913009967172) (lf 59929625501773) (lf 59929625501773)) (lf 1990771) (lf 13087653934)) (node (node (lf 1908921) (lf 891820491177246788) (lf 1908921) (lf 1908921)) (lf 1745093) (lf 14020102025499227553884) (lf 864776894657298456)) (node (node (lf 30239992635415) (lf 7231952420594004721684) (lf 30239992635415) (lf 30239992635415)) (lf 1827035) (lf 3424537) (lf 138550679928886)))) (node (node (node (node (lf 4630814725) (lf 14630469708) (lf 4630814725) (lf 4630814725)) (node (lf 16711622839) (lf 7305793448880598712356) (lf 16711622839) (lf 16711622839)) (lf 1925351) (lf 3359023)) (node (node (lf 117108525670547) (lf 1080977167783559246) (lf 117108525670547) (lf 117108525670547)) (node (lf 5704884293) (lf 990906273405468720) (lf 5704884293) (lf 5704884293)) (lf 13429788193594314408012) (lf 3285391)) (node (node (lf 1826971) (lf 860285396771553322) (lf 1826971) (lf 1826971)) (lf 8781650092566125265038) (lf 1135043461781422292) (lf 16107462768)) (node (node (lf 61026049810471) (lf 1044956072647655516) (lf 61026049810471) (lf 61026049810471)) (lf 2031828) (lf 115457138689183988937637950) (lf 95667980976156))) (node (node (node (lf 7453250302387237781643) (lf 136354072559706) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010609527555859234970) (lf 6936777503711955402790) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 6778560549) (lf 3506491)) (node (node (lf 1261038684137005078) (lf 945860934504169484) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 7047094343) (lf 7453367412465659838520) (lf 7047094343) (lf 7047094343)) (lf 16175194319) (lf 3359103)) (node (node (lf 352291) (lf 114362027737136) (lf 352291) (lf 352291)) (lf 102157552558725185994768402) (lf 13872528070710259417144) (lf 963877535123947578)) (node (node (lf 11289920813158002606098) (lf 7453313345080875483148) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 68725987057755) (lf 8658067553) (lf 837755299040804892))) (node (node (node (lf 11745222795) (lf 7822257256844736544822) (lf 11745222795) (lf 11745222795)) (node (lf 139101174472861) (lf 7231952432688632627242) (lf 139101174472861) (lf 139101174472861)) (lf 16040911047) (lf 3424585)) (node (node (lf 33537051025429) (lf 990873288056496148) (lf 33537051025429) (lf 33537051025429)) (node (lf 51132727140427) (lf 7674728343549600366652) (lf 51132727140427) (lf 51132727140427)) (lf 111225898279995991999184944) (lf 878297595318222876)) (node (node (lf 10847144907794593103878) (lf 882810542673657912) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 51132995510293) (lf 16980599019) (lf 1080980471888609364)) (node (node (lf 1548473) (lf 8707800028486463782924) (lf 1548473) (lf 1548473)) (lf 121510733455517) (lf 3219847) (lf 136351119769646))) (node (node (node (lf 14161191059) (lf 1080969471202000960) (lf 14161191059) (lf 14161191059)) (node (lf 96718788228421268288176160) (lf 909830483788398640) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 7315742795) (lf 3424599)) (node (node (lf 6936696433977169445004) (lf 1044940127917113380) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 51132458639373) (lf 8707854102468317904964) (lf 51132458639373) (lf 51132458639373)) (lf 2023667) (lf 13087752250)) (node (node (lf 58827831894059) (lf 990899682979577924) (lf 58827831894059) (lf 58827831894059)) (lf 14295802005) (lf 16980599021) (lf 11677319192)) (node (node (lf 93696104730988573316399126) (lf 8707691946493453205524) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 12986944728738600452128) (lf 3359007) (lf 12483035194))))) (node (node (node (node (node (lf 1204363) (lf 113262583201856) (lf 1204363) (lf 1204363)) (node (lf 9076653868811560468630) (lf 8117450179329202356244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 876645) (lf 3227941)) (node (node (lf 14161436819) (lf 9298276011418640646208) (lf 14161436819) (lf 14161436819)) (node (lf 1153027620231151776) (lf 936856480001851440) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 15906726091) (lf 3375457)) (node (node (lf 8117414157133615890572) (lf 860288695038050342) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 43435743043599) (lf 8560226109981379395658) (lf 43435743043599) (lf 43435743043599)) (lf 16712098005) (lf 1335372)) (node (node (lf 129204361715851) (lf 945864786217418822) (lf 129204361715851) (lf 129204361715851)) (lf 12618104422856248573974) (lf 17249050845) (lf 13825064984))) (node (node (node (lf 5033271307) (lf 13825212494) (lf 5033271307) (lf 5033271307)) (node (lf 1531963) (lf 8707745998485074772004) (lf 1531963) (lf 1531963)) (lf 1925315) (lf 3195187)) (node (node (lf 1677910023) (lf 860268902083624972) (lf 1677910023) (lf 1677910023)) (node (lf 125358554259650) (lf 7231952437086679138354) (lf 125358554259650) (lf 125358554259650)) (lf 1135039063399416036) (lf 3252619)) (node (node (lf 2214830105) (lf 891817740988891178) (lf 2214830105) (lf 2214830105)) (lf 6510223439) (lf 16712130775) (lf 16913031292)) (node (node (lf 1071961176664260774) (lf 8117315066942334484492) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 138003542139091) (lf 2105535) (lf 113260167282716))) (node (node (node (lf 9887797112474035109892) (lf 136355548954736) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1548349) (lf 7453331373773036159014) (lf 1548349) (lf 1548349)) (lf 15906676933) (lf 3408193)) (node (node (lf 6107389979) (lf 860278798225293332) (lf 6107389979) (lf 6107389979)) (node (lf 50033081294923) (lf 8707746009480191049784) (lf 50033081294923) (lf 50033081294923)) (lf 16040911023) (lf 1335320)) (node (node (lf 1466531) (lf 860288695843356722) (lf 1466531) (lf 1466531)) (lf 118211795902611) (lf 136905775456441) (lf 1135012667535679552)) (node (node (lf 16308986035) (lf 7453367388276404027404) (lf 16308986035) (lf 16308986035)) (lf 68725718605853) (lf 8657969249) (lf 9298140883638609985564))) (node (node (node (lf 1319053) (lf 9150449851752004452406) (lf 1319053) (lf 1319053)) (node (lf 516155) (lf 8707800044979138199594) (lf 516155) (lf 516155)) (lf 9076870068535266164902) (lf 3342667)) (node (node (lf 85837127537679366701088780) (lf 860280998322323492) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 42336231399437) (lf 8117477222917199183932) (lf 42336231399437) (lf 42336231399437)) (lf 141303419347177) (lf 963877533110681628)) (node (node (lf 1035927981531652258) (lf 1044940129259290680) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1745107) (lf 16846250203) (lf 1135026965952036954)) (node (node (lf 1548453) (lf 8117333085738890510356) (lf 1548453) (lf 1548453)) (lf 138553297944732) (lf 3178765) (lf 113261912113206)))) (node (node (node (node (lf 1597587) (lf 12885688384) (lf 1597587) (lf 1597587)) (node (lf 66524279136281) (lf 8707908119275567382548) (lf 66524279136281) (lf 66524279136281)) (lf 942187) (lf 3162407)) (node (node (lf 46730922074131) (lf 1135023662652096588) (lf 46730922074131) (lf 46730922074131)) (node (lf 614467) (lf 936857579513495600) (lf 614467) (lf 614467)) (lf 16846250187) (lf 3490145)) (node (node (lf 1319067) (lf 909832139229970470) (lf 1319067) (lf 1319067)) (node (lf 114912858300615) (lf 8707908148962381332554) (lf 114912858300615) (lf 114912858300615)) (lf 1990869) (lf 14228414548)) (node (node (lf 1053944578863022218) (lf 936859785985917002) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 14430036119) (lf 16980484285) (lf 786456))) (node (node (node (lf 11476770955) (lf 131955623329876) (lf 11476770955) (lf 11476770955)) (node (lf 32439015923739) (lf 8707773020082839044132) (lf 32439015923739) (lf 32439015923739)) (lf 8929278100447367282850) (lf 3359031)) (node (node (lf 12282159251) (lf 105012756086796) (lf 12282159251) (lf 12282159251)) (node (lf 98531217821735768159698950) (lf 7674728338052042227762) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 138554573168868) (lf 3506553)) (node (node (lf 6509830169) (lf 105015306240048) (lf 6509830169) (lf 6509830169)) (lf 7583965261) (lf 16577781975) (lf 1135014320159031342)) (node (node (lf 167130062790702) (lf 882782497342357516) (lf 167130062790702) (lf 167130062790702)) (lf 8191345281055680184474) (lf 2023663) (lf 136349911810076))) (node (node (node (lf 1171471) (lf 7084387489496965791790) (lf 1171471) (lf 1171471)) (node (lf 68723839311901) (lf 8707854085975643488294) (lf 68723839311901) (lf 68723839311901)) (lf 1892455) (lf 3547567)) (node (node (lf 14698127515) (lf 860288693830090772) (lf 14698127515) (lf 14698127515)) (node (lf 120410416439435) (lf 8560199078488010473528) (lf 120410416439435) (lf 120410416439435)) (lf 62129856913457) (lf 107214866432024)) (node (node (lf 1315106069256880132) (lf 891817741525762098) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 8929206034056162730178) (lf 17249018089) (lf 131954482479180)) (node (node (lf 1515699) (lf 8707745985290935238668) (lf 1515699) (lf 1515699)) (lf 68725987057741) (lf 17249050865) (lf 105564793733166))) (node (node (node (lf 1204243) (lf 9298113876334496874550) (lf 1204243) (lf 1204243)) (node (lf 1564859) (lf 882803388063301680) (lf 1564859) (lf 1564859)) (lf 136905372803303) (lf 3457359)) (node (node (lf 103914386186381) (lf 860290893927120932) (lf 103914386186381) (lf 103914386186381)) (node (lf 51132727140421) (lf 8117477227315245695044) (lf 51132727140421) (lf 51132727140421)) (lf 1153054011731837136) (lf 1116999920441557020)) (node (node (lf 1515685) (lf 945860937725395004) (lf 1515685) (lf 1515685)) (lf 14832804037) (lf 2072701) (lf 1117024662070427760)) (node (node (lf 1499191) (lf 990873288056373268) (lf 1499191) (lf 1499191)) (lf 778331) (lf 3277077) (lf 12214599734)))) (node (node (node (node (lf 4630618117) (lf 13825065036) (lf 4630618117) (lf 4630618117)) (node (lf 1515703) (lf 7231925407792333471780) (lf 1515703) (lf 1515703)) (lf 1990885) (lf 3195179)) (node (node (lf 10182981044251920580612) (lf 138546787385420) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1663171) (lf 990902974870536240) (lf 1663171) (lf 1663171)) (lf 68727060930637) (lf 3211625)) (node (node (lf 1269911) (lf 1044940128051331110) (lf 1269911) (lf 1269911)) (lf 8781650092566125297862) (lf 2040021) (lf 14631329882)) (node (node (lf 26941189349391) (lf 990907379560972370) (lf 26941189349391) (lf 26941189349391)) (lf 1753300) (lf 1056887) (lf 105559559241752))) (node (node (node (lf 11476885643) (lf 136353804124246) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124557991190806554) (lf 828753594659766310) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7047258149) (lf 3178809)) (node (node (lf 31337759301653) (lf 882810539720867852) (lf 31337759301653) (lf 31337759301653)) (node (lf 126458200121538) (lf 8707746006181656166450) (lf 126458200121538) (lf 126458200121538)) (lf 7449731119) (lf 3375485)) (node (node (lf 1581217) (lf 107764957872176) (lf 1581217) (lf 1581217)) (lf 16107839694) (lf 1693423836756623464) (lf 1080971125167358006)) (node (node (lf 1466419) (lf 1062926485121531916) (lf 1466419) (lf 1466419)) (lf 1810525) (lf 2105473) (lf 819740899189112860))) (node (node (node (lf 1171595) (lf 9150539919346505515054) (lf 1171595) (lf 1171595)) (node (lf 16980091067) (lf 6936777505910978658346) (lf 16980091067) (lf 16980091067)) (lf 7986798663) (lf 3293509)) (node (node (lf 14698111115) (lf 909832138022010900) (lf 14698111115) (lf 14698111115)) (node (lf 1053955576127045770) (lf 8707854095871248138296) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 70926084153393) (lf 138551552344088)) (node (node (lf 30239724199943) (lf 1044940128856637490) (lf 30239724199943) (lf 30239724199943)) (lf 51132995625029) (lf 8389615675) (lf 981897981551394894)) (node (node (lf 1466517) (lf 8707773006888699510796) (lf 1466517) (lf 1466517)) (lf 51132995575837) (lf 17248952513) (lf 117659421818926))) (node (node (node (lf 10134659219) (lf 1135009369000869946) (lf 10134659219) (lf 10134659219)) (node (lf 35738222010417) (lf 891813885987192880) (lf 35738222010417) (lf 35738222010417)) (lf 16712081641) (lf 3293523)) (node (node (lf 121506572181645) (lf 936853736860024868) (lf 121506572181645) (lf 121506572181645)) (node (lf 51132727140365) (lf 8560226106682844512324) (lf 51132727140365) (lf 51132727140365)) (lf 7986896947) (lf 12215148598)) (node (node (lf 127555698213028) (lf 909834889686761540) (lf 127555698213028) (lf 127555698213028)) (lf 1745045) (lf 14020102025499227422780) (lf 85767007469592)) (node (node (lf 65424633258023) (lf 7674674278363839266836) (lf 65424633258023) (lf 65424633258023)) (lf 1827031) (lf 3490073) (lf 105565599039546)))) (node (node (node (node (lf 2617434119) (lf 786508) (lf 2617434119) (lf 2617434119)) (node (lf 1581241) (lf 7453367401470543560740) (lf 1581241) (lf 1581241)) (lf 1990887) (lf 3440943)) (node (node (lf 14295474325) (lf 1135026961187078234) (lf 14295474325) (lf 14295474325)) (node (lf 5704818693) (lf 1044949469739221040) (lf 5704818693) (lf 5704818693)) (lf 13429788191944845590604) (lf 3457393)) (node (node (lf 1237135) (lf 860288695306485802) (lf 1237135) (lf 1237135)) (lf 8781650092016033906830) (lf 2023543) (lf 16107724912)) (node (node (lf 61026049810447) (lf 1062970471157170268) (lf 61026049810447) (lf 61026049810447)) (lf 1794139) (lf 2105595) (lf 100066027552796))) (node (node (node (lf 1155085) (lf 138553095848026) (lf 1155085) (lf 1155085)) (node (lf 9224227824150620029098) (lf 7231925408891845099558) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15906709733) (lf 3522875)) (node (node (lf 1261038684137005076) (lf 990896930777956364) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 7047094341) (lf 7674728341350577111096) (lf 7047094341) (lf 7047094341)) (lf 16175194287) (lf 3383707)) (node (node (lf 417827) (lf 115461539381296) (lf 417827) (lf 417827)) (lf 102158438002440724053245970) (lf 1693423836756508728) (lf 981891933633462330)) (node (node (lf 11289920815357025861650) (lf 7674674273965792755724) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 53332555816989) (lf 8658067521) (lf 864776896805077020))) (node (node (node (lf 13892706443) (lf 9150422830154240180278) (lf 13892706443) (lf 13892706443)) (node (lf 16980091037) (lf 7674674290458467172394) (lf 16980091037) (lf 16980091037)) (lf 16040911015) (lf 3457353)) (node (node (lf 33537050976269) (lf 990896931314827284) (lf 33537050976269) (lf 33537050976269)) (node (lf 59928820162635) (lf 8117450201319434911804) (lf 59928820162635) (lf 59928820162635)) (lf 111225898279995991998988336) (lf 878301993364799516)) (node (node (lf 10847144912192639614982) (lf 891817741928415288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 12544200348022960848916) (lf 16980599003) (lf 981902379597906006)) (node (node (lf 12416491669) (lf 8560280119092047478796) (lf 12416491669) (lf 12416491669)) (lf 139103053766813) (lf 3285391) (lf 138550143057966))) (node (node (node (lf 12013723795) (lf 1135012667535753280) (lf 12013723795) (lf 12013723795)) (node (lf 96718788228421268019740704) (lf 936852081955274800) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 7315742763) (lf 3473751)) (node (node (lf 8117288054694580748428) (lf 1062954526426628132) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 59928551661581) (lf 8707908145663846449220) (lf 59928551661581) (lf 59928551661581)) (lf 2056435) (lf 12885426211)) (node (node (lf 10994736874783047434250) (lf 1044942878508122180) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 1761367) (lf 16980599005) (lf 12214255640)) (node (node (lf 7010591510958326464662) (lf 7305757411287486660628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 12987084341976450695200) (lf 3440927) (lf 131953878499386))))))
set_option maxRecDepth 524288 in
private def p19690 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc7235cc5bd0d6b0f4c5c746b3846a18fe31f86928d5b0fb459a46a784e62d921ffc5c307fd151610785448d432d144ec469f87ea2dda175c2ed05d51a4617f8b608d0b09945aa464f85162d72326c48116a10b3621b814e837704fc0dd414b8272052a13fc26504fd05fe09e817e851f0a3c166440187da10020fdc26903f5057e09d815e82b704ec0ad415d82760572164c28f059107f613481fc834709ac0d141a184d606820a6c139029906fe09f81be867f099458b427b84ca09ea150c28b05410abe148833e851b0a34157434385220d0a19ec29106790e8e1f783a286170fcc18546438c9e193231fc64f0c7d18d63278634821b1a4408645fb8d2217ea2fbc6910bed001632180048c1b190c30645eb8c8617aa316c6430c59178634285e08bd31a142f446778d0a19da34ec6a10d3d19be350866e8cbf1a8432f46798d5a19e233ec6ad0cf91976356865c8d2b1aec35c46838d761a0a2ffc6bf0bfd179635f85e48d031afc340467b8d7e19ea334c6bf0cd118ee35f863a8c5f1afc31746418d3a1902331c6a70cc5188e35386228c731ad431c46218d6a18822ecc6b30bb119c635986708b3b1b0c2ce46018d8216722ffc6bd0b39104634a8410821b180408645fd8bfe04322f2c5fd021900162f280048bc3178400245d98bb200121bdc37b165108de13382368467099c119423584ce08d21d0c3ef07410e161f88384870f0fc41c3430987e60c22186c3f306190b2e14782ca86830a441a04b8f87da0ffa1fdc3ed07f50ff61f683fc950304c4540423f84de08fa279c3f509e52dc61368b7096e709bc5b94b418b962d025afc48116bd2e3609b8b5a968f0a5c5a34b8b887605425a4c2971691153e139854e96470f7c59141a784e6069a18fc3f9063d06260a28188831b05140c6418b828a062a1d6c3f507590a8e14982a285ab0a5c16a42d3852e0b4a18cc3f906310c5e1fc8316863b0fe418e420184e20802102c2710409081e1388206869f0a641a7424584de091211ec26f0479059e0a18166831f05140c742b7852a0ada1c9c3f7072507fe13881fe840709c410141c9828e07220c8c14503210ad614a82b485670a5415942d7852e0b5a16cc29705b10d4e14c8352850709b4141428584da0a12140c26d05010ed61fa83b487630fd41d843af87ea0eba1d9c3f507652c7614b8b1c88c70a642314b69828a2da25acc13516b12cde1388b36971302ec5c3c68b0beb1ab42fa46318d5a18c25c2c4a3094a10ba02ec05d00212a061f685cb07fd27be4f78a8101be26d25c0c5cb079a02445bc85f917012e0e13980590a9d2e06094824916ff030c0744b7781ae015c091456182622dda11fc561047d100e1f6840296fb12ec25c842e96f71a2c355c6ad0d552de61f6812b079a0ffa5bacb750f5d2dde1f685cb07fe2d0c13e4b7590260924400424184de0902231c3f507ee0d3a22fc46308be16d20dec13f03792dce2b0824096e31744142435185320d425b7c29508b60ad2121c26f04852db6137856104852dae066810296d3124c01d818e835709cc0d54b6784da04d41404b65834e2d8e26384c3085d060609e80250301274e4e98b6313960b944f04b6393a62d8c17189ce96c70ba44e9c9d713a60bec4e342eb85d60b9c57e4b61802e2d725afc13d005206025aec4390541185617f843908fe0a2c09e8025002e060430a82a08caf1a1432b45f18d0a17c25adc05900d92d6612e8b578ba20a1a5aac5bf04f52d4e21d847f027a00940a8817f0bbe180a5a8c02902fd18963598624969f207c24b884483f309a40fc4b4184ca2d025a6c3f7095e004406481228c3b1afc30e45f98d12157635d85f88ab715742ad842e903b1e941df881c9697122c2654b4980620b5a4e8caa105ca2a524e4c9d115f2272457649d193a20b9c17289dc93a32c2417f89d0851309b414449c985da0b944e44b4780620b625a2cb4515f20bf44ee4b4585f60c044e449d993b22c4417f8af49687192c347c6910d1d2d06098827e820f0fd4137856b0b690416082810f020d2cfe2b085b4967b19443034b3b8cf61afc2f94b398832104c15a4151827200540a8469981b60262329c6530ca31a9c34c46158ca2185259bc5330166080a328c6b30ca12cd6095810d07fe17f435f86868cc318242f7c69d0bdd179e33086b30bcd2cce0558521166302f429e8b2f8bee1a4435746a9897a13ba2a7c4bf0355151613480a90a4607ec29e862f0d7e1aa2279c55f076112862a2854f0b6901e614b8078893b1284203849c89db13b42d184f280f3124c01d82d680ef01e403b8122965b09cc26481aa835309cc0d446978f0e1df433ac3f909920c7a18dc3f90635196e35986608bb7176c32d45df8d6618522eec5df0ce911362ee8696854f0a4c15342a58526113415246118c221ad431346658d6a1842153c44b054d0df6149844305490a9e1be82a6834b09cc0d245e38bc61992595c6110d6a185a594c293054d183e359860e964f0a4c15246198c521a9c30c44af81620042255c4af082a12aa592c0af00210a1e13682869647157c06783b0964313bc21f84f084fb099413e4b1f89b2135456c4b1d8196033c16c4b1b8b4a168c14a8297063d2c6658c8ad105fe2af258cc2ed05ce2b1a089c1130232040a0a7c139029d222619783330652222258bc13104f5) (ReplayFast.packedGroup 6 0x306e1bd8c1311ca006448a83db0542306a60fc07300e2244c4828c0f84de09c40438505039130362b7826086f7231c0f4837b03ae2412221c47f181e24021bdcc1311ca110c48c843b1212053430185df1832110c48c890918262394137826d1156005460687f706f62402221c44312112fde21f8b26888709bc13687f7182a2fda1bdcc1311ca10ec5c58c0f0c16181c2f4865106f60124126849e86f70c0417f89151216110c1bd4c1984de09b43fb8c1d17ed304e0b789071826079c481c9031211304e60c8c1d120209bc13687f703aa079c6098904983b09bc1398c089833079c60c4c1b86fa242a60cc8ab02de241c1378115023609c4136890903d6231c07e80df0f3e1e843d1820d04962dd428987b0920709dc4814c179026082c3f94c1584de09cc5e14c13845224221bdc2ff06f6242a608c025008d303e137827308f611f40c8803b121d3036114818188fe0602605c3551651302601781888cc3025c33082cc980f19840a74c0589f601d41574c0197d2242a5ffcb2912152fde11489008d770cd435d426784ce155c2ff4bf58c5e19121a6c41f056a0d341c94beb8ba611dc27545798aae15e20a5c01902952fa62258b26861701541854be58b4216bc2754bc78a4202ac1c34b9381b215ac1d84b8d8b7a2faa5a7c0570021228e0618557046522861dd82c7064a2c1243cc525015a07ea34bc1370d2d03ae09b805901d6228a3bbc0ab0a420e12360c9d90af51a5e11085d50511166e345868d0d561a7429e859b09b518d62018c030c6a1a4a2d2cb250022070c10144b3969e2102075c4b3005e04dc10f828104a6063c21380590512168c0d5815504b2091c2eb85d50b4a167c2db826d17ca05e40a2803f113200440408bff01d6300442140eb81d61a5c3b9879f0f5a0ccc35946978eee1b0434b86b30fd903ae40087af01d620f23bbc12b0d821ddc1e98b8f0d0e18ec5e3833310f11dde19988a08d8304ac06283bf17262e3a075c12b01d512ce44c8059026e09b45c688a3043e2f9414482810b6e16842d185a50baa175c123825904a612ca359c20f15dd12ce0bc83210966210c3c9884b10021ebc0978bcb0aae030c35944b380b206ac0aa8179064212cc244818f006e048c05186c1180112ce02c81ab02aa2da40bc832103261ddc0c78007006e2fa425981228d832fd434bc7810ee61e54061812b1796155c35944b381460e3c60083ed17ea1a5c3c087730efe1e443ca84b304ce04ac2918bcb0aae1b025fac12f1642100c10786870fc21e7c3fa863b178d1dde02c81ab02aa05141908427030e0044040839b073a12bc1c982a906ea0dc43bb88450f562fdc40f4777980a1ddc5fa4c05825e100c345865d0c620b0423587f11807083c054852303f530063c788410fde11ac2a24bff96d205141da803701a6063c213801097fb02cc1c94bfb825e02f2586c5210a712bbe0548bba8193032407e408593a60bac57782ff1619020604280810245207624b884a8f8f20741e783d107761f1a3cdc795092e1e423bdc0a301791dde3bd83cf07a61dda3bdc79b07a21dea5fac4ab0f0a1e545fa879097f3027c07e4bf787b621045fac9d3092e0bac5864bbb8b862c860978bba914706a410f85a30511226612d8b56912b033412a80fc8ed709bc06681228ea3033412144718b3e15942b48b21085d0d2e238834b11320ccc44a45fb805e17ea238c34b08e117ee244818c88e30cb419788a286970c842e781330bf60fe425e805b09de13c4036831d0636128c238804b052a0adc5a38b23069600443b5832d0ea12e56411832d108517ee4218327105515660988b9481d7030c2ac83bf046a17ec0754bbd89922ef25f9c491031d2fc6095833117952fbe337868c813b032404e80fe97db0f2c0978beb971e27642bb4be9816a048a02ec05d03552f9e14c8297075d2ef603081aa8cdb2ef43364be584360a242d085a317c117ee2fd863c97c7099c31d85e50466028c0db820297bf04641d941a782c2069c0d285af17bd2f860b081ab17bf047c1024b1780c22c5a5eecb5104fd2f6e4ec8b8e817f04ac04880bf16f127464e88a8697b319f434546838d061a225ebc27d01d617ec325467b8cf61a1c2014bc581862f12065c0c9019600425e2c24d17892f5605480bc96af04dc5ab466b8d0619aa34dc403017f2e1c05f45eb8bd61a6a5e9c2e715192f4629585b4979f0b1c185c4b70615005e00b8046979b093c2df827c97970f4c2de8400979316ac1214bc781862f162ab8234978712240c54bc18262172c2014bbf8bae13c232fc65f0d19153e0b08205023e153a5dec67d070d2eee2018b8701792ee60d281ab0986063a5dbc559058e0e8a5dac27b16a32d4405e4bb3964a08125d8c05506192ebe2b583b4975b0ed41d9834507d52eae1558525015a0e1a5d4c18d04892e9e05580bc974b033c1d94ba388ca0ada5d0c43b17162e7e59e849e96ab2d5426f4b9d972a2e6e325868f08052e661fb834516452e5e02c81a8972b172c13e4b938bf203aa59ac05916692e465a1840096ef2a2417989b496cb00c40264b6185e226ba5aec4b305560c32352c6430d492d56351840296a317dc3254b4585560b02351c68f0d452cd625f81a8962f13240d449d98d2a1a22361c64b0d1e2a02360c5ff0d0d1afe09a82888d7b04342ce46bb897a)) (q (ReplayFast.packedGroup 6 0x240428e856f0b1e16344b6898900d209dc45c80e504a124062d6811b06aa0d9c1b882a10762262417e82e31172014c4c1463384e209cc31948f3965e02ea455c4f711e222ac47e48e5890e2d22463c35b06ba23e447d8501088a163428e463382ce113e20e84ac824313dc090844f0b66169c13686331302252c0e781d312ba25ac275893704ee134c408463389ee16cc2d3826d0576253c4c6816b09d624e44af81d309a625b413b8810889f25fc4c588fd1342255c145801d181e075c4cc88e106b6053c30586570d220ae43194121889e25fc09088fc90a300bc0c84121803a26842d985a709d6053c30585e90cae214427b898b05720a744ca85b302420cdc18f8069110e230449588a5804a010a428c28b0c9e1a441788633918201a44ca444f84e209cc463844f10a226040b5893712ba059c2698413083a107c0a686030c0e18143128651089a11b429a88a506aa0d9c1bb897b11aa13ec03a80190c66083c0de48a5930214742b788a5093211fc492485189ee214415d898c914b09bc139818a90a313dc47288f3110e214423f82bb124d214642884f509f62292479c4f70576260a452c01d089e13dc138827302ce104c0a786070c0a194422688a508da126415d85350ade261c1b3851c90a30074145844f027e2144208444f84e209cc227816691cb11f4172801d09ee053c30386510936229615d88a4918f13dc47888ab857623ca452c4d31271221e13782731107124c01d819090a31834166466180a22c9c13982710826059a32cc3f300aa0432319c0710cc113de1388273027311940b34053890e2d1a028c053118e04e4028444b803a10f4221c2a10cb218340a742638a6a0e7209cc1e303d2240c4834047804e182c2f48046812b0c3c03c40538272220c131813906aa307c60988e50032014431986030c1618942f880950896110c0ee81cf0a9a24244828249049e06fc20484f500a61472225c13908261104225891712160d6c48982bb121a12061c482b6888718cc301865b02720d540458c1304de09cc221890b06b6244c2808c0f03da16446118917057624341c4834f06a20e7c1d28007121e0adc20e819112020a7401484810595110e605813884c7098c2a6813906f30d541ce426382720d540458c13120e0a8c485835d06b624544898263181e07b2131c1d3120a0144108820b02720d5460f82710c6616443018bff0c4a245c60d84fb12261fcc28a8b2912160aec48681fb87120e5a09cc139122a07ec4848591182107ee4438c1f0272245431986030c4a304c47280190c1617c404c809706f2306448c84430c0e194402888a504de098c1398249049e12642e488ab120e073c48281bb09f613e427b80a9122607ec1b5863110a212d430048ab983e04e448a86331826239400c860b0be2025c028826f04e2082c1b8885c910f307c09c89150c66180c3128c1311ca006430585f10132025c1bc8c191232110c303865100a2306c48480df049e22ac24f874712160bc44434c1b80a207740e98907120a082c0de4c19827224542c68c11983e304c472801902722454319860b0be2026406d8c0186e20faa1bccc1311ca04e448a8431087a0de4485487581f60982319cc130296239209ccc1311ca00645f4890b087a04e41bdc60b029d04e660988e5087a307c00c85f10cae026415080e305f6242448c858f06f5014660988e50272245c21b86330032307c0a7860b0be2195c43a89151822026402883db05423002608c63310ea220e48a835506ba0a8c485487590ea24244418bf781f609bc13689118b220982443c0691221220e441890b1826239409c8917086e18cc00c814f0c1617c460f888701320d5415148879106242c455863301c21d1c48a48839156221c48088751212304c4728139122e10dc3198019029e181c328860b0bd209bc139826d0f9e1fdc0be888312322fdc17e82e7122a243c2c98c0d890e11142564bf79826239409c8917086e18cc00c814f0c1617a4303865110ea2424443890104de09b43fb82730f9e05f444189191822036c2c78260910709bc13682ff093e220c608488790ea242460988e50272245c21b86330032053c30386510c1617a4137827304da30540c58189123211ec01182ff008e127c441c0db181921d613686330116045408d824710ea03f445580df0f4521d643a8c19120921d609c8c1310e3073c0bb474788960de23a2c24d0fed18ce46381e30272304c0bb41399826239409c843d0876242c5fb891886f7036c137826d01c609844844139982623941bd801904da053c30586090c82110460d8051184a014c128890904be1e8a029c3551826239400c814f0c0e194406d80531212038c48a858d165224644858443093e0b941ad890f12260e941f240538b1e164448c891508860f5c24f40518be2307c60988e5003204e4452826f04c609c4139826d012e02640938053110621c442988650e8a144c06180a91102014460140538be2304c4728019183e026404b812702722294137826304e209cc13685170a32221c3a3887510d2215460180c301520146319810d00a601442f04c1b8ade306c612cbff06f5308e1aa844106b6244c610c54b0a0214725ffc3550882152c28e850112260d6c5ff4c1b982623941bd8019029e182c32b85f1183e026460d837104da20221bcc3791651) (q (ReplayFast.packedGroup 6 0x110e028827103e21fa203ec62700fa2334028869903e20774467407d887a0074028826f04da01f422180710d3207c40ee89690b1e098406d80fb013225942f782e30caa0a8234cc2710fd1110e21e801d04de09b44ac858f04c203ec4aa82e3088501f621e801d00f9189e313843d003a254446b80710d3226440a7860b0cae0a841788069131d1a6621e801d04de09b42c7826101b619ba313c6270ca62564028827104e625140ca884d03ba07c44b4466f980e0262329c58f181917b603a85ec8c7310f43294627887a00740ee814f0c16195c15082fb0c4e0144138827312aa25940f8884d0c5b06544a0462781f616441f545ed89f60d022cec06f03da127e2a6839c882319642ce41b9845223f44568071051609c4139826d01c6093412488bf02b2230c2c6886910aa06e40ab415985ca11f424f415780a204ec137827302b2055c20885d908f6008c0c84595890e12b2157c195119501f60a782e50c16195c150401b80de23c4454801b00fa0abc46281e311d90abe47688eb022a046c04582af0202153433f4573837e18b420842af91de0abc1378c1d11ce08a43d080910f010abe4778c1d11ce08a4137826d0ff61e843fb851901eb093c401407d80de23c400d81dd11d9006e454801b00fa15cc137826d01ea23141ae82ae81eb09bc13680f504c101f62ca88eb00a207c4104826f04e209b447781ed0c4e23e414c807d0c7217b44734639828a00bc008462780a207c427d8075037a189c31c88e904ee084a2b9c59511d601440f8820904de09c4136866f11de07b42b9851311f2217c4338357049223ec07b87b88ae723bc475826f04e207b4289885f0ae608a448288e68cdf07a434c462980fa02822cac5350d3219bc475805103e223fc1aa857311f213ec03a8357037a23ec31480f70ca216540f488ef0f6608a44738851082a109428e47b384de09c4136885910c2093c3da4595887215bc60e88e708fe0a7424f457391fe0d542d685a7023601f428083530f6623ec1d9888711ce15cc0f485948ae709bc13881e911de15cc11488608f67140403e835311fe03dc1d288f503d20b94477826f04e209b43db88630492216a34cc355118a0d6c1ae88f911f6014410481550cc205da337c53506aa19bc46388c48cdf23ac48288e700a207c4137827104da07a447785ed91d208a413b8858803723ac02881f104de09c4136801b118a17b4337886510ba084443681e90a2623bc125886e8cdf006c1bb88c48bdb01440f882710efd006e00d88a88863116c240401b80d223ac00d807100a207c4474843101b6026460e85ed11ce183c31281950a07056c20681bc886323a447b88eb00a207c42d985a704e210c447f84ef05e21354435443191d6022c02881f1041209bc138827304da24144738195109a07b41acc51904c101be607806f03aa23c445488f903ae073c0e988c511da23bc1ad8c1d11ce0d64474805104de09cc136819504ee213c42987b3049a146442a435991de3074473811502360404476805104e609b4474819504ee0dc442942af90ea23ea128c60f02b9025e028827304da2452037cc0f0292025c204843104a210f421d897b1302074c0eb850312d6235400c806f0296180c30586710be20abc1aa835912fa163445542af855e02641bf80e312fa152c1b883988ca700740a7449b8542194c24d4097924e075c4388939012e23844538c0f11b6014400e850303a6053c469860b0c0e195c311866f0542232c48b88c9110e241446b82e511c519be220835506ae237c2a5851d0b1a238c03488cb0d32236204bc939124e00744388c0f029e181c31180970cde0d541ad835d1332265c220850300d2152c49f89930a3a074c2c6896f13361a6613b89188cdf00740a7860b0be21a62037c06f0cdd1a6600e826f04e2140c0e4895b00de1a624adc26f04e207244a7c0070099025e00e814f0c1617c460788c1117a01cc1ad80970132036c137827104da152c0e988b5115e2dd413b820f0fc524e649381d710e224e40e788b2927324e400e8c0f00d2073c4b3896312c201cc1ad84410a06074c0a7895b0c1617c432b80990542038c178896512d216342a583710a3924e64708175119d249e0eb88b711aa006402881cf03a625744b5814f0c0e188c034893712f209dc48c8981122e2414492491989aa06d248bc19504ee06ba48ac19504ee1f3a489c031002106c60ca81b090a309bc1398850921f0dcc050490d80a2242e0aa817690e30144234814902aa21c2484c925120f065449b490584de09cc24488509207001c0e44901829a2cf424d48fd915a221c45d412184161f2a028c05102da0482455c54b0a3919fe1b8839c8cdf09bc1388503039119860f684410b223082320c025004e24944438976824301440b481208c670d9c1a84609841e08443f141218cc20484128c251086e10d4478425192fe10f447e41218cc20144090825112fe05ac30445fd8c6217f2304c27104e6059c209841d1286259c13684ad0a32163c4b9827710120a74402425180a219840908251088a144c31944f78cde19fa128c0510cc222ac09084f7120225d415e844512f205ac49b895d0c6615bc2c7858d12d625f413b814d0c12190412880e500d222da480c4f704e209cc00e82bb057e2614222816b1272059c4af814f083e182c30486570c82) (ReplayFast.packedGroup 6 0xc1e00a830711490ab615685d8915b0c9441048ab86fe0e6a454c39d07360d8c1c948a781a20042451c5c51099221e58f8ad509a62b4a43ac0d9048901160228a2f144e0b8c51948598b8a04b442c4871871e0ada437c4d315f121b626c84d5141d21ae2e18869825e100a433c3250f6921960548b2082bb2cac0ae4863805a03bc02648618f0606b43be485f90a2204a42ec80510b706b43e8485998062fd413d48558a2a146c1ce4853841a1dfa428c1ad0fb9197e32f8402909f204c3f186b3101d21360968bb48f6b04b43da438382620e0a3fdcb8908051dee3bd82028f7304c43da47b795022d0c19f47b58b962e6c19f469d826e0a221c1c38308050126291853c808b011451182e9143d011617282fb1459000e024800300891a360e680fc834b01640d244db8d1a1a7426d47b3904a1fe412588048eef1e740d687a28d8704cc07e4573852215ca1b3c43b12010d661b383588d3704bc34d44718b5611c2206c5b90819126e172849a8d8316f45f64611825618421b5c26f06d5056621c81588cb309ac32c46bb80aa2f3a063c0c7176d1a8e1948b5c87ff0fb41ff46998b861512348c24d114519ee0948bcc8ce704ac5e5428b85161a42326c13d0c990cfe2e5833e8cdf016c35d43f587ea2c8a331c21f04c11986087811900d9196e15e82bf14391956012847f02fd193e1ee864e83f3148c0fc464f868a193a329c5c7092e1b045f8464f819e0ec2319c117022203fa1a6c0b1069918b622e82b48c570aec15f8a288c4f114c0ae43f987f2016c09140bb825a02ea308c3bf171d1836260842e875700e41d582d881d304ac07445f18b862c322f7c5c3025e19ec3bb45dd803219ba2cec37107c9118e28b8396882f109420b84ac805f00bc0c6436786ce118a2b9c07509f615ca2c8c489031d163e09885cb0d8609fa21bc43702a1113e22783f70a2e0e6a227c3f7072d0e0e5bd853c87030b9423e86730bba198c32a82cb0006193a1bdc413089d0c1e2f4837a860b0e0c1c08307060a1af22bdc447164d138635184e08a0706540ae44638a02118a27cc48705a513d62de857a89a302ac2e2821117b9126e23e84390935110e27c8557037d11061e7853916f62e3a207c143028205da206c3ed07960ffc204cb7b0a71095e12b8b7286d7173c59f4359810218ca1abc02102b90d3e2f682c98cee18aa157c48909510a8624982d88087009c1768042851f0e740ab85d30b6906ee1f180cf07d506e61f183eb019e0ed20abc39d0a4e0e5a0a5c02708fa0bb416440998a662ff203ec15d0366188c309401b803601bc03e83550296007421e828f02ae22c445388b500e2053c301860b0c0e183431285f10ca2026407181b9117e06fc1b584fb1179055e157843d003a0d540ab88d3029e01c4301860b0ce217c432b809905420d541b3837112de0d3c4b84157803a10f41aa814f0c16195c15085f10c06177c30682af02ae3074464822916be235c2d6811b06ce0dc41d880530375055e28c862505160d54139826d00e20264071837106ce265c27d81bf037a08a412682491252055c42a42af887a00744668949029e182c2f8835701c61022147c14b00fa006c03781dd087a0074147843d003a0d5431c860b0cae0a841578bf711be06ec171865311ad0abe00e86390c1617c4137826d055e0d5c06d835888130dc44aa435786aa0264039836712a50abe038843d003a0d5402886030c16189433885f10cae0264150835703e20abc0de435786aa0d9c1b8896312ca0d3e1e285ec855f13ec2d6811b04e20d9c1b883b1132e0f143f6428f80a222c445388b300e207c40a786030c4a06f427d8367117906ee46f82fb11c5052e03e801b00de01444a588b711aa06ec0f8895d03ba23540a5896b12962354038801906aa182c2f8809901c60dc44be41bb803201c402881bb055d01f600d806f00a2167403e894b116e235460e801900e224941478907055f0abc301814f081210140de861102b50abe30786250a050a3e037894b00a207c40ee895c83773074484407d8b3a006c0378051003a10f403e88b1114e01c40dd88ad03ba22cc0f8814f0c06183c31281bd081a13d427d815f117a008445c826f04e60e2415b8351083a001c0c8422f85ca230a0ddc1bb088608ba0ddc071087a00741ad835d117a22fc28081bb045f077445941bb80a207c40a786030c1e189432d81bd0376103c206815b02be05ec01088b907120acc1a78303073e0e9414788ba80fb09bc136807d045e23341ae85ef12a908be03e843d003a189c157822f06ba0d5c47088db088214042a5851d0ade163c471847f05f62e7c0a7422f80fa189c157824700a209bc138827304da13441ad8591133a265c22085010a9614740ee825f12ca07c43f087e30f3e1fcc3e5822f025217140ca8bd68b2310f400e814f0c06189402881550b2207740bb835b00e2014422086610a96258c28e81f109ea06f2268cbf711bd0abe268805108a610f400e81dd119e07c40a786030c1e0abc0ad44d1887a00741ae814f0c06183c26880fb03ba0144229896503e218b40ad44d180a210f400e814f0c0e1944123826f04e209b4130856f03ba16442c78965133e07c423f84990fc21f8c3cf84d309a208bc0948bd68c4f3074137826d11920d7449485ef81f6244203ec07d183a247422181dd123d)))) (q (q (ReplayFast.packedGroup 6 0x124461885f0656267402485ab107e2564464812f0b822354201868b0c621a1c1f684b10f6a099c3bd85210fad20fe0668255038209023bdc1ad0e0a16bc0248217132e232446a88550b6616ac2d885a30c9e22e422f842f098220fa246c04911861ddc093885f065623243bd82110e0a26742d78049042e265c1f685c110aa16cc2d585b10b4612c41e98b8f0d0e18ec4c68b370402080c3eb845f022e14842178267091a09144ac477b80921dec4cec5191315265e0a1814704011dee0248217024e17042d783d3171e1a2c34385f50c7626343bd498f891a00ba4c6c1b703821a444ac47d78fae06b4405432b8732012419588c31191262e40a81ad0fbd25663fb81ad0f99230e2d184c68657012442a85b30b5616c42d184b10b5e171c09784c710be1834195877711aa100c34386890cd21a5410b88b9166e050c22f81c10386230c10887cf0e0a1fdc21784c10916201c5d882a901320d4c4a0885d102a256424b85570ae9230e46a812f0b8e100c34586ab132d22b60d6879c865701242d184c70c1a171c42a85b30b5616c425885af079a02445bc868b0d0e19e4334821711722cdc0a1845f038222b40d68705085e1304403832b17620aa404c833906c122b63e68b810f9d18363ea81ad1011131e10a869c869b131430640e981222de434586890bea157407481090171012642a84bf00921c7438f8b6313160d341ca88350f22210425f8697102204b426488290b960c9c201868b0cfa26345d587f0869b12fc42084bf0f2212fc42385c3099220a409784c7106a26743f8820f069a1a2c456893e898f12fc42384c91052130c26385af1185262e024898f072e12fc34b8811099216bc4c587910fe202a4105869710221e4441488410b9622b4590498f873212fc0248791097e012442a84c3098e13242d78841108e20a4461c98f064e230a4dec1c70481267e3d6824f1091267625f871d0e3e2d8c2d788f693370f3404883fd13332e1c05c48fb819a095a47bc21711ed0d363558b0c809321540758049101e0d3426384c30bef14244bc434d8f1e210c23584c70b92132426185af025a08441a6898f166620ca1a6c211025a17243f780a911f61abc2fb80bc8093130c263885500920d344c4c509130523de0b08988869b01242e3819301d623dc42a89990152266c2d788550992131c26184bf01d6064c47b85c70a7e012409788e70d1619f44cc899d0856201c5d5880b069a267c3d181330022012c19b8b5a933f04bc473868b0cfa2eac40580a90bea0e54404809101712676054842f0e0a266e1058b20933314fc02c85af133214245b1498d8b5e26324ccc00b0df2058410e8bb903820802024c5c7032603ac47b84c3098e132442a85af009204c4473868b0cba1aac4cc899b11f61e4a4cdc77f131e1e1c3c9878b08d62d124ccc19301d623dc02485c71336261c432899891f711ac47d499b90aa132426384c30b5e263c1cd49998262239c34586ab130e1fcc4cbc46b0a75265614c82950e26264e04c86f8809303ac3c1885501d6204c2648807098e064c47b84c30b5e04bc49f868b0cfa23b4405898f130e01224c7c16101660ad41038505013126360b0821d1311262e0b0821d117120f64a0883c9313071410049878c12305a024c0490fc514160a382990a0a10ba4c2c25b0505260e36386c9085d25f63908723085d25ee385870d085d25e638c871b085d25d60e2820292e304bc0488b8916f125be1e488208b2f0c8c410453f828a050c0d2453b8a7e165c29d49638b7a258a4b6c24b12cb155c2bb4963879e0fea4acc3c90796209241fc80f100e2014406812f127e2fbc35d483992b20d7a335c825105a0c8c41c839c818f031c33586ba907316ac25885af104a212c422882d0b8604bc201868b0d0e19f433488ed0d762ec41858839107e0aa41628345076a045c1c9430d80aa02b41864799865a0c9c3cc495f97b615e2186c2ab0a4a0c324adc39b129325241ce4959867202624aac5bd1641205e40b88270646207a40bc32d102d254e5698ac905762afa1b2c3650725254612787aa902f0c9c40b4949868a02623dac7cf04221ed4123824b049e1f343ce80cd048206dc0e081f90f9525061ef8ba491e723cc29c493f8b86100a49cc209050524a60e08b36924f02cc1034919876a0d8c1f544f5824e16e41e98bdb09e90e160568384922f210c10787ee922b0ae451244db8666136a488c5a311bd012605485c10d662fec26c85f70d5e0122336c0a9119d0c36336830c921302a446b49078c5628c2482c13307f1240605588ed167602f247fc8490f5a23f61e9824f0f6d23ee106804891f3058410b817691ef23543ec84c90652209a315c62b144123b605588ec91eb070412b41f9815207e2477c5cb17220cfa31ac5c30c6923b61558521070d23ae322833e8c6b04bc31a48e78b8e100a471c79f04921f8245ac46b116923863c1877d035a1e4226dc46b09b5237e10f869c91b70c9c3dc48d98a46083c29e44db8b8e136c20148d586620cac46a885c91af172c59048d58992205a469c52301522cc2467c5c706662c82466cb19138a26ec17289bc9193203c463c1ad0fb123163e782110ef9230e35987f0917f087c40848bd832a293245cc0b3040922d62e0854484a30944301435788b20d5a458c5a304421a72452c24f0d09) (ReplayFast.packedGroup 6 0x1c4c3888b7c80531bd43798b7c800b012400287db012621543c8802901721c7c38e84c50982141c21740b98d2e20444208829025a12c42e58087072a20d2014c0050f22024c42a80e9102200a405c871f0e3a13142608509085d02e642088290fe2082c05485cb064e2c82014c00501d22044024809310aa21043c88029072d021e19382ab0172100a014c21d0e3e1c742d985ab0b62168c2d780b31172117c01484c112ea10ba014c5a30b6616c42d585af043a22e422f8155166e02cc2e5882f025a1c7c38e87db096220a431684cb16960154193809908f610942018339010e1a2c34383530cf2187433481a3061600a434f8010805300a41cf810f02660ecc3d683b7170202445af835f0c360a742f182ca81d322c404940b997de2ec2053c6bb101902960ca87d08127001402488551222029c3c880930d8e1b240524093897a1e1c3c7878302621e4c3be85ab0f1202e404987950f0a0f2419283ff0d0e19a418586bb058a25043c640938f0604c42e183cb07fe1a2434a896d01261e0205cc789097a1e1c02a878f0d8e1b245be8773017214343ca40b98b862de434486950d0e18741e687830b5612c42d788fd12da08241068781038e1dfc100820302aa045c0d181790489029e488800500922154053884701721c8439180a4817302e43d784bd1056210c40985cb025e1f742d5883101d20d2c20188230d0e19a418586bb058a20f2074c8131096024c400855704961b0205cc0e910961c8439180b881d31c843918b7d0a1e210c1e98813049e172c09780e91061029e053829f8a320e72109c299052a026438941c5864a1aea0bec519105d02e62868b7c814f2444002804910aa12c42d780a71082203c38c871b108a12f42e28211025a2df441383f30172024c3fe824b04f6191413385230a421fbc4198217016625d205cc80f025a08442e288450fb21eac127827b0c92192c32286ab0c3a02e43f785230a7102e602a85ab096216bc10b81c512ea0804051811702aa19640d180c302f209143fe40a79222001442a839d0172084405340b9873a24440028049065602e4099809f02fa103425e83a1009204cc04f817d10aa001405385c307da12c4156829f0df2084c37e42ad8b860fb437b86fb0427148c1258212853f00140248133013e05f4246840c82fb03340be40a7814e204205cc32b073a2444002804910aa0a7c25e82ad0fea20543d887df105a09a4054805501710cae1ce8911000a21542d5832b107e103425c84bb067e143c05f433f8b5e129c2d5883f0b860fb442a84b1014e123414c82950dfa02641258713067e14841338644894f085c4cb448d90aa0292206c81110921ffc12587b707f30f3c41043a18cd61f7a195c39d1222001402488550b5e0a7c25c84bd09760cac40a87b10fbe20b405f821704ca01544ba80a30173205c05c432b90aa0ab605388fd0db61b64052429f91fe204211bc4ad09d908ae12587e08427099c4754093819a0954049420591fa1e7a0f9c0d5031907be37c86f716f905ee08f806c827b0f4441040bf8e4a1c9c21740b98b8604bc1f6893f0f721fec34380dd0bc9029e3808705014b143c5be4093897216ac1208243028e071c0c6800b16f900160248911000a2182047c48d100d001605f832b0a260124206860d1192133405c88d5026621542d985ab1316129c1e5800510ba2ca424b829d15fa2be40dd83e306220e5c1fc838b07690016024840d119204bc05c88d50b8e100c306898b000a029c04580a507961a2434a86870c3a04cc1f684b1011e1ed4134820b0f9e201c02a85e5018205f44ac855704ce07cc0d1822b0aed023e024840d119204bc05c88d50b8e100c306898b000a029c049808f07960cac11186870cd214d42d5883f12b2155c09e824b171904f62d7899703de12c43e787050dfe1c0c10988070b4a18dc5d880230559029e0528049081a232409788d50b8e266420140a5800a012420688c90c1a262c1e5832b044604bc05c88d50b8e100c343863b0d1619e41f6853510aa16cc2d585b10b4616bc08580a3021202a405580a5014e02dc3da87d7132e20fc101820512b206dc0e2845f0aae08dc5f1813d04ee1f3c3828703042605ec217863709821764316829f10710016024840d119223542e3800510ca1ed20bec5ab04aa1d444c780fc800b0124206898b09b62324306812f11aa171c2018b210092103446483ed0b8e1a1c2d580b9107e25642ab85af0656088c4cb8093011e0f2c34486950d0219a431d88d5025e21542d985b10b46042c05181090156029c101820517c61f5c0db81c508be092c11b87cf0e0a1bfc381817d02f610bc00284c10cce201c15a830b01320ce41d082cb092e15d226dc049081a232446a85c70d3502e605c80bf8a2e0caa05cc0b90a260caa05cc049081a23243bb898b0092103430685c716f21a2c2fa8091025e02e428587b4817302fc10485c716f21a1c31d868b0bea0244097840d009216bc26d80a30171142e05480b889b7263410140bf8b8e02fa206c8b106570124488885f119204bc195885d09620e74285898b092e136a204c12f08190cae024832b1222217c4c387b5119204bc29185c111aa102449f48c38d5614e23e9c46b0a791ed63e581ad0fc5129e24184a68ef7155c36046a380aa23b427b86a2891b06b43e9432b891a)) (q (ReplayFast.packedGroup 6 0x108c20d847884a30bc4128430d861a1c42205c81d108d101620e841508f1076e29482028387070c0ff41d9819603f20a7cb7d09d5007e1878b6e800724dc00f898100060764202814e83b309bc5b48c1d12ee0bb445b40038006257400f85b3029e102c5f581d8829f24dc001895d03b609c4139814f0f95102e49b800312ba076c13881ad06cf1fc4105879083b70144137827104e609b43e787e3080a07c40c581891296109448141d984e209b40b8c7e5100a0834411400384de24dc00f898103b62da460e88b712ee0bb42058171000625ac0d68273031611ec0ec836711e105c649b801f130205c4269817512fd05c6136801f1302076c60e88b704de09cc0c58b6912ee0bb423d85b30b4e20441b384eb02e223c2001c1ad0ff2092412580028817007c4c081db183a22dc1378b6912ee0bb4203c2730fa1076e00f8937124a1014203896b03b6101c4b5898103b223c45a9801a880f09cc13787cd0452073c4a5401f926e09bc08a811b04e609b400f8247182a249420280970f9e1f344ae82290492252c3ce81cd839a2174037401f926e3054202827104e609b400f87cf0f9605d44ae814f84161df200fc93712d63054202805104e209cc20587cb003e07644ae81d1080d007e49b8c15080a09cc13687cf0c8201440aa88f102ee0054104814f003e088c3be88a30fb9102e028815503ce006c0ed8176829f24940288405029d101e0f8894a880b01440ca8924861b09d437f425185361a8417982ef13c105fe25b830c81c303844d180e3135905761988872829f053c203840502ba05fa0a7c14f04a2180c20585df02fd0946128814e91cf175c27548d587a604ac5c648c996fa13c245cc1d3166d22c60ea8240914f04dc140489d84120a1228ec41b085a147243dc297088a21ea22dc45b085d0c5e18b83190b562f7a06bc0d9175d034e06b80d30021158e2b18567085d222602d831c910b0034050487b890e10ba43bc067005900ae0158031063506f627d81bc870f239c5ec838690e7171c2004867826223ba3e9c2710a5216d2150c03b054113fe23282b4847708ec5f944fd89fe13f42da46bf8a421f4a333c5c902620ccc33345e78baa088435f414b8086179c0a548618baa1a7242fc5d10442261242ec03f01f912761088b4080a704cc19a805b00a601b2001c49d0bd6000a2c9c1330d86164c07f445b80120b62029c33500b619bc25e831b0b9e13bc278805308b612041fa485388c216d21aeca87153a0d744f6483d896a17fa41cc41f056913862d5859f09d511d62e0833309c111ce23a84730ab51fee09886668d6b11dc2ecc5d309e1039603980711561038607080e513d50e862ec83a08573254c35a8ac505722b2a3ebc52d11ed07e610781f88f8712dc5d847bf8abe25021f9c53311710c161f98304888316e422047bd94f629dc15d8a748f7702a45a8477593921dd417882f905be271a3dac7b50f760bc417c89ba8f7726fc17f8abe8f6b2b5456382f313891e5e16f8abc8ef304bc4cc477780d213b216ec2ef05ba2a123bac77505c20bcc5794775939e0b6c4eb476985720afc572432391120cb4191889c8ea30e24339474d85ee0bf454346a595462a4415d8a8889bb137413f44df89be09fa2fbc5f7101d137635284dc89a304b426844df8d4a137a31bc6371021096e09b825b16e118a616d8a4a86d30da4314474b8e960cb4199874c8e971d2c1978768898313045a383528e3710ec0a7471385be0bc454245979112165c41446738ce60cfe5438a8f05762a7a094c129067d1c464c387828e07050400846ff930e214c3c9436586ca0e6a35ac953057e0af455d433f86960cfa31bc6370f591386473846b09c109fe2e4827e8d330e4c1cd44df8b92137a346c5f517f51a06289829e8ce719cc15e82bf150519ce54582b9152519ae21f84a88ccf2e6c5a0465f826218fe2e58b9c8bef17dc3d544dd8b92137231bc2490ffd17de12487fc83e708fc0f98b728bc709243c04129869604b409487788bb31764125824f0f79176643d82490f910d1e1ce83470735122e339863f17890d26069834880fb116403e42d389160c4416942eb87962e32042c9d3010a0bac18082fd15e5057e010815e8b630dcc1ce450d8b721ad2283c21110cd0e0e2918382838f07040e38240870717141c1450589b21a6203ec02100f9136e1e9895e899703343468240894f0354453448d8b9209ea103c20302d6081a206c65f05810f6e0a3808300210e863df8873049a22121afc35f0f86092c3dd435f91fa092443b434986920ed21a9c05b06310d261d9834907d50d2e098812b025e1dd219fc797024e1efa195c3db078e2242193ca41032a296a156c5b30b5616c42d182ac805b00b40158122859700dc09142ad88be059a0f7c1c104ae071e08b8202834712e4256417b800e0282074c5b9079e2e3a05fc21107a21eda05cc11102f5024e051820680930efc06286ac80530a645c98766800b024c00284bb097221542fb88550126001407484bb097a12e402484b1072a141c28880b9130625ec01480bf025e16f404340e990aa024c00280e90a1212ec25c897881d321540498005097612e44c484b9097a12ec1118477072e068c20786970a12144c074842f03de02fc38280a9041625520d1c5af166e02cc3168505072503a6193897a8173) (q (ReplayFast.packedGroup 6 0x1d9437486d104a613d40468adf15ce2bac1c083408203039c1b8846f060a11bc04585bd085610642138421052a260c38b812f0aaa2e3c5c68689048e1a542ba85790e121c7c33781330e1a0404163832501820e8a073c35506e2039c237809f037e078450281e7027d07862378304837f0d3c237842b0832002c2138421052e0a644c187230e2e04fc1de81e1141a282c4f989f909f606fc10889e70b2206321a7c46f03aa04fa182c3bd079e1d2209fc5bd08561064213829308420a5c4c18717025e15541de8b8f140e282c4f2868908961a54172857481cf0d5414c837701ce091c0e981dd027e139450689f300ea06442aa834f0885064646a8b8d025e1b1209fc5bd052a0a5c14c8be7075a045c2d485510726080c46a86e70dbe1b1437780ab0a42083c09788f281cf16f414a82970532039c50089ff11a2280c50283d3078e1b145f383ad025e030408b81190b5215442d58393063e1b9c18286e481cf16f41f68293052a0a5c14c865109ca28345038a0b1412039c11381910d8a1ba40978555171e1a1c3448695027e15d20c8c29514120a5c5058293140e0a6450685bd07da04ac5c786870d121a5409f85750aaa1c5a09fc8dd0ae211f421c82e5089627940ea89f3027e15cc22a84570bfd039e14984e5140e16f400584270caa1b3c370873f025e031412786110b221a240c8855d0d2a279c07386150c2d195614b84e514160a4c50385bd0016109c126824b0d8a1bbc2c8812f07fe064434489e70d2a08a430b89f305ca075422589e48ca316f414a82970532035c5f383ad021e045c2d4859f07261944126824b0d8a1bbc3738705015604bc2908285041223ca328c5bd0e821b3c370873d0a4202ac097824f11e6227438246278b9616fc3b64621866e186602d831e8c2f15d42ab85550e7d181615587c28bc31cf406b875e8bbf15542df8576823b04742da45db8a5208020dfc075045206fc30c8b5e8087005402145d58baa0a0a200c1c1040207fc2d484008ba30a5c14c859f0ba20eb43b3415f88b2057a2e6c73901321d82063c3bb018d13961e384e50de1164607587048b13043c14243fb8b860fea09ac13504b221722c0c21f036115e624b870884bb04d412e8b708a830b9458244e589ca1db2288c6df01321b9a272c3bf0ecd0f1e27283c707a61d8a272c6eb077a1ba2264c24d0af101862648295052e018418f44c3822e044408044a188561064213842112f111be0678be6883f018433a41db8382076a0a7c413083e11bc0a74499909623f43d74483843224a20d5cbbd0c5a06aa23fc5890b0216d2239c33509d911862308533056d11b64d082ff1181114e125857888a3016c19a806c889b0bfc1738990886f14441cb4433890612142da43a58152083c5fd4311819604cc091806d00962c9216cc48309122e5a169c18709862e5a148c2e515990a3614684d910dd0a3657b84d515fd01e65de8078841b0bc416f8af0836b0d241f34041891201020d8c25916cd060602d805705ad056e2768005095a173c278413b8b4216bc27840e5832a025611487cc808316440c58033035500d602c81aa804b016c25e83350635008e00284ea802714cc493400185fe2fa41768aad05f22abc0098025012a00ec52c843306022acc0008a6f09a60a440728a3e80032fa417f803515560bb455680950076296423f8023002610cc0008021147e05a45378a1709a610dc301860b0c0e177c2f486230ca2060402081b50932089c06d824904ea15bc1308aa8806b0bfc17c8be9155e0bb45568095006a00e4001894d061e0acc1c7806b024500962298451147e0094555409597d20bfc537813b147e0bb4556801305f22abc04a8437142e05bc553815b14b2124c03c831309c9056e2698453086619540ca86170cca1134310815b08da08340d840958026134c229843305fe0be45f48aaf05da2ab430186050bbe176c226865508da296429a8079012a0c0c555802111560a32148c655032a185c33286268277004c21982ed05fe2fa455682f9155e0c045598a6f09a60094555845101cb05a450b84370c0a113423685350cfd004e5f482ff002623dc51f4025861e13fa009cbe905fe0b4c4f8801305f22abc1808ab305da2ab409d8473006a0c4c18882d700f20e9420e8a5901ca2ac415a802505222aac01085e10c360b62239c2ff17d2055423984a114b20bb4556849300761396596818c89430bfc5f484a1155629bc32a81950c2e19941ab44a197d20bfc17c8aaf05da2ab4187847285a70bfc5f482d315690c4601a831305a90b6632a8a6e85a72fa417f82f9155e000c4a6830115660bb455682d307520c4425082d888e70bfc17c8be9155e0bb45568079066e29642668a6f032a195430b862103650c462728311066d0b4e16982d991e20e72169c54105fe2fa41768aad06022acc4a6800311e20be455782d307c6173414b85b5091e0b64004847291ef05b455a48f185fe2fa41808373156523be0b081aa8bfb02a42fe81f889bf082c0d684de91d7082c5ea4655832a19521fbc3f717a11a0e09981008803045c12043a388021a0c1d148b78aca26f2439c5d70d39217610a8280903b087c14042cb831200cc16542f785ee0bd44e741bd80ea06f2388c48705b11bfe23b84ec857b2b8456e82bd15b51906214841b095911e62d48392882b) (ReplayFast.packedGroup 6 0xddc28e4297828e050c10d820103fe1684142c11105090a5629f86f28527179c0a38141044207b428b888483eb051c0a180a303ea1bdc10b81fe850f051c0a2826594e208a4529425d846207d40fb86bc846f092c37d42278db2092437d42138a32097444241ef8b52168412985890481078629188c28233090411e8491005d04062a185490b69038627184e909f9031606282dd152e0b6c54440c5952a2a741718a8680eb03844f74061897a1762024c3b5075e157c1f54029816614cc454400f93622a1417f8a98801712840148101001e1bd400581ad00c1003e007800b0b8e01242158419084e10842c88061000a00d40b086f910ca260a030c00b0092199a007c0c5001700a428b800b001e1d7414e874e801f00a42a4800f0ade078411180490832109c1498295095a008c3de400f8052144c393400b8052088c08c80490856003c005842705260a5414b829915762af456081ef03260184109839f01ae07240c78aa714ba01d427d870d0c9a0aac30d86770685084e0f78061052600a41118049052e2af43868717058e1c220f7c00b084e063408c842102ce00a41118049052629745218a75032a1bd20f0c54b0051046601482190231069e2e587fa82331c7c08c80290a52153c10986c9015604b437a802908ee01241498295017a17cc334866f0e1a0ae415583210f85046601481018d2e1c12074c5250231012602486c8818b0a5414b832106520ccc1a987588093082401488610e0a04b41058049018a002c213818f00522184382842b0832108407481010dfa25e437c871f0e4e0ccc0d3824b0c7e06b437a40e9852a0a644c98396818b03a4062410180520e5421b40e98a2600a2062c02904122184382820b0832109c1498295052e0a640628069095a2fac2d580e9072e040404c83e3010a1cc2074c517005103160148477084e106411b4049850e082c02486f8811b100c343866903890126014852901d20a1c1328299052e035c104829503b607040f780a3022e047c2ed8161011a189c062831f06760122062c02903b6045c0e0800b084e0c5a024c7570eb20124372408d84120a1c07480290382176c0b0852903de0a5414c8099025a0a5c06b82270c4e02343968763010e0782046c0290a5207bc31381c10bb605840ed811701460a6414b80d7052a0264046812d04ca0d043b6855506761bac27280c5049e179435b85768677002c213833a868300a429481ef0c4e076c0518265009200a40e085db02c2076c08b800b084e063411e82550db50cee12a818d047903a6074828704161be2074c287041604b40748209005207040b085da81d300a407482950532026423143178b562ea2074c295052e1ca402a873306a6009407483210e6e12c434087310c4e1cd40d68b55092e1ce2182c5bd171d0a1e104870504a6175401441e1852e0a642f041918a4606420dfc45313b22a020c8c20f081104fe14e828c805300a41ce411986760e12080c29705320ed40dd83ac80531a0401440e9852a0a5c30c40bb815602ea073c12f01d1037602c88ee816f12d423a4087896e021a046c3f107de1d7a014c0290941013e1268b7e8053023436b8771025e170c014837108de1d9c0278b8f07761d52027c68b0d5602dc104821103621c12014c08d0ee21b5c37883710b860a5414c80290b221c14397826b01ba1abc05b820f0e7202643b080ab01ce012402780550eb62c6c26340e78ba2131a06ec5c3025e0a5414b82990d1e1844435876706422f9c1d683170182045c2d4875b0cb20e4c0558760816f170c14a8299016d00a62e1812f052a0a641088029016f14e42f885230b9900a635786b10d1e190c308827b005209243a1408d82020dc40468591026202dc06e86c5027e084422086e281bb0a5c14c824f11fa0f4c0c882110aa215541d686d0816f0a5c14c86ef049e0f4c0c885510aaa0eb43b2408d81ce04041b885bd052e0a6408c83ad09ca0234382834b15021a2c34486930d561a5432180b70dde1d9412785de816f02dc362813f042214e205bc24f114a177c10886d0811b0a6414b83ad06aa16f41f6808d048e06fc2d085d7016e1b5436886c50d961b4c2aa8611049a09ac25a86870bfe148429182870d9902de2eb824705320a5c1d685bd07da04bc5c786870d121a540f0824d01ba02dc3b2876f0aaa15d424b8752816f04bc5c7868b0d56175c2d080b70be214ec29c8523050e11ac39b4287852a0a6404c8215038e1cf205bc5a10412083c05b82870e56071c39442878b4209ac356804f00aa2c6c39d81c70e65078637786dd0dd21bb409f826b0aaa20f20dfc6db011a091c0058427049a087c142818d0dfa043c121411982322f9c27286c90aa20644123859f0b7a0fb42158419084e10840978b8f0d161a1c34486ab0d2a15d424a81bf049e1c144be85bd025e2e3c34586ab03c224e429c41e18a42148c4ca41bf8b56154437786dd04d604fc29c85ff0a6e084425a84690e0a239c376413f852a0a6429085230a2104662d585510b5216f41f68295052e0a64060811702320e4c18f81bf07a61b1437786dd0dce1b94097826b0156148409f41bf852a16a414c81170726043c2cf8551032206fc3828a81049e1a2c36286ef0dce1aac10885f0837f091c143413f896e1042046c293052e0a640c885510aae15542a983ad0e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x7940b4814100d6019419a839b095a07d41ce848708fe032c18b844106c602c404443478096089a194c34707160ca2258c28703ee048a0fac26f050e048c12285a90ad215940fa82b308cd12be2b5887485270d441dc856c818f031c4838915145503460e8824501aa034414944a7805a0132249c271022e047c05c800b0bf6124a188c311056e14ac11844a182722cdc5d14493848a0982247c1f70735068e2788855034511fe130866310e5076e2cf81da88df11bc1a841b5836a00421fbc3f70a5e07d223ec56903e911d60ab835088e30c4415a446f8a6214b40fa44638ef221a222fc193052a06160c2834088bb124c1a0445b868e022205ac00701690e461c8839a847308e409144578a0a18d222acb370735114e08b82870595113e1f9839a88870ee42564441802208fc01e442d8b4e16cc275415b885a056c15a8437890e009215ec2bd0ed22ba415d8ae2886700041438242885f0d1c34c43e58b9e008a024c04907c910861b5810707c5038622284ad094a173c070857d084108d60008234885b104c20e815a85670e3c159442b86f6059a213c13700d908d611a824288470d4c0b3442186a607d203dc07b0021106e45e8aa0883307dc1c9441180fe02d2204c24b0f410fd60368661011208fa170c9af150e0b8454243f18c5a19ca0a9c15309590fbe2bd837d09d90f6e4e8871315320b6c54643c986662f021e3c86b168612721e0c13306b107be0e0825303dd06a60c180d5179206a21dfc4e901710ef62e188d9165e0e9201bc03702450eee2ab824d11a908f610b823c85af0b5c16a848f07610ca622783288623113c18840e1889e0382080c44f02010ee62278432870b113c23f400b889e002a165c44f05950e062278876805b113c016436d889e1f4a1b5c44f06d50a3e227828e86b3113c3b54081889e02021a9c44f08bd01de227807686a3113c2da4123889e048a1a7c34f1122225c1e0888c869f0d3c1e583b911250d3e44783bd11150d361df83d311250d2e05480be815f077445c405d91f205843eb8153015e08dc02e42858a4a0e120f7c21503de071c101859f05090d0e0f388b08683145428481f4867704b42e288d2865321dc00843278c061c6a192c30115190c5e06580fe831b00ec249818c80c311dc030431188ba214a005c00b0621053e005814e80bb002c02e42c78016244a153c00b0ac5034e00580d283b3002c0ec42998016232214bc00b17650a4e0058702850f002c25340cb8016032a12ec00b07b50946005834c847f002c5a7423d8016169211bc00b16c508d600584708463002c5c2422d80161a9a113c00b16990866005855a8427002c59241f7801612ba008c00b002107d6005842e83c302ac46b41db8b5613c208ec11b023906660958198838716fc229419f864209420cec5c10d7d066e10c81da815f02bc0e141998b7a136a086c1271335033e2608888819b095426540c78cb618aa05fc2111145024e1e78652802714041ac400d824e1432004c20b10b100060068013019a014c06680130852002416b87bf00020a540a181450e0e1c2c38a82c714c2291c0ca8a7c801b004c38e80bf0002024c38087190ab2192c3478131019a1c1c0ae83c907761c3c38a8b9900260334216800d07ea0f7c067835106da1a0a000c70700260334000871906620c9438e80530e1502fe00980cd052a06b45ac870080030434034800b028e0514066823f0df6000411487070852106c06384cd0952004c099842d084602fc1f083df16521c3c22d829d135229941768a6280031c1c214841b018e13342548147019a004c0998199017e0f84594870f053a2adc00089b8833301a4086c147028a033411f86fb018e004c14a8b59050e06b438040c78026051c0a280cd047e0a5400484290df61c7402987190e160b5c38387bf018e1c5205fc10502062c741538084812703345ac80138026051c0a280cd047e0a540a180bf0df61b6438c80c30256043418b8a39046206740cd81990dee024c14b870083330a540cd819d07da09ac12e85cb033104361f686d90256051c0a280cd047e1bec061829504d6089c114822d0e020a4c36387210b86043410482150dee148c0f085fd033e1802086c0cd028e050410981ec81270fb414a826b028e050c2e585590c96191408680930bfd02fe14a8147028a033411f86d90e3200145ab8701044e06b438e842d083610a421186c7017e25f410e86b50dee0c8410587b8817f02fc383419991321c02009c0cd11321c640fb83ed028e0514066823f052a09ac0a187010db2089c09885cb0186248451a8a57124629440028199035a1c742e781f5021a18f4325823504f615440f885b50dee14a4009839a83ef051c0a280cd047e1bea066c299028e0514194872503ee08dc127823d019a1b620fbc1f70e4a0ca4216841b0852108c4c182170dee088c39082090b7e04b419d868483ef0ca439285bf052a09ac0a38143081e11a4363812d0682176c23b86f70e3a082c25a81ad04fe0c9c26e8a37126629ac322857103ee17fa1a0c6c70e4a0ca40a381410e42084419381ed049e147404f86d8864f0a540a18145064e29ca19dc1e10c910ca614c8700843b051c0a1821d0bb50c5e14a81470286051452b8a6d032a28f211bc2370e01024e28f809285bb04dc40e4299843e05040a381ed0526) (ReplayFast.packedGroup 6 0x1440a1806110e6041c068815302b6203c40a8805025e16f420183cf0d1208f434a805700161e8c26487f7038e0704249820282b712540aa80510286018425d812d0422212c4218823079e06fc4008929038e07d4029415380aa12540aa80510286018443987830f1e1e5426d84bb037e1e0449481c703ea12c2068c14f172a0844068414f8f1e0cb43c2410787de13b4030810714f20ae4222815a820f008c2768417018205940a1881710f60092068c80f065a2012060c023085613b2011c05500c2113c01140538fba210c4158087106d008e02984ed00c20c84239877702ee0a94207805509c210b4439830d004616dc04e80b1909e1e0a04ec321061a0194035809d025a027c065812301462134123827a813b1e3c3c281f3031a2332011c4e1085a008c23887bc80a70154030805302ee113c22484ad09120cd403484e309d20c840308873061a0e7406880b1040a08c4427812d013d014e02a806102ee113c030805510e6014c3c1814f109d014e02a8061081e112406085a70b4621cc18681db029e0a3c1cd8053025a027c099809d00c6041a029c05500c20e6c0ed88730f1e0234099864f00a609120a7c153086e205a060c4170531015623b8055028603040a740c980d6019409140c180aa050c1bd85d302aa0144252816680ab11dc030817703960194034806b066a103c0d185d310e6053c2548153092a121c244848506da01543c787d9101e209c42287ef0b7e02a4105817f109a20cc1ca82470982092c29384210ff901561f682190f06201c40287e3102a1f3c097805512c609a405485bd0d0e179423186690182022c0e2844103ce203406483488433172c5e086870cd207cc10c820b0f961fd43f387e50d760f3c3f681bf01a60d0c3f0421997821a2434a8795048a136c0e180d306861e020f9c5cb0f72091c219820503e607e61158b2083470c8437f83210ba611dc0d141cb8ba613c420784a88333173c0aa8051028608620a0c3f706a101860b58060824b11a429d40d58efe1e0c1c1879280c305d403040bf849a0662044c499011220943d8882d10060924283408991fa1e943d387a10496141a030cb83011204940878115026e01ac09982170d020182046c0bf0f0501860ed84ed04120dec030808d019a027c40b8025031a050411a40cd8f061e3c05fc4b709b90236046809f0a020cb441187e5100a0d7c1a5408d8f061e3c25c84dc80c30fbc22180608113085c044405380a61142044cb8304860c8419a806900ca088c04485ab0b661a04104821f01aa082415a80cd0396081425d884e8113019419a8321041202242e784eb057a226415a8129011a213c05f826f03f102fe44c80bf050e07e60f988430fde17dc1a541f38b961ee443288e2817f048c05180bd11ae17cc42187ef0c5e02fc0fc85f7036e095a046c8990f0e1e0c3c7808d11b6157c12384b904de10cc0f9836a857b022412f827b84620e72044c06500d20cd41908209011210b427084eb11ce16dc15a80d50397082406580cd0246028c10281cb101e1ff4422824b109908163c1878f09961392044c3350111072e5dd8955109502261908209043e022406ac12901aa027e04f80a90fde1f8c10287f481ab1e0c3c784b709c9027e05e85f50c92213c25d88d7098209ea044c21f0c82019403480cb07360e74118809f0396095418b8bc306c60f7427c80d5088207dc04442b58dee1b1c38c89090e01090e5c1822309fa13b4029857b07e213b402988e50af617ec031813b03b608245df84f1102e169c2e7864106f60ad41cd8329020e0e4c0518117076a050412182bd16ea0e845dd8245811a1e0a029c4ed004a12f45b284f100a6169c1bd824489fb088c036845109f9140640788430fde13041a544fd81720fbc1f8813b09da13c42e7864106f608fc15a842e89f71f643ee83830f951306260880e89eb201441288fd0f4913be01285950d510fc600283f08887174c002885509e213bc2a3844289cb136c3cc886689bb136c3c2832d10cd03d612480f4811b1df43c787850f0e1e342e58131011910862108b6a86b312c43c7422b814602a41ac822b0fe9136e3ca83cf0f09132e3ca824b0f0113064a888448137026c00844bb8b8a16fc42544b98bc61dca25bc795049e1dca258c1310b961e2c3be80870f0d11be065846e895312e425d834086a701441a941038002032c081411983820462252c52907720d02050c0770141119e297846681ab00f406580d504c1128e014839a88df0a1c130445396022be415d8b12882329343148a4887b700c41ed414f8ba6053c27584b906810ace15981228433059410c424580c6019c3378025056e041c5b2423180d601a400080cb17f107ce251800108a62f0c09188b703e6104429782308433128c252821908dd018603083f10d6907d633784bd00b62e8c09c81f50016091223fc2e105e60b6c4d843f582da1dda1c8c06707210efe21f84ac82830504130439180c601dc008438b877212a2188c53304790916494847e847308e416541f58b9e0c441a8414183960912083c04b0c82089a068c26f09e201ac0328335073619042588287007a048c27c8391020d027609984510b4213a41df806d073a04cc320837b047e0ad4454809c816307440f281410162076c05c80d108fe0e74099831706c60fd2058c1d10892)) (q (ReplayFast.packedGroup 6 0x2da00fc16d00120cdc5de832102ea11a400f82b510461e1440f825b077a21ac41287e50d160fcc355881b0a4208c200fc16d00120cdc5de806b00ca01a419084050cd60df420a817508d203c41368275114e096c14485a104a609640a7818b010a007c1cd8025059e03340d48a69149e008458141a98012102c25983fb0d16197416182c105fe26ac01089a6829f0024202833701e201ac0ba82890b42167c12d88a704da05b45de806500d21054129825903160f9c0a782cf003e00941cd407d82ea01f2010c459004206a2078c16d00120cdc5de806b00d21014335837d02ea0a9413d82e705de072c190812f076e0ff434585f5119a2fec05180f085df072c0df42e784e2000c186815282ff201c3e7817f0fc50b6e16d82e195f22bb41748af485b718e4301860f05b22c04533841108360d5a16cc2fb0a810b261048860823f107c18f811f08f2108a0f9c1f3054d0ac62e182b0857b0ccc2fb42b5801209a409442b18b8e211a152c80f118e2102150c701035a08d20d4c503032a06a4309429985320cb419788408533207c1998820852f1eac32f87a285271f7c40a81ad10910a464cf8810849b09343d1426580120992147c745102909fe0048005006a09a213dc00911c109a6402885b104109960028809105e00d40d687d484af002419b424d915a1eb2122c60d105d04762c3857f0239090e284851504a108fe420846b108507d60fa82ed15e108f611e89cd13c60bec4ef423d847a2bfc17e8b14847b0c0417f8afa82ff05fc405418f97262da40c78567075908761778a8c82cf2104423879115de1fc2053c0a702cd033606687c70f821f241e187c4840b08741a040cd819a081202ec53f00b907ce26281f280f7051c03d423580121c72118c5b90a6d05160a2845c801709c4005403d822e047c01e407980f20632116c26514fd0816195820484570c6c18c84c5056d0866543844b1425084e1c7839a818304e458b8b390181081644b83c5113d080e0aa845681832c5c27f8839018107e60fc8b77153907e63a689af05de26ca02fc31d00be1c420f9c2b108cd03c61d581f281db03c40768122807b00f40fb41f585ce0bfc5874037879a163a019c033006d035e257818d01ad07ce189812283b71dcc105879e83b31e3c407820b0fdd072e0e2839a837f06fc0e582fd05fe2b5a0e5c9c505f627020e2c3f3061906fe5638ac3060226ea044c089158e1e5c55f419f825a09fa079c6a1033e0bdc57e82f9139501fe07980ef024500e603f8038836b002425540e181c212aa0d7c0090d0212aa0d4c623035d04ee09d89af064a2a2209dc13b05f60bf44db413b954a0bfc4da400f8276003a0d1c35b0895056e02d842682a722cc17f8968827704ec5e989b6829f034c1d9803d036904ee17282ed135d04ae58b8b69083d04a64118785100a0f1c40f4107847e109a070c4450b0a0e2a06ac2110675017610b805c813b04b404e40d180020762066c3d10699030629f822c816304ac35c40a782aa0d4a04fc5c10b35027625a84de811b11fc1708a9505ce26ca044c08905e20a42044cad105b62b52043c2fb1539020e2f682c90379018610189970425015602a89b716c226ca02ac055150e0bfc550405585f20bcc5464053932e0a5a01cc083024500a64a282ff115d009600881f701020e4a011c91907cd0026004829f0a2600260118b8300c221cc014800902c20c32004c023001205b45c1400980462e0c0b0802900462e0c0aa80590a7e0184439802506420cd41cd839d016200e409684bb064201ac034809f00a6032c42187ef17f2091c00440398046016429f806110e61e3c26e8205011a091c0d481f6804b008c5c1806107de009427f82b8804b00a4011806107360e740ed8b3510e60094150864f025203342808039013d00a623b80230ba62e0c25f853f04e613c427582d901c1008e01480550046018403ec39b02da0fca01cc32d09e900a602a802308d20184439802900720c84186806b00ca02c425d812d013e014c42180870fdd014e0fc87b88073008c0b6805307de01540308873061a008c266807d102e2afc53c8ad5148a0e741aa817316de2864564801d0072126c52f818d159901f6030887300aa008c2348029061a00940c6807d14f2291452f80b1032a13ea03ecb9500fa021e19d83bd101d01f63f7832d0fc9014e02a806110e60c3401184cd09ce0efc21f84ef0912205c52f896114f20ee41cd838d159200e40b68a448073065403e4029861a1e3c0a780d480470184439805501820c8419a802309fe027408380d117ca055402881430eee01ac0328169011200e440788150f9e2014403812f0b7a100c0438687101619a4059802906160e741b282c5010900e625d812d0422208c02980b3005200e411e4089820e08f4044880f102a1f3c4028807025e16f42018b210d0e028c334869f014d022609680891086207c4138901106602cc0148039873a0d940918039010902760608321066a0154030887301a21384011815500a2050c1fa80b102ce12ec2098b270139034602a80c100460cd403084e909c60342046c78f011a0f0410240d186f613fc0aa805101a2059a083c783048a25241ac40d1882e0e6c4ad853312520a4a044c4bb0f721a6c123808b03b207b40e080888183008c060805509da125409d81db02aa) (q (ReplayFast.packedGroup 6 0xe00383750005001e151800380a209bc1388003002a24c4003806f115e04744978c1d03e2246c0f3893504521f82003c0070006005c0f588ca802f022c00381e7007e000c08a8016800f001c028801508d2242a00ac16f002a000c457811503c6077400bc0d10375005601f811c8007000c01f8125003605bc0048003007e049400d8c1d000e01441398017123e01a40ca896109b21f6a001c00708d2000c13785b30b4e09cc136801511063054275808904d100560148015000e01442348155041205da014c007000609c41368041123e00240148223057e059c235815080830054003805108d205540ca81770053001c13980090fb609cc111846b0fb90056003805104e209cc136816f001209ec00b891f032a1f6c3e787cb09ae02a442681d50029005e136827304f6014413881b9016a1f3c0ea81951239001e0ac8007003e25ca003c01f04de16cc0288155000e01040ac8115023609cc13689431256025c0ca89670f9e1f34114824912ae0734057400780a209bc1398007007e0494604806f003605cc4a1892b01ca255a00ac05104de09cc04b8195012a251a003c007000600a42368173023a09cc137808911060bfc496809702ea054a003c00700a20554136827e800f02940ac800300a209bc08a811b04e209cc49a891b110624ec5e18c1d031606244a288af08f610940038439039224bc00b81f11262005407e81bb83e602ba00ac26f04da077c47480151742093c3a2401784de09c413687e10fc609241258016814b02940dd817312850296092815900a2045408d8273003600fc07e80af014a07ce0f988ca837701440ca8406837309b4139827b00a209c40f880b50fc5056600f81e700a205540ee8176823b049400d404986e20e5c12b831502b20dc41c4838f071a0474024890506e216b434081b8823b04740dd41f5803e015c207801083e7037c49a402f801200ba0b6c16d11d9076e0ed82e505da07cc0fa89cc83e7076c17281f303eb1d1c0ed82e505d22fa457d41f385be01a457b41db83b627541808b0b092a1d1c0fa41db83b601a458341e186e230042c3857f08e9076e10682a3041a0bd41b78b0a839700243cd41c5824a0e4205bc001016d06ae17882d8835304941c0419d879606a20cbc009033902fe06185bb04d602fc35684d5032e122a0d4c12f0609067622282ae83330d2c3f84185830a17242df889a830b21f42dd887e830311940bb4159861e095a0a8c1ad1025053e0f98140820b041403a4129800e243a092c1eb024a152c1bb839c824b078c48640f1803e02f60338063121a028205bc28716d9017e02f84f8808f1184100402797462cdc0604017804e05642f58016802b0054023815080eb01d4057c7730f5603c43d885bd00121eb419988690d0e0fb405e8209016e1a5c07588a70f5e1e7412986b3096a1e843cf82670a4202bc3d440b7817a082405b87ab01e21ec42de80090f5a0ccc43486930c8604a43d1814f049a076c3d781098a522f8205ec0b70f5603c43d885bd00121eb419988690d26190c09781290db202f43d1814f049a12343d78035172e092c0b181850f4102f63d580f10f6216f400487ad066621a4343863b0d161aac2fa812f0d2e087c3d788a708d61acc0ce824704a614f43cf87a90f42166459b81b70466042405e40b78f5603c43d885bd00121eb419988690d26190c05b87a3024a067a05bc0090f5a1eac097869701d61ebc05b879c824b08243d580f10f6216f400487ad066621a434986430f460a5c0a781db048e092c3d785290f4210040e381218ad2059410240f181e222643d140f18f56060407887af033204845e0868b0d5604920ccc12101e21ebc0c087ab034e07843d481990d661e7a0ccc2750252085c02e83f3049a06641f240f1830203c41ca87a9024207843d5418184220602078c39d0f5603c442f87ab00121eb42e388690d26190c0a781818a261eba0a7c7a30f5a1eac235814f093905b627b8604829f1eb42e08129049a00d40aa81610a8a1e7a094c7730f5603c400285ab0b5e04a43d786970f460a5c0d382470412076c28981c708121ec2094c0050b460f1c46f87a282431eac078c7a5066200243d640b580a606b40904089889a08bc45d407d80122044029c00906cd01162938418803f152c00f402f848a09ec048824c804b245c3c7402194ea112c508401f86fa0024202816d02e619ac00f802103262ef402c80350356165c0028a8f1542284c51d8a8706ae007430783268043007c00484050cd60df420a816d02e605d423482990042018c0338025127a0e741cd8355068e08641ed804c804b11a401288230f0a207c1de807d0fc900960028009080a11a40ba817302da10541be866b003e0084017806700c60a64012805304da229c12d828910c6167c091807d04b20134018802b016a2dbc5d683e705b60112029c16d02ea072a012c961011200c41cd822716c900860048299004200943da877503020e6c21381c4804b09fc4118785103e041c09b8289077a001c2d080530fc9008602a83790431007e00484050cd60df4034801f004219fc09d4021803e0c84094801f02da002419b8bbd00d6019403484050cd60df40b9817504da229c12d82890b4600844db8a8d142a10f41838a55031a08e4109861880430024259800910461e1441087d1025e) (ReplayFast.packedGroup 6 0xd6c3a88a9a80632fa400e89ed003e00fa00ec01f03c62fa454381eb142610f400e829b008e05dc20780310ce6119427f8871060601544d9830714a6065c550844b02960d5454a845d073901560d481c480630a6c02380550062000407b800909560182018c0550536011c207836900e2015c0628031090e018202bc3730179015614d804702ee015402b867280e30a6c023817708ca13fc438805700b6018402a837301da03c2023c04713d9015e5d1838d08ca21c427f814300b6065c0608057001604a40d481f8802711a4543808d13da19cc21a803f02de088c0e781dd142629c453f82cd00e2180c2ee867101c601cc54e837100ce018c1cc801306fe301454d403f94f2011c0a481d5023a00fc51d408d88d2078c1bb81d703d601740bb8193094219ca039c9b301be077453f4047808e284c54386390c0619c421e808b067e120415b8a9b06fe01cc1ad8095067a17741cf80db078a167454e404783020cfa01fca7102aa082401f817714262fa40f88a870c72180c307862502be06f45478431153500fe0b98a9f08d208240aa8177011a00fc53881f117d20dc454382bb151e011c3f4408d82e60d545f48a8706b62a6c0fd8672807f022c01f8be906b900fe54e808b03ce29fc071808d03ce29fc0b48a3b02de29e453881f1013e02dc20081ff013a130c01f40b794f202bc2c0830c813f176c28b87e8813b086c14182810b42044410340878446085c24a8209032e02dc123816b034a087c04e809f08d6021c02840b7832e085c111816b034a087c0cb84950412027404f80ff016d02763c98843013a204a04fc11f013e1e3c40780d50fdd027e08c8333013e0f2208fc8410f220ef43f840b7815e08fc028811911fa0274235884902ce1fc405b811f0695027642387f30fba0ccc04e411f857a18da08cc0090fc61e0c336881081c314a407041158022018c01c41138d1617d45d3410f918a1f72018cb4700d2034c1d883af0b5600c444482d6820b04cc18b40ff800212aa07dc10513fa043c4fb80fb00d2269207dc0fb01fe27d207dc0fb020a27f207dc0fb0226269207dc2ff01f5044e087806913ed043e08789f5022a111c0894115821e27d44fe80fb05ea1d1c4fc4113821e2c9c4fa410f857e007c4fd4105803e15ec4fa89fb020a0afc4fb4105801227a400d857b13ea12ac03489a505fa16344fc40ff8e8e27e418080fb803627a207cc009021e04cc14888f50c6d03be3ba801a81d31e34074878a819f225412a8118817f065c5cb40a79082197c40840978036041204aca13034627b200bc01705c100860df801b0041023600080ae810f0664408407f83260a5411b407b814e05da030c06115420874552406180c22a1c17a8a8880c30bc4043405780f60182000c05700d2000202bc05700fe144c2d8407f8266097c081406d85420a5202bc13304be0342000c13300021984036801f00b6015c03f808d01fe1b0c2c983df0b16160c16a80bf0eea0452046c07f02660004036805700b2016c05c80ef00f623ec06783df07c203e416a8095011a006c002877502ae025a046c08d045a1fe2067c1330002033c036407f82660004036807f019f097c089407f87c20a8a000c063026601fc02580010112032c0e2825f0d060f841cb4001885200045a480fb0f7e1c54383871911421c2a03fc0ef16b2016c00f8123019e01fc20780a304121c0436388d70e3103be0998009023e205c3a580cf824603bc07d805b009604cc0088089010208ac27980ce8247016c02581330002071406580890d0608ac1ef80cf968e033c20e82b6823f01b402d8816823b05a4509411b841e02a4346410b8bea0102080c9db09a6277207ec1f700dd026607e810b07520a9c1d384650132040208ac01b0ce5017608a82950faa01740028b9704ea09943c48155001220bc0b087e9116a20c40b1811d0681017602e811b001220bc3c487e9025a1eec0cf411b80ba046a08ec4910149046e3f4820b0f11045613181150d2e202202ec01f00b9045644080eb10ad000e00181e08217000c0a7410980062412050c003014100ce00180328203000c08f40ed800603b201cc003007101fe001807e81c3000c07040c98006032207ec003028103d600182b281cb000c25340bf800611c2052c0030201025e0018384812b000c165402d800600b2040c00301010226001822680ef000c03b406f8006048a028c79308d61e42020c12d11d500fe05780f5051d00a611b8b968037010411180050036010408480090f0a1f940548041000a006c0148821007e02bc34b8035024e20140aa85c904161234324863110f2206c40f8971072a2062020c785000a006c4118009104200d40aa8161116a1f9201fc041043e01044028279044600fa020c2470052229c41080af100a172412788250a2600fa014c0290bce01044108785103e20143f280a90416233a020c5e70036058413f403f803620843c2882304fe11ac0aa81610a8a1f92014c01b000a037400d800510421e143f2881f1046080c01a401b8012006c0148581015d00a600d81370fa21e1441081271132209446f821f0b420a0440f824704a60fb41e980b10ff21a1c2ab80c3017e042c0548be30fc9006e00482688027000c1c48012802f06ac58482e31621005600085290802071c0b285150a1211f2003c5a1085d)))) (q (q (ReplayFast.packedGroup 6 0x103c12d81b1000e12ac4a78453058e00d40ed404f800a222201bc223006d00ce0048047021e00bc0d683111026201c351880a800f0e6c1ce82b90ce6198405c8033081e065c0028007009e10bc1c98441068a017a003c0b9073605a41f9830d11be001c083404f8b4216a42d78533017e01ea019c0b9057200ec25188a90b4200ca01bc0310012021c0028889043e05bc063802f051a18e4305865700360c8c14e8453006e0a2c01a81db00022d940804037805e0a4c00c828d08d6112c24b8323162500d6269802e80671a74186400d904200cc01b83d701b6210401a800d0f22024409382210baa096c12988490ffe0c142fc804e801b2084019803707ae1e440488127001a20d4055802f108e1344408884105620ffc4b886890412083c2ae87f103de1ffc027825b109100de420803301b620841e8803500a208243c88127001a20d414c83fd0d161a1c33e863b00a6211c1588037041e17bc5e388ed055220a412d81ef098e016c42487ff0b460c7c2ab869101860b141d1808280a72084019884107a2036c01a82c900a31e440198127001a20d4420817d1092044c0584033815e014442380330bce2042019c0af104200044248033079e2102019c0af006600044248051108e08243c8820b0fe2014c3ff824b005e1584420405384aa1004090883e806700bc4208033034d0146057884100b2170c3c8812f001a20d441083cf00a61fc4107805080a71e4441080e7005e1a4c321849d00a900d6408800d106a00bc2b0805700c100363c8800d006a160440840378fe2211c3598840806b210401a8847005e0a641e34035801a21042f38811005e0a640d380a700a6120c02e400d815e00dc4248035102200343f8820b10820f4c030400d801a211c1ca800d108e00dc42480af005e00d4408867b0c8e1a54417848300dd003601b8849015e00bc01a88110cf6192c347800d108100d610f8037109221040578071105e0e54423800d0d0e18ec34585f500e600d459b4071815e00dc42483d3024e0674048868b0d1217d42ae804f0ffe02bc048812703de142c3f84037815e01c401b885f102100de4208037072a20ba01bc02f006e2e04104820b0ffe24a43f840719082211c017807d0fe201c43498643093a204410a825a80fb046c3458071806621aa017c02f108101be057884907b220442df829112ca1ffa017c02f00de02bc2c08071102101be03e820900de22fa03ec07d114e096c424825307761ffa03ec81100e200be4238517005d00d60db81c10d221ffa017c07d0a6a00d43c8800500fa2044037820b0fe2144c424882f12de022c2948be115021a2c33c82770d8202342a8855706721ffc1b0883f005d023654086890d2a1b042ef855710761ffc0e080d6811708241128061102101f6417896f00fa082403088be80fb211c0388811105e1e4409788a704b6091c424819105d61fc42ab81ef0ffd01ce1d287f080e309d40378211008d01be030806f027a02ba037c00107f22122030c275046a163c54087b70d16091c02e85f500c201bc3f88929080220d40b0804701f202ec045828711ea033c148406f8f222a04085868a80c3085c3c880410fe1017613a86370ffe0004125884880b300044244057902218dc14882771022015c08b879109a2082c423819b0fe1015e47a807c80ab04d44084051961a2dec1ff40298a7e00a2023c03104f5010e01880b4807f019c0a38114807703cc00d403580121a5c4234019908e204c00c885080631a0400cc0eb000a00d40b58169006200ec06e89870032055405f8193007e261c004823f05620a64432403f803e002456c8a1b087605343038623036622d4205801a807700c4002803501ba02fc004801f02d60144075830d15b2072c00d4031803200c401d83950f16149405686970f061e3c09880090f22001401a8163172e016415b8333070e0aac3c38145063d00ee34b80310f061e3c09880090f221e5400c8005006a05545cb80bf0a7e064c02e83cb0036072c0ae86890d2a070c3c081830076007c151828703ee032409f403b8f2a1e0c00d81cb0f1e0f2c004879102620574344869503861e0434586310cfa1e2c07480ad0a4a0a1406c856b03fa0ce40db818f048209541f5403380120a62018c517000a00d40b18b970a7e00c4019809b030e0d02019c0590062088c0c9805d003202a434b800501ba02fc29f80af02f600ec019801f00d6221c0ec8333021900ee03b8010806700244208811109201f447e40318326017400c80a90d2e001401a816300b2037405f853f00360a7400f816b054600c40578133019601bc0198871003900ce099806904ae2254438812a8063024407d807d03b221b4086401d85720a3403e4019800a03743f7803500321fcc34b87e3003a09dc5cb81630efe064c28b851308be01743fa877b0fc1007600280dd00121fc400c87f30d2e1f8c2e4877f172e00d405f8169003e05ac58f88870fde01ac590869b0f72028c0458247019200cc12e81ec803303ac00280dd00121fc42e0877f172e016401a80bf0a7e1f8c304812d02d2007c0b58019110e134c034806b1666286c4e187eb1716182c2f48043159e2da401d828701f9006600487f1003e05ac2358ad8802700744f6803102ea2a7c0b78a1300322fa4009803106aa15341cc8031003a27b40ba8be9150e) (q (ReplayFast.packedGroup 4 0x5a40f581e700f2034400783eb012d0046289801d17d2007c207806902ee055400a816102c600441698340802b002400681790d2e06340078785030a1f4440284b5025a068430f861d0bea1914020827d0fca091c00a87b2803b144c00484ab0a2e00c40048697048a00142898293005e2fa400d83d5092e0a7457e83e3009202941d48620802301ac032801f081e004401c807703da142428a8025005208ec00e4025803e103c0bb806b00ca00440408021027201141cb4021804201a416e851717d20dc41bb809700d2007c004813b047a0094017402180d2007c0ee81e9081e00841b8810480430dc40ee81d30a2e1154010402588d60062010c01f03ba079c0bb840f048e143c28b851b06aa2fa4034802104ae09440128619010a04e40758170804b095c01282cf01a6123c064402584ae0c3c034801f0012033400680af004a1a9400d823d012611ac425402d8012021a00ec549014a145403f807a800f001c34b8673006e0ae400d8009000a00c4006804711120cbc016804302fe0e54289824509560a7400e402d8ce6006c004800d065e00c4003869701c2144c22984970525001e3398037081e0ae400d8009009e00c40068323006a011c186810f000e00cc0d68067005a204c40380b302da202a01ac673009e006c0048323006e) (ReplayFast.packedGroup 3 0x2fa407a8006802b160410f801f081e237c2cf82dd04b600240078299003612ac4a78863058e008c5f48016802300240188292801f003c0088519093d0046007802d04460052007c00f002206bc00ac0210739004614f800f801e144c0da400f8a92144c00e8be90a2e1a5c2848515003e103c034806500d6003c014801502ee00440e981e908de009c064802504c212bc1f486a502760d3a012c633072e095c1f18089007a090c012401180d20194035801f0022032c08180d101920e5c12b809b01660ab41f1803d004b0b4404c40118142004200ac1eb03ce0344008c3eb00e9003e289801d17d2145c034806b0022))) (q (ReplayFast.packedGroup 2 0x1c154840d099e100c3438669000a198405c803b01de0b14184808f0212000a005c009001a0ccc1524001802a01b40238009001a003c00f8063002e000400d81b50096002c008832f007e125c55c8b1308d600641118be9110e001c02181390fc607c45264017803e0014007804d0056019c072811700c6) (q (ReplayFast.packedGroup 1 0x433080b9003e000c10f82dd10c2237c213815b0b4207d421784ff02ee07940e8845a800706bc004800d054a171c00780010016011c097801f17d2) (ReplayFast.packedGroup 0 0x24000800f0532004a000c031001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19690 : (runProg 6 (evenMask 217) (s19690,get4 s19690 0) p19690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h36 h68 h72 h84 h86 h88 h90 h100 h102 h108 h112 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5361 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1389,Z7120,Z1389,Z1389⟩,Z2478,Z3465⟩,⟨⟨(R u65 Z447 65),Z5736,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1653 u88 88),(R Z7518 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u49 Z2719 49),Z3733⟩,⟨⟨Z720,Z6234,Z720,Z720⟩,⟨Z1944,Z7780,Z1944,Z1944⟩,(R u122 (R u113 Z2946 113) 122),(R (R Z4270 u22 22) u86 86)⟩,⟨⟨(R Z1048 u22 22),Z6562,(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2203,Z3211,(R (R (R Z4940 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1433 90),Z7250,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u113 Z2532 113),Z3546⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z5867,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨Z1737,(R Z7550 u88 88),Z1737,Z1737⟩,(R Z2779 u22 22),Z3830⟩,⟨⟨(R u79 Z754 79),Z6306,(R u79 Z754 79),(R u79 Z754 79)⟩,Z2030,(R u63 Z3024 63),(R (R Z4306 u22 22) u86 86)⟩,⟨⟨Z1151,Z6702,Z1151,Z1151⟩,Z2318,(R u127 Z3249 127),(R (R Z5076 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R (R (R Z5412 u22 22) u86 86) u112 112),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1496,Z7332,Z1496,Z1496⟩,(R u122 (R u113 Z2569 113) 122),Z3602⟩,⟨⟨Z618,Z6090,Z618,Z618⟩,⟨(R (R u36 (R Z1843 u4 4) 36) u44 44),Z7646,(R (R u36 (R Z1843 u4 4) 36) u44 44),(R (R u36 (R Z1843 u4 4) 36) u44 44)⟩,(R u127 Z2846 127),Z3883⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6386 u88 88),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2108,(R u122 Z3099 122),Z4508⟩,⟨⟨(R u90 Z1262 90),Z6978,(R u90 Z1262 90),(R u90 Z1262 90)⟩,Z2354,(R u63 Z3269 63),(R (R Z5161 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z5597,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1550 u86 86),Z7436,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u113 Z2634 113),Z3661⟩,⟨⟨Z689,Z6158,Z689,Z689⟩,⟨Z1928,Z7694,Z1928,Z1928⟩,Z2884,Z4144⟩,⟨⟨(R u84 Z948 84),Z6466,(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R Z2159 u44 44) u58 58),(R u127 Z3154 127),Z4692⟩,⟨⟨(R u122 (R u90 Z1329 90) 122),Z7032,(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,Z2393,Z3325,(R (R Z5340 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5366 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1394,Z7141,Z1394,Z1394⟩,(R u49 Z2511 49),Z3493⟩,⟨⟨Z455,(R (R Z5792 u102 102) u112 112),Z455,Z455⟩,⟨(R Z1657 u88 88),(R Z7527 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u113 Z2733 113),Z3759⟩,⟨⟨(R u15 Z731 15),Z6250,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1998,Z7801,Z1998,Z1998⟩,(R u122 (R u90 Z2995 90) 122),(R (R (R Z4280 u22 22) u86 86) u102 102)⟩,⟨⟨(R Z1070 u86 86),Z6586,(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u108 Z2217 108),Z3217,(R (R (R Z4945 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5394 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1452,Z7258,Z1452,Z1452⟩,(R u113 Z2536 113),Z3557⟩,⟨⟨(R u15 Z518 15),Z6034,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1765,Z7578,Z1765,Z1765⟩,(R (R Z2802 u86 86) u102 102),Z3858⟩,⟨⟨(R u15 Z761 15),Z6334,(R u15 Z761 15),(R u15 Z761 15)⟩,(R u36 Z2036 36),(R u127 Z3051 127),Z4320⟩,⟨⟨(R Z1179 u88 88),Z6936,(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2329,(R u127 Z3253 127),(R (R Z5082 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u22 22),(R (R Z5416 u22 22) u86 86),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1503,Z7360,Z1503,Z1503⟩,(R u113 Z2574 113),Z3616⟩,⟨⟨(R u79 Z645 79),Z6110,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1894,Z7653,Z1894,Z1894⟩,(R u127 Z2852 127),(R (R (R Z4060 u22 22) u76 76) u86 86)⟩,⟨⟨Z864,Z6406,Z864,Z864⟩,Z2116,(R u122 (R u108 Z3109 108) 122),(R Z4604 u102 102)⟩,⟨⟨Z1287,Z6994,Z1287,Z1287⟩,Z2359,(R u63 Z3273 63),(R Z5189 u112 112)⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),Z5607,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z7484,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2647,Z3680⟩,⟨⟨Z694,(R Z6178 u88 88),Z694,Z694⟩,⟨Z1932,Z7715,Z1932,Z1932⟩,Z2899,Z4172⟩,⟨⟨(R u84 (R u68 Z999 68) 84),Z6486,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,(R u108 Z2166 108),(R u127 Z3165 127),(R Z4710 u112 112)⟩,⟨⟨(R u122 (R u90 Z1333 90) 122),(R Z7083 u88 88),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,(R Z2399 u102 102),Z3378,(R (R Z5345 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5370 u22 22) u86 86),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1413,(R Z7203 u88 88),Z1413,Z1413⟩,(R u49 Z2524 49),Z3500⟩,⟨⟨Z472,(R (R Z5807 u102 102) u112 112),Z472,Z472⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7535 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2744 113),Z3763⟩,⟨⟨(R u79 Z743 79),Z6266,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2006,Z7828,Z2006,Z2006⟩,(R u122 Z3003 122),(R (R Z4290 u22 22) u86 86)⟩,⟨⟨Z1075,Z6622,Z1075,Z1075⟩,(R u108 Z2225 108),(R u122 Z3222 122),(R (R (R Z4949 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5401 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1465,Z7275,Z1465,Z1465⟩,Z2541,Z3575⟩,⟨⟨(R u79 Z551 79),Z6050,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1808,Z7591,Z1808,Z1808⟩,Z2806,Z3864⟩,⟨⟨(R u15 Z768 15),(R Z6354 u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2044,(R u127 Z3062 127),(R Z4436 u102 102)⟩,⟨⟨(R (R Z1204 u20 20) u22 22),(R Z6951 u88 88),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,Z2344,(R u127 Z3260 127),(R (R Z5087 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u15 Z314 15),Z5447,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z7400 u88 88),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,(R u49 Z2597 49),Z3632⟩,⟨⟨(R u79 Z656 79),Z6125,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1913,Z7665,Z1913,Z1913⟩,Z2870,(R Z4104 u76 76)⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6418,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,Z2133,Z3124,(R Z4614 u102 102)⟩,⟨⟨(R u90 Z1319 90),Z7009,(R u90 Z1319 90),(R u90 Z1319 90)⟩,Z2363,(R u127 Z3294 127),(R (R (R Z5318 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z5656,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7494 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u84 Z2680 84),Z3697⟩,⟨⟨Z710,Z6194,Z710,Z710⟩,⟨Z1936,Z7745,Z1936,Z1936⟩,(R Z2910 u88 88),Z4188⟩,⟨⟨(R u84 Z1011 84),Z6518,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u122 (R u108 Z2174 108) 122),Z3186,Z4732⟩,⟨⟨Z1343,Z7097,Z1343,Z1343⟩,(R u63 (R u15 Z2420 15) 63),Z3418,(R (R Z5349 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z5383 u22 22) u86 86) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1424 90),Z7231,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u113 Z2528 113),Z3521⟩,⟨⟨(R Z484 u26 26),(R Z5814 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7544 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2775 u22 22),Z3813⟩,⟨⟨(R u79 Z748 79),Z6286,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2025,(R u122 (R u90 Z3010 90) 122),(R (R (R Z4298 u22 22) u86 86) u112 112)⟩,⟨⟨Z1135,Z6662,Z1135,Z1135⟩,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u63 Z3237 63),(R (R Z5021 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5407 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1481,(R Z7309 u88 88),Z1481,Z1481⟩,(R u49 Z2547 49),Z3582⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z6066,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u36 Z1819 36),Z7616,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u127 Z2834 127),Z3874⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6366 u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2083,(R (R Z3094 u44 44) u58 58),Z4468⟩,⟨⟨Z1248,Z6961,Z1248,Z1248⟩,Z2349,(R u63 Z3265 63),Z5125⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),Z5587,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u90 Z1538 90),Z7413,(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u49 Z2610 49),Z3641⟩,⟨⟨(R u79 Z660 79),Z6142,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1922 u102 102),Z7685,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2878,(R (R Z4126 u22 22) u86 86)⟩,⟨⟨Z935,Z6442,Z935,Z935⟩,Z2143,(R u63 Z3140 63),(R Z4636 u112 112)⟩,⟨⟨(R u90 Z1325 90),Z7018,(R u90 Z1325 90),(R u90 Z1325 90)⟩,Z2367,Z3317,(R (R (R Z5323 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5699,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1621,(R Z7505 u88 88),Z1621,Z1621⟩,(R Z2694 u100 100),Z3710⟩,⟨⟨Z716,Z6210,Z716,Z716⟩,⟨Z1940,Z7752,Z1940,Z1940⟩,(R u49 Z2930 49),(R (R Z4264 u22 22) u86 86)⟩,⟨⟨Z1023,Z6542,Z1023,Z1023⟩,(R u122 Z2179 122),Z3201,(R (R Z4917 u76 76) u112 112)⟩,⟨⟨Z1364,Z7114,Z1364,Z1364⟩,(R u127 (R u79 Z2447 79) 127),Z3452,(R (R (R Z5354 u22 22) u86 86) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5362 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1390,Z7122,Z1390,Z1390⟩,(R Z2479 u44 44),Z3488⟩,⟨⟨(R u65 Z449 65),Z5737,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1654 u88 88),(R Z7522 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2727 113),Z3735⟩,⟨⟨Z721,(R Z6238 u88 88),Z721,Z721⟩,⟨Z1977,Z7792,Z1977,Z1977⟩,(R u122 (R u113 Z2947 113) 122),(R (R Z4271 u22 22) u86 86)⟩,⟨⟨Z1063,Z6570,Z1063,Z1063⟩,Z2204,Z3213,(R (R (R Z4941 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5388 u22 22) u86 86) u102 102),Z194,Z194⟩,⟨(R u90 (R u84 Z1435 84) 90),Z7253,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,(R u113 Z2533 113),Z3547⟩,⟨⟨Z512,(R Z5869 u112 112),Z512,Z512⟩,⟨(R (R (R Z1760 u66 66) u100 100) u102 102),(R Z7561 u88 88),(R (R (R Z1760 u66 66) u100 100) u102 102),(R (R (R Z1760 u66 66) u100 100) u102 102)⟩,Z2781,Z3831⟩,⟨⟨(R u79 Z757 79),Z6308,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u36 Z2031 36),(R u63 Z3025 63),(R (R Z4308 u22 22) u86 86)⟩,⟨⟨Z1155,(R Z6887 u88 88),Z1155,Z1155⟩,Z2319,(R u127 Z3250 127),(R (R Z5077 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),(R (R (R Z5413 u22 22) u86 86) u112 112),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1497,Z7333,Z1497,Z1497⟩,(R u113 Z2570 113),Z3613⟩,⟨⟨(R u15 Z621 15),Z6094,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u36 (R Z1844 u4 4) 36) u44 44),Z7648,(R (R u36 (R Z1844 u4 4) 36) u44 44),(R (R u36 (R Z1844 u4 4) 36) u44 44)⟩,(R u127 Z2847 127),Z3885⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6390 u88 88),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2109,(R u122 (R u108 Z3100 108) 122),Z4512⟩,⟨⟨(R u90 Z1264 90),Z6979,(R u90 Z1264 90),(R u90 Z1264 90)⟩,Z2356,(R u63 Z3270 63),(R Z5164 u102 102)⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R Z5599 u102 102),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1553,Z7445,Z1553,Z1553⟩,(R u113 Z2635 113),Z3665⟩,⟨⟨Z690,Z6162,Z690,Z690⟩,⟨Z1929,Z7698,Z1929,Z1929⟩,Z2888,(R Z4156 u102 102)⟩,⟨⟨(R u84 Z950 84),Z6470,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u108 Z2163 108),(R u127 Z3162 127),(R Z4696 u112 112)⟩,⟨⟨(R u122 (R u90 Z1330 90) 122),Z7034,(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,(R (R Z2395 u102 102) u112 112),Z3326,(R (R Z5341 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5367 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1400,Z7148,Z1400,Z1400⟩,(R u49 Z2514 49),Z3495⟩,⟨⟨Z459,(R Z5797 u102 102),Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7528 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2738 113),Z3760⟩,⟨⟨(R u15 Z735 15),Z6254,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2001,Z7812,Z2001,Z2001⟩,(R u122 Z2997 122),(R (R Z4282 u22 22) u86 86)⟩,⟨⟨(R Z1071 u86 86),Z6590,(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u108 Z2219 108),Z3219,(R (R (R Z4946 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5395 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1455,Z7262,Z1455,Z1455⟩,(R u113 Z2537 113),Z3560⟩,⟨⟨(R u15 Z519 15),Z6038,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u36 Z1770 36),Z7588,(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R (R Z2803 u86 86) u102 102),Z3860⟩,⟨⟨(R u15 Z762 15),Z6338,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2038,(R u127 Z3056 127),Z4324⟩,⟨⟨(R Z1180 u88 88),Z6942,(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2330,(R u127 Z3254 127),(R (R (R Z5084 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R (R Z5417 u22 22) u86 86),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1504,Z7375,Z1504,Z1504⟩,(R u122 (R u113 Z2575 113) 122),Z3618⟩,⟨⟨(R u79 Z646 79),(R Z6114 u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1896,Z7657,Z1896,Z1896⟩,Z2855,(R Z4064 u76 76)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z6410,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,Z2122,(R u122 (R u108 Z3111 108) 122),(R (R Z4606 u102 102) u112 112)⟩,⟨⟨(R u90 Z1315 90),Z6997,(R u90 Z1315 90),(R u90 Z1315 90)⟩,Z2360,(R u63 Z3274 63),(R (R Z5314 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u72 (R u68 Z397 68) 72),(R Z5622 u102 102),(R u72 (R u68 Z397 68) 72),(R u72 (R u68 Z397 68) 72)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7489 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u36 Z2664 36),Z3682⟩,⟨⟨Z695,Z6182,Z695,Z695⟩,⟨Z1933,Z7719,Z1933,Z1933⟩,(R Z2907 u88 88),(R Z4176 u112 112)⟩,⟨⟨(R u84 (R u68 Z1004 68) 84),Z6494,(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,(R u122 Z2168 122),(R u127 Z3166 127),(R Z4714 u112 112)⟩,⟨⟨(R u122 (R u90 Z1334 90) 122),(R Z7084 u88 88),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,(R (R Z2400 u102 102) u112 112),Z3380,(R (R Z5346 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5371 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z7208 u88 88),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,(R u113 Z2525 113),Z3501⟩,⟨⟨Z474,(R Z5810 u102 102),Z474,Z474⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7536 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2745 113),Z3764⟩,⟨⟨(R u79 Z744 79),Z6270,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2007,Z7830,Z2007,Z2007⟩,(R u122 (R u90 Z3004 90) 122),(R (R Z4292 u22 22) u86 86)⟩,⟨⟨Z1129,Z6630,Z1129,Z1129⟩,Z2241,Z3223,(R (R (R Z4950 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5404 u22 22) u86 86) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1470,Z7288,Z1470,Z1470⟩,(R u49 Z2542 49),Z3578⟩,⟨⟨(R u79 Z557 79),Z6054,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1813 u67 67) u100 100),Z7593,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R u63 Z2814 63),Z3866⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R Z6355 u88 88),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,(R u36 Z2047 36),(R u127 Z3063 127),Z4440⟩,⟨⟨(R (R (R Z1205 u8 8) u20 20) u22 22),(R Z6952 u88 88),(R (R (R Z1205 u8 8) u20 20) u22 22),(R (R (R Z1205 u8 8) u20 20) u22 22)⟩,Z2345,(R u127 Z3261 127),Z5091⟩⟩,⟨⟨⟨(R u15 Z317 15),Z5457,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1527 90),(R Z7404 u88 88),(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u49 Z2598 49),Z3635⟩,⟨⟨(R u79 Z657 79),Z6126,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1918 u102 102),Z7670,(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2872,(R Z4112 u76 76)⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z6426,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,Z2134,(R u63 Z3125 63),(R Z4616 u102 102)⟩,⟨⟨(R u122 (R u90 Z1321 90) 122),Z7012,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,Z2364,(R u127 Z3295 127),(R (R Z5319 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5659 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7501 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u84 Z2682 84),Z3701⟩,⟨⟨Z711,Z6198,Z711,Z711⟩,⟨Z1937,Z7746,Z1937,Z1937⟩,(R Z2911 u88 88),(R (R Z4254 u22 22) u86 86)⟩,⟨⟨(R u84 (R u68 Z1012 68) 84),Z6522,(R u84 (R u68 Z1012 68) 84),(R u84 (R u68 Z1012 68) 84)⟩,(R u108 Z2175 108),Z3197,(R (R (R Z4905 u22 22) u76 76) u86 86)⟩,⟨⟨Z1350,Z7103,Z1350,Z1350⟩,(R u63 (R u15 Z2421 15) 63),Z3432,(R (R Z5350 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1425 84),Z7235,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u113 Z2529 113),Z3524⟩,⟨⟨(R u90 Z491 90),(R Z5815 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1712,(R Z7546 u88 88),Z1712,Z1712⟩,(R Z2776 u22 22),Z3817⟩,⟨⟨(R u79 Z749 79),(R Z6294 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2027,(R u122 (R u90 Z3011 90) 122),(R (R (R Z4300 u22 22) u86 86) u112 112)⟩,⟨⟨Z1141,Z6666,Z1141,Z1141⟩,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R u63 Z3241 63),(R (R Z5028 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5409 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1482,(R Z7313 u88 88),Z1482,Z1482⟩,(R u49 Z2548 49),Z3589⟩,⟨⟨(R Z588 u44 44),Z6070,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u36 Z1821 36),Z7643,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u127 Z2837 127),Z3875⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6370 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2084,(R (R Z3095 u44 44) u58 58),Z4484⟩,⟨⟨(R Z1256 u26 26),Z6972,(R Z1256 u26 26),(R Z1256 u26 26)⟩,Z2350,(R u63 Z3266 63),(R Z5129 u102 102)⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),(R Z5589 u102 102),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u90 Z1539 90),Z7423,(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u113 Z2623 113),Z3642⟩,⟨⟨Z671,Z6146,Z671,Z671⟩,⟨Z1925,Z7688,Z1925,Z1925⟩,Z2880,(R (R Z4128 u22 22) u86 86)⟩,⟨⟨(R Z939 u20 20),Z6450,(R Z939 u20 20),(R Z939 u20 20)⟩,Z2145,(R u127 Z3151 127),Z4648⟩,⟨⟨(R u90 Z1326 90),Z7019,(R u90 Z1326 90),(R u90 Z1326 90)⟩,Z2368,Z3318,(R (R Z5324 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5704 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1629,(R Z7509 u88 88),Z1629,Z1629⟩,Z2700,Z3716⟩,⟨⟨Z717,Z6218,Z717,Z717⟩,⟨Z1941,Z7763,Z1941,Z1941⟩,(R u49 Z2932 49),(R (R Z4266 u22 22) u86 86)⟩,⟨⟨Z1037,Z6546,Z1037,Z1037⟩,Z2180,(R Z3203 u58 58),(R Z4920 u76 76)⟩,⟨⟨Z1366,Z7115,Z1366,Z1366⟩,(R Z2475 u44 44),Z3456,(R (R Z5356 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1392,Z7124,Z1392,Z1392⟩,(R u49 Z2509 49),Z3489⟩,⟨⟨(R u65 Z450 65),(R Z5749 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1655,(R Z7523 u88 88),Z1655,Z1655⟩,(R u113 Z2731 113),Z3756⟩,⟨⟨Z722,Z6242,Z722,Z722⟩,⟨Z1989,Z7799,Z1989,Z1989⟩,(R u113 Z2958 113),(R (R Z4272 u22 22) u86 86)⟩,⟨⟨Z1064,Z6574,Z1064,Z1064⟩,(R Z2212 u44 44),(R u122 Z3214 122),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u84 Z1438 84),Z7254,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u113 Z2534 113),Z3553⟩,⟨⟨(R u15 Z513 15),Z5891,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),(R Z7562 u88 88),(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,Z2790,Z3832⟩,⟨⟨Z758,Z6310,Z758,Z758⟩,Z2032,(R u63 Z3037 63),(R (R Z4310 u22 22) u86 86)⟩,⟨⟨(R Z1176 u88 88),Z6889,(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2326,(R u127 Z3251 127),(R (R (R Z5079 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u22 22),(R (R (R Z5414 u22 22) u86 86) u112 112),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1499,Z7336,Z1499,Z1499⟩,(R u122 (R u113 Z2572 113) 122),Z3614⟩,⟨⟨(R u15 Z622 15),Z6102,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,Z7649,Z1871,Z1871⟩,(R u127 Z2849 127),(R Z4052 u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6394 u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2110,(R u108 Z3105 108),Z4527⟩,⟨⟨(R u90 Z1265 90),Z6980,(R u90 Z1265 90),(R u90 Z1265 90)⟩,Z2357,(R u63 Z3271 63),(R Z5183 u112 112)⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),Z5601,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7451,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2636 113),Z3668⟩,⟨⟨Z691,Z6170,Z691,Z691⟩,⟨Z1930,Z7702,Z1930,Z1930⟩,Z2891,Z4160⟩,⟨⟨(R u84 Z952 84),Z6478,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u108 Z2164 108),(R u127 Z3163 127),Z4704⟩,⟨⟨(R u90 Z1331 90),Z7049,(R u90 Z1331 90),(R u90 Z1331 90)⟩,(R (R Z2396 u102 102) u112 112),Z3327,(R (R (R Z5343 u22 22) u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5368 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1401,Z7159,Z1401,Z1401⟩,(R u49 Z2515 49),Z3496⟩,⟨⟨Z460,(R (R Z5798 u102 102) u112 112),Z460,Z460⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7529 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2739 113),Z3761⟩,⟨⟨(R u15 Z741 15),Z6258,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2002,Z7813,Z2002,Z2002⟩,(R u122 (R u90 Z2998 90) 122),(R (R Z4284 u22 22) u86 86)⟩,⟨⟨(R Z1072 u86 86),Z6594,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u108 Z2223 108),(R u122 Z3220 122),(R (R (R Z4947 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5396 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1456,Z7268,Z1456,Z1456⟩,(R u113 Z2538 113),Z3561⟩,⟨⟨(R u15 Z531 15),Z6042,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u36 Z1772 36),Z7589,(R u36 Z1772 36),(R u36 Z1772 36)⟩,(R (R Z2804 u86 86) u102 102),Z3861⟩,⟨⟨(R u15 Z764 15),Z6342,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u36 Z2041 36),(R u127 Z3057 127),Z4352⟩,⟨⟨Z1191,(R Z6948 u88 88),Z1191,Z1191⟩,Z2342,(R u127 Z3256 127),(R (R Z5085 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),Z5436,(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨Z1510,Z7381,Z1510,Z1510⟩,(R u113 Z2577 113),Z3619⟩,⟨⟨(R u79 Z647 79),Z6118,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1897,Z7660,Z1897,Z1897⟩,Z2859,(R Z4072 u76 76)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z6412,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,Z2125,(R u122 (R u108 Z3113 108) 122),(R Z4610 u102 102)⟩,⟨⟨(R u90 Z1317 90),Z6998,(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2361,(R u127 Z3291 127),(R (R Z5315 u22 22) u86 86)⟩⟩,⟨⟨⟨(R (R u72 Z403 72) u88 88),Z5636,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7490 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2669 u20 20),Z3683⟩,⟨⟨Z704,Z6186,Z704,Z704⟩,⟨Z1934,Z7741,Z1934,Z1934⟩,(R Z2908 u88 88),Z4180⟩,⟨⟨(R u84 (R u68 Z1006 68) 84),Z6498,(R u84 (R u68 Z1006 68) 84),(R u84 (R u68 Z1006 68) 84)⟩,(R u122 Z2172 122),Z3175,(R Z4720 u112 112)⟩,⟨⟨(R u90 Z1335 90),(R Z7088 u88 88),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u63 (R u15 Z2411 15) 63),Z3412,(R (R Z5347 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5372 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1421 90),(R Z7213 u88 88),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u113 Z2526 113),Z3517⟩,⟨⟨(R Z480 u26 26),(R (R Z5812 u102 102) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7539 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2753,Z3774⟩,⟨⟨(R u79 Z745 79),Z6278,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2009,Z7849,Z2009,Z2009⟩,(R u122 (R u90 Z3006 90) 122),(R (R Z4294 u22 22) u86 86)⟩,⟨⟨Z1130,Z6642,Z1130,Z1130⟩,(R u108 Z2271 108),Z3227,(R (R (R Z4951 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5405 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1471,Z7296,Z1471,Z1471⟩,(R u49 Z2544 49),Z3579⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z6058,(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R (R Z1814 u67 67) u100 100),Z7594,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u63 Z2815 63),Z3868⟩,⟨⟨(R u79 Z787 79),(R Z6358 u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u72 Z2066 72),Z3071,(R Z4456 u112 112)⟩,⟨⟨(R (R (R Z1208 u8 8) u20 20) u22 22),(R Z6955 u88 88),(R (R (R Z1208 u8 8) u20 20) u22 22),(R (R (R Z1208 u8 8) u20 20) u22 22)⟩,Z2347,(R u127 Z3263 127),Z5115⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5463,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1532 90),(R Z7409 u88 88),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u49 Z2606 49),Z3637⟩,⟨⟨(R u79 Z658 79),Z6130,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1919 u102 102),Z7671,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2875,(R Z4116 u76 76)⟩,⟨⟨Z917,Z6434,Z917,Z917⟩,Z2136,(R u63 Z3127 63),(R Z4620 u102 102)⟩,⟨⟨(R u122 (R u90 Z1323 90) 122),Z7013,(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,Z2365,(R u127 Z3297 127),(R (R Z5320 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z5662,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1606,(R Z7502 u88 88),Z1606,Z1606⟩,(R u84 Z2688 84),Z3703⟩,⟨⟨Z714,Z6202,Z714,Z714⟩,⟨Z1938,Z7750,Z1938,Z1938⟩,Z2912,(R (R Z4256 u22 22) u86 86)⟩,⟨⟨(R u84 (R u68 Z1016 68) 84),Z6534,(R u84 (R u68 Z1016 68) 84),(R u84 (R u68 Z1016 68) 84)⟩,(R u122 (R u108 Z2176 108) 122),(R Z3198 u58 58),(R Z4910 u76 76)⟩,⟨⟨Z1355,Z7108,Z1355,Z1355⟩,(R u127 (R u79 Z2443 79) 127),Z3434,(R (R Z5351 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1429 84),Z7248,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u113 Z2530 113),Z3536⟩,⟨⟨Z492,(R Z5832 u112 112),Z492,Z492⟩,⟨(R u36 Z1723 36),(R Z7548 u88 88),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R Z2777 u22 22),Z3823⟩,⟨⟨(R u79 Z750 79),Z6298,(R u79 Z750 79),(R u79 Z750 79)⟩,Z2028,(R u122 Z3012 122),(R (R Z4302 u22 22) u86 86)⟩,⟨⟨Z1142,Z6690,Z1142,Z1142⟩,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R u63 Z3247 63),(R (R Z5073 u22 22) u86 86)⟩⟩,⟨⟨⟨Z244,(R (R Z5410 u22 22) u86 86),Z244,Z244⟩,⟨Z1494,Z7321,Z1494,Z1494⟩,(R u49 Z2551 49),Z3595⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z6078,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u36 Z1824 36),Z7644,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u127 Z2840 127),Z3880⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6374 u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2105,(R Z3096 u44 44),Z4492⟩,⟨⟨(R Z1259 u26 26),Z6974,(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2351,(R u63 Z3267 63),(R Z5134 u112 112)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z5591,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1542,Z7424,Z1542,Z1542⟩,(R u113 Z2632 113),Z3654⟩,⟨⟨Z677,Z6153,Z677,Z677⟩,⟨Z1926,Z7690,Z1926,Z1926⟩,Z2881,Z4132⟩,⟨⟨(R Z940 u20 20),Z6454,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2154,(R u127 Z3152 127),Z4664⟩,⟨⟨(R u122 (R u90 Z1327 90) 122),Z7020,(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,Z2381,Z3320,(R (R Z5325 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5722 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1630,(R Z7514 u88 88),Z1630,Z1630⟩,(R u49 Z2706 49),Z3719⟩,⟨⟨Z718,Z6222,Z718,Z718⟩,⟨Z1942,Z7764,Z1942,Z1942⟩,(R u122 (R u113 Z2940 113) 122),(R (R Z4268 u22 22) u86 86)⟩,⟨⟨Z1038,Z6554,Z1038,Z1038⟩,(R u122 Z2182 122),(R u122 Z3208 122),(R (R (R Z4937 u22 22) u76 76) u86 86)⟩,⟨⟨Z1367,Z7116,Z1367,Z1367⟩,(R Z2476 u44 44),Z3460,(R (R (R Z5359 u22 22) u86 86) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5365 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1393,Z7133,Z1393,Z1393⟩,(R u49 Z2510 49),Z3491⟩,⟨⟨(R u65 Z452 65),Z5752,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1656 u88 88),(R Z7524 u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u113 Z2732 113),Z3758⟩,⟨⟨Z723,Z6246,Z723,Z723⟩,⟨Z1990,Z7800,Z1990,Z1990⟩,(R u122 Z2994 122),(R (R (R Z4278 u22 22) u86 86) u102 102)⟩,⟨⟨Z1065,Z6578,Z1065,Z1065⟩,(R Z2214 u44 44),(R u122 Z3215 122),(R (R (R Z4944 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1447,Z7255,Z1447,Z1447⟩,(R u113 Z2535 113),Z3555⟩,⟨⟨(R u15 Z517 15),Z6030,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1762 u66 66) u100 100),Z7568,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,(R Z2801 u86 86),Z3854⟩,⟨⟨(R u15 Z759 15),Z6314,(R u15 Z759 15),(R u15 Z759 15)⟩,(R u36 Z2035 36),(R u127 Z3050 127),(R (R Z4312 u22 22) u86 86)⟩,⟨⟨(R Z1177 u88 88),Z6928,(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2327,(R u127 Z3252 127),(R (R Z5080 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R Z5415 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1500,Z7345,Z1500,Z1500⟩,(R u113 Z2573 113),Z3615⟩,⟨⟨(R u15 Z634 15),Z6106,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1873,Z7650,Z1873,Z1873⟩,(R u127 Z2850 127),(R (R (R Z4058 u22 22) u76 76) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6402,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2113,Z3106,Z4551⟩,⟨⟨(R u90 Z1268 90),Z6993,(R u90 Z1268 90),(R u90 Z1268 90)⟩,Z2358,(R u63 Z3272 63),Z5186⟩⟩,⟨⟨⟨(R u72 (R u68 Z390 68) 72),Z5606,(R u72 (R u68 Z390 68) 72),(R u72 (R u68 Z390 68) 72)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7472,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2645,Z3670⟩,⟨⟨Z693,Z6174,Z693,Z693⟩,⟨Z1931,Z7708,Z1931,Z1931⟩,Z2896,Z4168⟩,⟨⟨(R Z969 u67 67),Z6482,(R Z969 u67 67),(R Z969 u67 67)⟩,(R u122 (R u108 Z2165 108) 122),(R u127 Z3164 127),Z4708⟩,⟨⟨(R u122 (R u90 Z1332 90) 122),Z7078,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,(R (R Z2398 u102 102) u112 112),Z3372,(R (R Z5344 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1404,Z7170,Z1404,Z1404⟩,(R u49 Z2518 49),Z3498⟩,⟨⟨Z463,(R Z5801 u102 102),Z463,Z463⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7532 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2743 113),Z3762⟩,⟨⟨(R u79 Z742 79),Z6262,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2004,Z7815,Z2004,Z2004⟩,(R u122 (R u90 Z3001 90) 122),(R (R Z4286 u22 22) u86 86)⟩,⟨⟨(R Z1074 u86 86),Z6602,(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u108 Z2224 108),(R u122 Z3221 122),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5400 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1464,Z7270,Z1464,Z1464⟩,(R u113 Z2540 113),Z3572⟩,⟨⟨(R u79 Z550 79),(R Z6046 u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1791,Z7590,Z1791,Z1791⟩,(R (R Z2805 u86 86) u102 102),Z3863⟩,⟨⟨(R u15 Z765 15),(R Z6350 u88 88),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u36 Z2042 36),(R u127 Z3061 127),Z4368⟩,⟨⟨(R (R (R Z1203 u8 8) u20 20) u22 22),(R Z6949 u88 88),(R (R (R Z1203 u8 8) u20 20) u22 22),(R (R (R Z1203 u8 8) u20 20) u22 22)⟩,Z2343,(R u127 Z3257 127),(R (R Z5086 u22 22) u86 86)⟩⟩,⟨⟨⟨Z300,Z5443,Z300,Z300⟩,⟨Z1516,Z7393,Z1516,Z1516⟩,Z2594,Z3620⟩,⟨⟨(R u79 Z648 79),Z6122,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1912,Z7664,Z1912,Z1912⟩,Z2866,(R Z4076 u76 76)⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z6414,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,Z2130,(R u108 Z3114 108),(R Z4612 u102 102)⟩,⟨⟨(R u122 (R u90 Z1318 90) 122),Z6999,(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,Z2362,(R u127 Z3292 127),(R (R Z5316 u22 22) u86 86)⟩⟩,⟨⟨⟨Z406,Z5637,Z406,Z406⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7491 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2678,Z3684⟩,⟨⟨Z705,Z6190,Z705,Z705⟩,⟨Z1935,Z7744,Z1935,Z1935⟩,(R Z2909 u88 88),Z4184⟩,⟨⟨(R u84 (R u68 Z1010 68) 84),Z6510,(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,(R u108 Z2173 108),Z3177,Z4724⟩,⟨⟨Z1341,(R Z7091 u88 88),Z1341,Z1341⟩,(R u63 (R u15 Z2417 15) 63),Z3417,(R (R (R Z5348 u22 22) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z7217,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,(R u113 Z2527 113),Z3519⟩,⟨⟨(R Z483 u26 26),(R (R Z5813 u102 102) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7542 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2767,Z3794⟩,⟨⟨(R u79 Z747 79),Z6282,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2024,(R u122 (R u90 Z3007 90) 122),(R (R Z4296 u22 22) u86 86)⟩,⟨⟨Z1132,Z6658,Z1132,Z1132⟩,(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R u63 Z3233 63),(R (R Z5008 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5406 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1473,(R Z7308 u88 88),Z1473,Z1473⟩,(R u49 Z2545 49),Z3581⟩,⟨⟨Z568,Z6062,Z568,Z568⟩,⟨(R (R Z1815 u67 67) u100 100),Z7595,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u63 Z2826 63),Z3873⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R Z6362 u88 88),(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z3092 u44 44) u58 58),Z4460⟩,⟨⟨Z1235,(R Z6957 u88 88),Z1235,Z1235⟩,Z2348,Z3264,(R Z5118 u102 102)⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z5492,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u90 Z1533 90),Z7412,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u49 Z2608 49),Z3639⟩,⟨⟨(R u79 Z659 79),Z6138,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1920 u102 102),Z7683,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2877,(R Z4120 u76 76)⟩,⟨⟨Z934,Z6438,Z934,Z934⟩,Z2141,(R u63 Z3128 63),Z4632⟩,⟨⟨(R u122 (R u90 Z1324 90) 122),Z7014,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,Z2366,(R u127 Z3299 127),(R (R Z5321 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5679 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1617,(R Z7503 u88 88),Z1617,Z1617⟩,(R u84 Z2691 84),Z3704⟩,⟨⟨Z715,Z6206,Z715,Z715⟩,⟨Z1939,Z7751,Z1939,Z1939⟩,(R u49 Z2927 49),(R (R Z4262 u22 22) u86 86)⟩,⟨⟨(R (R u84 Z1018 84) u88 88),Z6538,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,(R u122 (R u108 Z2178 108) 122),(R Z3200 u58 58),(R (R Z4912 u76 76) u102 102)⟩,⟨⟨Z1356,Z7111,Z1356,Z1356⟩,(R u127 (R u79 Z2446 79) 127),Z3437,(R (R Z5352 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z7249,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,(R u113 Z2531 113),Z3539⟩,⟨⟨(R u90 Z504 90),(R Z5865 u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u36 Z1727 36),(R Z7549 u88 88),(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R Z2778 u22 22),Z3829⟩,⟨⟨(R u79 Z751 79),Z6302,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2029,Z3018,(R (R Z4304 u22 22) u86 86)⟩,⟨⟨Z1145,Z6694,Z1145,Z1145⟩,Z2295,(R u127 Z3248 127),(R (R Z5075 u22 22) u86 86)⟩⟩,⟨⟨⟨Z247,(R (R Z5411 u22 22) u86 86),Z247,Z247⟩,⟨Z1495,Z7322,Z1495,Z1495⟩,(R u113 Z2568 113),Z3596⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z6086,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u36 Z1830 36),Z7645,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u127 Z2841 127),Z3881⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6378 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2107,(R (R Z3097 u44 44) u58 58),Z4496⟩,⟨⟨(R Z1260 u26 26),Z6975,(R Z1260 u26 26),(R Z1260 u26 26)⟩,Z2352,(R u63 Z3268 63),(R Z5144 u112 112)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z5596,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1545 90),Z7427,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u113 Z2633 113),Z3656⟩,⟨⟨Z688,Z6154,Z688,Z688⟩,⟨Z1927,Z7693,Z1927,Z1927⟩,Z2883,Z4140⟩,⟨⟨(R Z941 u20 20),Z6458,(R Z941 u20 20),(R Z941 u20 20)⟩,(R Z2158 u44 44),(R u127 Z3153 127),Z4676⟩,⟨⟨(R u90 Z1328 90),Z7031,(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2384,Z3324,(R (R Z5326 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z5724 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1631,(R Z7515 u88 88),Z1631,Z1631⟩,(R u49 Z2707 49),Z3721⟩,⟨⟨Z719,Z6226,Z719,Z719⟩,⟨Z1943,Z7766,Z1943,Z1943⟩,(R u122 (R u113 Z2943 113) 122),(R (R Z4269 u22 22) u86 86)⟩,⟨⟨(R Z1046 u22 22),Z6558,(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2189,(R u122 Z3209 122),(R (R (R Z4939 u22 22) u76 76) u86 86)⟩,⟨⟨Z1388,Z7119,Z1388,Z1388⟩,(R Z2477 u44 44),Z3463,(R (R Z5360 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19690 ok19690)
