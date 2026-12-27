import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s23927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837765199141748782) (lf 57349) (lf 57349)) (node (lf 1564827) (lf 1135020364117164108) (lf 1564827) (lf 1564827)) (node (lf 59928551710789) (lf 6272640659568023879692) (lf 59928551710789) (lf 59928551710789)) (lf 137455262646450)) (node (node (lf 92918464454789) (lf 6420151563962208682000) (lf 92918464454789) (lf 92918464454789)) (node (lf 26940786647049) (lf 1004392886789505044) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410953392339) (lf 8707628904894762926116) (lf 120410953392339) (lf 120410953392339)) (lf 3277077)) (node (node (lf 114908697059465) (lf 7822239225953552613400) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416572945) (lf 120959097602096) (lf 35737416572945) (lf 35737416572945)) (node (lf 6241820749) (lf 108856349229104) (lf 6241820749) (lf 6241820749)) (lf 3162451)) (node (node (lf 1253401) (lf 837761894768394280) (lf 1253401) (lf 1253401)) (node (lf 532543) (lf 630578717843881992) (lf 532543) (lf 532543)) (lf 1974503) (lf 927831143100301328))) (node (node (node (lf 1335443) (lf 864791194952532022) (lf 1335443) (lf 1335443)) (node (lf 4362346513) (lf 1004392885984198664) (lf 4362346513) (lf 4362346513)) (node (lf 100344237589254090412032012) (lf 990868890009862156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16846315707)) (node (node (lf 11476885643) (lf 7084306408210998558736) (lf 11476885643) (lf 11476885643)) (node (lf 1053944579064422562) (lf 1004418175557320724) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995624981) (lf 7748515306650433257508) (lf 51132995624981) (lf 51132995624981)) (lf 3195173)) (node (node (lf 3422740499) (lf 1134990677303197720) (lf 3422740499) (lf 3422740499)) (node (lf 1466517) (lf 108864469516344) (lf 1466517) (lf 1466517)) (node (lf 138553297895580) (lf 1062960569982206000) (lf 138553297895580) (lf 138553297895580)) (lf 3539297)) (node (node (lf 3959660571) (lf 8855392010868080934952) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 747672308692598792) (lf 1597507) (lf 1597507)) (lf 15772246187) (lf 837759151089598488))) (node (node (node (lf 13221568645) (lf 1135009371618508858) (lf 13221568645) (lf 13221568645)) (node (lf 1400995) (lf 945860934235734024) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125265038) (lf 8707854071681992327180) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1007727)) (node (node (lf 79174300680324) (lf 9298023783451228373008) (lf 79174300680324) (lf 79174300680324)) (node (lf 1351139265060569100) (lf 909832139095752740) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 1540295949585891398) (lf 7305676356389798494246) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3326259)) (node (node (lf 46731190542357) (lf 7084369465202851627036) (lf 46731190542357) (lf 46731190542357)) (node (lf 104465886920854) (lf 122608700784708) (lf 104465886920854) (lf 104465886920854)) (node (lf 1876131) (lf 107759924707384) (lf 1876131) (lf 1876131)) (lf 3187075)) (node (node (lf 15944730714125) (lf 1080959575597350958) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 1062924286098276360) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7449960495) (lf 837759151358033948))) (node (node (node (lf 11208351879) (lf 131954482479180) (lf 11208351879) (lf 11208351879)) (node (lf 127005875314855) (lf 1004400582834143244) (lf 127005875314855) (lf 127005875314855)) (node (lf 925777) (lf 945837291111645204) (lf 925777) (lf 925777)) (lf 3195139)) (node (node (lf 11745222791) (lf 6420223625954293252120) (lf 11745222791) (lf 11745222791)) (node (lf 3288719401) (lf 105014501474342) (lf 3288719401) (lf 3288719401)) (node (lf 138003542139091) (lf 1062942977795948586) (lf 138003542139091) (lf 138003542139091)) (lf 3522881)) (node (node (lf 14295474325) (lf 8855392004271011168284) (lf 14295474325) (lf 14295474325)) (node (lf 16845856939) (lf 1004418179583852624) (lf 16845856939) (lf 16845856939)) (node (lf 7852564549) (lf 7674755370644922777670) (lf 7852564549) (lf 7852564549)) (lf 138549404860483)) (node (node (lf 121506572181645) (lf 8855419040162426601526) (lf 121506572181645) (lf 121506572181645)) (node (lf 50033081294923) (lf 945830696323792904) (lf 50033081294923) (lf 50033081294923)) (lf 13577312605488510795824) (lf 878304193193394216)))) (node (node (node (node (lf 1106053) (lf 107214061273134) (lf 1106053) (lf 1106053)) (node (lf 1826967) (lf 981902372551442508) (lf 1826967) (lf 1826967)) (node (lf 59928551710733) (lf 6567806579146423091212) (lf 59928551710733) (lf 59928551710733)) (lf 1675407238955302996)) (node (node (lf 756683911430455428) (lf 7822104113566684741648) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 92919941079177) (lf 1004396185324437524) (lf 92919941079177) (lf 92919941079177)) (node (lf 133605361377491) (lf 891802890870849572) (lf 133605361377491) (lf 133605361377491)) (lf 3424537)) (node (node (lf 114909770817673) (lf 837753098675372056) (lf 114909770817673) (lf 114909770817673)) (node (lf 32439284424723) (lf 12818743344) (lf 32439284424723) (lf 32439284424723)) (node (lf 6241755165) (lf 7785087024) (lf 6241755165) (lf 6241755165)) (lf 3473751)) (node (node (lf 10330428900450345598984) (lf 7822284270745919422504) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1581247) (lf 6124985639985762959368) (lf 1581247) (lf 1581247)) (lf 1974441) (lf 981874338628845584))) (node (node (node (lf 872488965) (lf 981884785264377910) (lf 872488965) (lf 872488965)) (node (lf 10805813393) (lf 122604673695752) (lf 10805813393) (lf 10805813393)) (node (lf 44535523139655) (lf 891789696731381772) (lf 44535523139655) (lf 44535523139655)) (lf 9298289549712696230074)) (node (node (lf 1155085) (lf 8855193839290336739344) (lf 1155085) (lf 1155085)) (node (lf 3288686629) (lf 1062972117538930708) (lf 3288686629) (lf 3288686629)) (node (lf 64327672045637) (lf 7674737337554715590692) (lf 64327672045637) (lf 64327672045637)) (lf 3162407)) (node (node (lf 10134659219) (lf 9298140881439586730008) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 120959097602104) (lf 1499191) (lf 1499191)) (node (lf 193522637176912) (lf 114356994572336) (lf 193522637176912) (lf 193522637176912)) (lf 3285391)) (node (node (lf 6107389979) (lf 9298239969427482083368) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 747672312719130632) (lf 680003) (lf 680003)) (lf 7584194637) (lf 927848735823216664))) (node (node (node (lf 11074183301) (lf 927848738507571264) (lf 11074183301) (lf 11074183301)) (node (lf 10773348921001831055364) (lf 1062954524547579912) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62127843434573) (lf 747678905225494548) (lf 62127843434573) (lf 62127843434573)) (lf 2056415)) (node (node (lf 1171471) (lf 1080943082922934288) (lf 1171471) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 990896932388569124) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430134423) (lf 936839987327270950) (lf 14430134423) (lf 14430134423)) (lf 3211577)) (node (node (lf 10182981046450943836164) (lf 864776895462899740) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953443865) (lf 1004418178912763974) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892515) (lf 1062958370958917688) (lf 1892515) (lf 1892515)) (lf 3416479)) (node (node (lf 10478164982626875817996) (lf 9298239972726016966702) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5302181895) (lf 936823494652919816) (lf 5302181895) (lf 5302181895)) (lf 16175194319) (lf 89620667269148))) (node (node (node (lf 13356032135) (lf 963883583041880142) (lf 13356032135) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 909832137485139980) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 132505178595473) (lf 8707745989688981749780) (lf 132505178595473) (lf 132505178595473)) (lf 3350935)) (node (node (lf 9346855575561) (lf 7600815246673852039192) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622121) (lf 1004423674591936554) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956933029675210) (lf 7305712387385840779306) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293509)) (node (node (lf 5838675991) (lf 6862972514117985091624) (lf 5838675991) (lf 5838675991)) (node (lf 1581243) (lf 1004423677276291154) (lf 1581243) (lf 1581243)) (node (lf 1876165) (lf 8117504252211544850506) (lf 1876165) (lf 1876165)) (lf 878287698908119056)) (node (node (lf 270363) (lf 954868679756578880) (lf 270363) (lf 270363)) (node (lf 120410416439435) (lf 8707529812508821061644) (lf 120410416439435) (lf 120410416439435)) (lf 16175194349) (lf 927848736896958504)))) (node (node (node (node (lf 1597573) (lf 981880387217866798) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 1135039055815114828) (lf 1318945) (lf 1318945)) (node (lf 59929625501773) (lf 7674611223571009454092) (lf 59929625501773) (lf 59929625501773)) (lf 8389615707)) (node (node (lf 5033271307) (lf 7084252365015470014480) (lf 5033271307) (lf 5033271307)) (node (lf 92919873962120) (lf 105013293023252) (lf 92919873962120) (lf 92919873962120)) (node (lf 8929206034056162730178) (lf 1062939679261065252) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 3391773)) (node (node (lf 936836693155233932) (lf 7896071238244798824472) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12282388627) (lf 1004411580500721714) (lf 12282388627) (lf 12282388627)) (node (lf 139103053766869) (lf 945863679390810160) (lf 139103053766869) (lf 139103053766869)) (lf 3490139)) (node (node (lf 88520954912905) (lf 9298023796645367906344) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 6272631650169745866760) (lf 1581121) (lf 1581121)) (lf 16040960235) (lf 1134996725959720976))) (node (node (node (lf 1409392645) (lf 1135007172595253302) (lf 1409392645) (lf 1409392645)) (node (lf 12953329809) (lf 882810539452432392) (lf 12953329809) (lf 12953329809)) (node (lf 12322920481182758518798) (lf 8117450174931155845132) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 14020102025499227553884)) (node (node (lf 42333143965709) (lf 8855220860888101011472) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315218469) (lf 105014366699556) (lf 7315218469) (lf 7315218469)) (node (lf 14832804051) (lf 8117513238520078680100) (lf 14832804051) (lf 14832804051)) (lf 3391789)) (node (node (lf 12013723795) (lf 756690504405811228) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 1004413780731969604) (lf 30239992635415) (lf 30239992635415)) (node (lf 193522637078560) (lf 1062970465587003440) (lf 193522637078560) (lf 193522637078560)) (lf 3506545)) (node (node (lf 14698127515) (lf 8855274920576303972398) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 8707628889501600137224) (lf 1728707) (lf 1728707)) (lf 1135039063399416036) (lf 1080971123154092056))) (node (node (node (lf 1105927) (lf 981891934036115520) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 860268902083624972) (lf 1368103) (lf 1368103)) (node (lf 5436465169) (lf 882786895388868628) (lf 5436465169) (lf 5436465169)) (lf 137454927200446)) (node (node (lf 3154239495) (lf 9298239956233342550032) (lf 3154239495) (lf 3154239495)) (node (lf 131403384971431) (lf 105014367256612) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430150809) (lf 891803990382542886) (lf 14430150809) (lf 14430150809)) (lf 3506491)) (node (node (lf 10537312403) (lf 927827290380402716) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 1062972120894373958) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 120954064437304) (lf 1990851) (lf 1990851)) (lf 3383707)) (node (node (lf 121506572230805) (lf 8855301946572114755638) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035941177349128326) (lf 7305793433487435923464) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040911055) (lf 1080971123422527516))) (node (node (node (lf 22541666230281) (lf 1135020368882270286) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 1004418175020449804) (lf 1384489) (lf 1384489)) (node (lf 131955422773392) (lf 747687701855387684) (lf 131955422773392) (lf 131955422773392)) (lf 3293449)) (node (node (lf 44533509398537) (lf 9297915701458217795608) (lf 44533509398537) (lf 44533509398537)) (node (lf 62126769446959) (lf 107764957872176) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956382669815962) (lf 1062942977796014122) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162443)) (node (node (lf 12282175639) (lf 7822203205952626606120) (lf 12282175639) (lf 12282175639)) (node (lf 2072763) (lf 1062970471157170268) (lf 2072763) (lf 2072763)) (node (lf 15369543845) (lf 990906275016179792) (lf 15369543845) (lf 15369543845)) (lf 878297594512916496)) (node (node (lf 10551816850932691550222) (lf 8855365002464456196160) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1053955576127045770) (lf 738667308461096972) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 132507124990160) (lf 981891932425502760)))) (node (node (node (node (lf 1597575) (lf 1135002774548742190) (lf 1597575) (lf 1597575)) (node (lf 270365) (lf 1004379691844468744) (lf 270365) (lf 270365)) (node (lf 51132458639373) (lf 882782497342357516) (lf 51132458639373) (lf 51132458639373)) (lf 16980599019)) (node (node (lf 11476770955) (lf 9297861653864642740240) (lf 11476770955) (lf 11476770955)) (node (lf 3959775243) (lf 891817739512496148) (lf 3959775243) (lf 3959775243)) (node (lf 8929206034056095482002) (lf 936838887815708708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3359007)) (node (node (lf 1543675923) (lf 954846689524023320) (lf 1543675923) (lf 1543675923)) (node (lf 102816619585683) (lf 1004423675128807474) (lf 102816619585683) (lf 102816619585683)) (node (lf 138553297944788) (lf 936857579513495600) (lf 138553297944788) (lf 138553297944788)) (lf 3440993)) (node (node (lf 720660063086346376) (lf 981877083783921704) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11806492703664705568800) (lf 8707601867903835865096) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16040943819) (lf 878294296514854936))) (node (node (node (lf 4630814725) (lf 102265520750650) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 909832137216704520) (lf 319523) (lf 319523)) (node (lf 114912858267791) (lf 8117477196528920117260) (lf 114912858267791) (lf 114912858267791)) (lf 139105000063196)) (node (node (lf 86321394720907) (lf 864770298393133072) (lf 86321394720907) (lf 86321394720907)) (node (lf 7315267597) (lf 882810541331480612) (lf 7315267597) (lf 7315267597)) (node (lf 14832803989) (lf 765703199339659302) (lf 14832803989) (lf 14832803989)) (lf 3162419)) (node (node (lf 14161436819) (lf 9297915703657241051164) (lf 14161436819) (lf 14161436819)) (node (lf 100617327796375) (lf 1004423676336767044) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892581) (lf 891820483057057848) (lf 1892581) (lf 1892581)) (lf 3309941)) (node (node (lf 14698111115) (lf 7896071250339426730030) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115943859833552900) (lf 891787497708060680) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 138554573168868) (lf 783715955829489692))) (node (node (node (lf 9597689991) (lf 1135014321366990912) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 860278797688422412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 663629) (lf 990873288056373268) (lf 663629) (lf 663629)) (lf 1056881)) (node (node (lf 11745239183) (lf 702645109854011416) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260774) (lf 105014500982822) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 93462246850602) (lf 1794139) (lf 1794139)) (lf 3408193)) (node (node (lf 10268876933) (lf 1080949679992700956) (lf 10268876933) (lf 10268876933)) (node (lf 12550824107) (lf 1062960575552520266) (lf 12550824107) (lf 12550824107)) (node (lf 1876069) (lf 8117504248913009967172) (lf 1876069) (lf 1876069)) (lf 95668450910254)) (node (node (lf 10805813397) (lf 1080963973643862070) (lf 10805813397) (lf 10805813397)) (node (lf 4765294601) (lf 7453376393276635529224) (lf 4765294601) (lf 4765294601)) (lf 1974385) (lf 878297596123529256))) (node (node (node (lf 79790579942186610048679940) (lf 1080981571400237142) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 1062972117002059788) (lf 31339370061863) (lf 31339370061863)) (node (lf 50033618231379) (lf 765702100364902436) (lf 50033618231379) (lf 50033618231379)) (lf 3490065)) (node (node (lf 82209907429036952849072136) (lf 8855220865286147522584) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7583703081) (lf 114362027737136) (lf 7583703081) (lf 7583703081)) (node (lf 8389369947) (lf 882803388063301680) (lf 8389369947) (lf 8389369947)) (lf 3359055)) (node (node (lf 12282159239) (lf 819747496258879528) (lf 12282159239) (lf 12282159239)) (node (lf 16980123805) (lf 129755190820972) (lf 16980123805) (lf 16980123805)) (lf 1892519) (lf 878304191582781456)) (node (node (lf 1564833) (lf 8855419045659984740416) (lf 1564833) (lf 1564833)) (node (lf 51132727140427) (lf 7674584201973245181964) (lf 51132727140427) (lf 51132727140427)) (lf 7718199347) (lf 1134999476013858856))))) (node (node (node (node (node (lf 155653) (lf 864786796906020910) (lf 155653) (lf 155653)) (node (lf 1826971) (lf 981901273039798348) (lf 1826971) (lf 1826971)) (node (lf 42336231399437) (lf 747674507178983436) (lf 42336231399437) (lf 42336231399437)) (lf 1675407238955417700)) (node (node (lf 92919001391241) (lf 6715299469142098378768) (lf 92919001391241) (lf 92919001391241)) (node (lf 31338833158153) (lf 860278798225293332) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605361361107) (lf 801730896981262372) (lf 133605361361107) (lf 133605361361107)) (lf 3293461)) (node (node (lf 88520417976457) (lf 8855256894083166552088) (lf 88520417976457) (lf 88520417976457)) (node (lf 62126769446953) (lf 122610311200816) (lf 62126769446953) (lf 62126769446953)) (node (lf 8389369941) (lf 114354578456624) (lf 8389369941) (lf 8389369941)) (lf 3293523)) (node (node (lf 31337759285257) (lf 8855274917277769089064) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 6567671468958578475016) (lf 516155) (lf 516155)) (lf 1892521) (lf 927848735286345744))) (node (node (node (lf 1597587) (lf 878307492667850806) (lf 1597587) (lf 1597587)) (node (lf 270353) (lf 860278797419986952) (lf 270353) (lf 270353)) (node (lf 100344827939109294114947084) (lf 1062926485121531916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16846250203)) (node (node (lf 13624369291) (lf 756683907336044560) (lf 13624369291) (lf 13624369291)) (node (lf 1053937981793255562) (lf 990896931314827284) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327135158341) (lf 8117450188125295378468) (lf 64327135158341) (lf 64327135158341)) (lf 3260709)) (node (node (lf 3422773267) (lf 8855392002071987912728) (lf 3422773267) (lf 3422773267)) (node (lf 12013838485) (lf 122608834625592) (lf 12013838485) (lf 12013838485)) (node (lf 1827035) (lf 945870276460675120) (lf 1827035) (lf 1827035)) (lf 3309923)) (node (node (lf 6107144219) (lf 9298113868637915480104) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 7231871349203642138632) (lf 565315) (lf 565315)) (lf 1941613) (lf 878304192119652376))) (node (node (node (lf 10000375941) (lf 105564055633984) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 1004418174752014344) (lf 1466531) (lf 1466531)) (node (lf 8781650092016033906830) (lf 1062926485658894348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 974959)) (node (node (lf 85771571798154) (lf 927820693310636048) (lf 85771571798154) (lf 85771571798154)) (node (lf 1433647) (lf 936853736860024868) (lf 1433647) (lf 1433647)) (node (lf 1540295949585891350) (lf 801731996492890150) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3424567)) (node (node (lf 10182728842672787832836) (lf 819740899189112860) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558569) (lf 909835989198389318) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925351) (lf 909835981346619448) (lf 1925351) (lf 1925351)) (lf 3219847)) (node (node (lf 51129237020685) (lf 8855392014166615818286) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026937276495052932) (lf 74774575710216) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7449731119) (lf 878304192388087836))) (node (node (node (lf 13355835527) (lf 138549404860492) (lf 13355835527) (lf 13355835527)) (node (lf 100617059360903) (lf 882810539720867852) (lf 100617059360903) (lf 100617059360903)) (node (lf 663569) (lf 990873288056438804) (lf 663569) (lf 663569)) (lf 3260675)) (node (node (lf 13892706439) (lf 6715371531134182948888) (lf 13892706439) (lf 13892706439)) (node (lf 4362477615) (lf 122606687518758) (lf 4362477615) (lf 4362477615)) (node (lf 121510733439131) (lf 93466273382442) (lf 121510733439131) (lf 121510733439131)) (lf 3547567)) (node (node (lf 7822122132367603810436) (lf 8043744272225569259548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 102816351084699) (lf 1062972121565462608) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 7748569368537659473990) (lf 7852564517) (lf 7852564517)) (lf 734170311808974864)) (node (node (lf 14832345237) (lf 864793388137316410) (lf 14832345237) (lf 14832345237)) (node (lf 99740291233316286277107722) (lf 990866692597579784) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 111225898279995991998988336) (lf 864783498371137576)))) (node (node (node (node (lf 1138821) (lf 927848737299611694) (lf 1138821) (lf 1138821)) (node (lf 1564815) (lf 1080981565829988428) (lf 1564815) (lf 1564815)) (node (lf 51132727140421) (lf 765688906225369100) (lf 51132727140421) (lf 51132727140421)) (lf 7986667575)) (node (node (lf 756688309476966532) (lf 8855121781696298680336) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11342766245) (lf 105013292957716) (lf 11342766245) (lf 11342766245)) (node (lf 120410953375891) (lf 909817289648767012) (lf 120410953375891) (lf 120410953375891)) (lf 3473689)) (node (node (lf 720655664502898824) (lf 864774696439644184) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289920813158002606098) (lf 14966226992) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8389369885) (lf 891820483057057840) (lf 8389369885) (lf 8389369885)) (lf 3539287)) (node (node (lf 84122774184073) (lf 7896071247040891846696) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564859) (lf 666607514862911496) (lf 1564859) (lf 1564859)) (lf 131956832239784) (lf 981891930814890000))) (node (node (node (lf 1409359877) (lf 981891933365026870) (lf 1409359877) (lf 1409359877)) (node (lf 12953329821) (lf 860285394489851912) (lf 12953329821) (lf 12953329821)) (node (lf 61028197556295) (lf 1062926485121597452) (lf 61028197556295) (lf 61028197556295)) (lf 2072701)) (node (node (lf 15944059559947) (lf 9297915697060171284496) (lf 15944059559947) (lf 15944059559947)) (node (lf 3288686605) (lf 122605479559188) (lf 3288686605) (lf 3288686605)) (node (lf 51132995510293) (lf 8707755005684329529380) (lf 51132995510293) (lf 51132995510293)) (lf 3211559)) (node (node (lf 10403094675) (lf 9298239960631389061144) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 12818743352) (lf 31339772796967) (lf 31339772796967)) (node (lf 193520221159456) (lf 990907372917112880) (lf 193520221159456) (lf 193520221159456)) (lf 3375473)) (node (node (lf 10537361555) (lf 819750794793762862) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 765686706665242632) (lf 1614019) (lf 1614019)) (lf 8389501005) (lf 963859940656201752))) (node (node (node (lf 13221666949) (lf 954870336271843392) (lf 13221666949) (lf 13221666949)) (node (lf 11342749829) (lf 1062972116733624328) (lf 11342749829) (lf 11342749829)) (node (lf 44535523155985) (lf 765693303735009300) (lf 44535523155985) (lf 44535523155985)) (lf 2056383)) (node (node (lf 3154255887) (lf 1134986279256686608) (lf 3154255887) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 1004423674189283364) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430036119) (lf 1062940778772693030) (lf 14430036119) (lf 14430036119)) (lf 3277113)) (node (node (lf 10182981046451145187332) (lf 7822284264148849655836) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11511056563710617518104) (lf 990900782491205702) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1990891) (lf 108859436351544) (lf 1990891) (lf 1990891)) (lf 3506557)) (node (node (lf 10478164980977407000588) (lf 7084387493895012302902) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 118211393151111) (lf 945830694041878536) (lf 118211393151111) (lf 118211393151111)) (lf 16175194287) (lf 107212853313564))) (node (node (node (lf 1122313) (lf 981897981551394894) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 1004413776973873164) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16107839694) (lf 8117459186528457113620) (lf 16107839694) (lf 16107839694)) (lf 3482023)) (node (node (lf 18143082815497) (lf 7822176175558769311768) (lf 18143082815497) (lf 18143082815497)) (node (lf 26941189333009) (lf 105014769909802) (lf 26941189333009) (lf 26941189333009)) (node (lf 8191345281055680184474) (lf 882798990016839722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3342661)) (node (node (lf 5838921751) (lf 7084333443002902364200) (lf 5838921751) (lf 5838921751)) (node (lf 12953542813) (lf 1062964973599031378) (lf 12953542813) (lf 12953542813)) (node (lf 1876133) (lf 8707800062571324244042) (lf 1876133) (lf 1876133)) (lf 756694357259911184)) (node (node (lf 221207) (lf 981890277923455040) (lf 221207) (lf 221207)) (node (lf 129206509461643) (lf 6125057699778824273932) (lf 129206509461643) (lf 129206509461643)) (lf 132507192107217) (lf 954870334661230632)))) (node (node (node (node (lf 1138823) (lf 981891932828155950) (lf 1138823) (lf 1138823)) (node (lf 2214830105) (lf 9298239993616737894484) (lf 2214830105) (lf 2214830105)) (node (lf 51132727140365) (lf 8117333081340843999244) (lf 51132727140365) (lf 51132727140365)) (lf 8389615675)) (node (node (lf 5033517067) (lf 702640711807500304) (lf 5033517067) (lf 5033517067)) (node (lf 1400875) (lf 122605479067668) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 90167738499108) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3473693)) (node (node (lf 936836693155233928) (lf 8855301930079440338968) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16308953267) (lf 1004417078058942514) (lf 16308953267) (lf 16308953267)) (node (lf 121510733455517) (lf 990899676335603760) (lf 121510733455517) (lf 121510733455517)) (lf 3318163)) (node (node (lf 10805780629) (lf 927833887450169384) (lf 10805780629) (lf 10805780629)) (node (lf 35737953509409) (lf 738665108900970504) (lf 35737953509409) (lf 35737953509409)) (lf 16846266603) (lf 1135014318145765392))) (node (node (node (lf 4630618117) (lf 1135014320695902262) (lf 4630618117) (lf 4630618117)) (node (lf 864779649611399312) (lf 1004410478170505224) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 114912858300615) (lf 8707745985290935238668) (lf 114912858300615) (lf 114912858300615)) (lf 16980599021)) (node (node (lf 5167521805) (lf 9297942718657935556624) (lf 5167521805) (lf 5167521805)) (node (lf 7315218445) (lf 122606552743972) (lf 7315218445) (lf 7315218445)) (node (lf 14295916741) (lf 945846089486581796) (lf 14295916741) (lf 14295916741)) (lf 3457325)) (node (node (lf 14161207443) (lf 7822176177757792567324) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1004417079266902084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 120954064437296) (lf 942183) (lf 942183)) (lf 3539313)) (node (node (lf 12550627475) (lf 864786791067549742) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 801715503818473480) (lf 1613893) (lf 1613893)) (lf 131957302051044) (lf 1135014318682636312))) (node (node (node (lf 2617319431) (lf 1080969474624847936) (lf 2617319431) (lf 2617319431)) (node (lf 30239724216359) (lf 1004384090159480844) (lf 30239724216359) (lf 30239724216359)) (node (lf 7583965263) (lf 909808493555744788) (lf 7583965263) (lf 7583965263)) (lf 8658067569)) (node (node (lf 5301985295) (lf 6198808653873847435288) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971407) (lf 860280998456541222) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761433) (lf 1062940778772758566) (lf 1761433) (lf 1761433)) (lf 3522875)) (node (node (lf 117108525670547) (lf 954848888547278876) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834533905444192282) (lf 122608835002438) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990819) (lf 7674755369545411149892) (lf 1990819) (lf 1990819)) (lf 89619861889040)) (node (node (lf 10537361549) (lf 9298023804341949300790) (lf 10537361549) (lf 10537361549)) (node (lf 1035945575395639430) (lf 7748515291257270468616) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911023) (lf 1134996726765027356))) (node (node (node (lf 1677860873) (lf 1080980471888609364) (lf 1677860873) (lf 1677860873)) (node (lf 26940786663461) (lf 990896930777956364) (lf 26940786663461) (lf 26940786663461)) (node (lf 131955422773392) (lf 7674593222366639472676) (lf 131955422773392) (lf 131955422773392)) (lf 3375377)) (node (node (lf 82208726765350394861289480) (lf 6715398552731947221016) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 62125695688721) (lf 122608700391472) (lf 62125695688721) (lf 62125695688721)) (node (lf 1810525) (lf 7674728333653995716650) (lf 1810525) (lf 1810525)) (lf 3375437)) (node (node (lf 14429659287) (lf 7895990182247599030312) (lf 14429659287) (lf 14429659287)) (node (lf 16980074653) (lf 1062972122370768988) (lf 16980074653) (lf 16980074653)) (lf 6912794663) (lf 819744752043212816)) (node (node (lf 1319067) (lf 8855392024062220468288) (lf 1319067) (lf 1319067)) (node (lf 1053962173196812426) (lf 7231862344203410636812) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1990771) (lf 1080956280485314600)))) (node (node (node (node (lf 1204363) (lf 1135014320159031342) (lf 1204363) (lf 1204363)) (node (lf 2214797329) (lf 860268901815189512) (lf 2214797329) (lf 2214797329)) (node (lf 59928551661581) (lf 891789696731316236) (lf 59928551661581) (lf 59928551661581)) (lf 16980599003)) (node (node (lf 13624254603) (lf 6420223621556246741008) (lf 13624254603) (lf 13624254603)) (node (lf 102816082649227) (lf 1004411578487455764) (lf 102816082649227) (lf 102816082649227)) (node (lf 1744981) (lf 1062939679261130788) (lf 1744981) (lf 1744981)) (lf 3473695)) (node (node (lf 1812111379) (lf 963853888912982040) (lf 1812111379) (lf 1812111379)) (node (lf 133603213598867) (lf 122607492825138) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510666338460) (lf 1062958370958917680) (lf 121510666338460) (lf 121510666338460)) (lf 3473761)) (node (node (lf 1269787) (lf 1080956277062467624) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705503264) (lf 6272640657369000624136) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 16040943787) (lf 783715955561054232))) (node (node (node (lf 9463472261) (lf 927848738104918074) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 1004413776705437704) (lf 417827) (lf 417827)) (node (lf 8781650092566125297862) (lf 8707773006888699510796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1056891)) (node (node (lf 86321394720901) (lf 7600923328666862616592) (lf 86321394720901) (lf 86321394720901)) (node (lf 7315169293) (lf 1004410480049553444) (lf 7315169293) (lf 7315169293)) (node (lf 14295802005) (lf 6567806593440074252326) (lf 14295802005) (lf 14295802005)) (lf 3195187)) (node (node (lf 7748434236364146507923) (lf 7084333436405832597532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855784546461073558) (lf 1062957277017636932) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1925349) (lf 945863679390810168) (lf 1925349) (lf 1925349)) (lf 3342709)) (node (node (lf 14698373275) (lf 8043645202929371578414) (lf 14698373275) (lf 14698373275)) (node (lf 125358554259650) (lf 909801896485978120) (lf 125358554259650) (lf 125358554259650)) (lf 1957999) (lf 878297595318222876))) (node (node (node (lf 10134560903) (lf 113262784528460) (lf 10134560903) (lf 10134560903)) (node (lf 100617059377319) (lf 860280996711710732) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436448785) (lf 1062930883168043028) (lf 5436448785) (lf 5436448785)) (lf 8657969217)) (node (node (lf 13892722831) (lf 7822122132363240767512) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260750) (lf 882810541465698342) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 882798990016774186) (lf 51133398278219) (lf 51133398278219)) (lf 3440961)) (node (node (lf 14295441557) (lf 1134992876326453276) (lf 14295441557) (lf 14295441557)) (node (lf 12550824091) (lf 1062972121162809418) (lf 12550824091) (lf 12550824091)) (node (lf 7852630117) (lf 8707800059272789360708) (lf 7852630117) (lf 7852630117)) (lf 102265520676922)) (node (node (lf 121506840682645) (lf 8855364996966898057270) (lf 121506840682645) (lf 121506840682645)) (node (lf 5436399625) (lf 7674737322161552801800) (lf 5436399625) (lf 5436399625)) (lf 62129722499121) (lf 819747502097350696))) (node (node (node (lf 84122371432583) (lf 1080983770423492698) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786663433) (lf 105012756643852) (lf 26940786663433) (lf 26940786663433)) (node (lf 63227757764691) (lf 7231889378995314442276) (lf 63227757764691) (lf 63227757764691)) (lf 3522833)) (node (node (lf 82209907429036952849055752) (lf 6863008534118911098904) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4362477585) (lf 122609505796144) (lf 4362477585) (lf 4362477585)) (node (lf 6241869853) (lf 936846584397054000) (lf 6241869853) (lf 6241869853)) (lf 3440975)) (node (node (lf 14429642887) (lf 7822239234749645635624) (lf 14429642887) (lf 14429642887)) (node (lf 2072733) (lf 6051162634893771505672) (lf 2072733) (lf 2072733)) (lf 16040911047) (lf 864780748316999696)) (node (node (lf 1826977) (lf 9298239982621621616704) (lf 1826977) (lf 1826977)) (node (lf 59928820162635) (lf 8117306059743079727116) (lf 59928820162635) (lf 59928820162635)) (lf 16846315731) (lf 1135014319756378152))))) (node (node (node (node (node (lf 286725) (lf 878307492130979886) (lf 286725) (lf 286725)) (node (lf 1237135) (lf 1080980466318344268) (lf 1237135) (lf 1237135)) (node (lf 59929625469003) (lf 8707610877302113878028) (lf 59929625469003) (lf 59929625469003)) (lf 1675403390463279188)) (node (node (lf 6198790635083801870468) (lf 7084234350616960499728) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061833) (lf 1004393986301149204) (lf 31339370061833) (lf 31339370061833)) (node (lf 120410819158163) (lf 90163711967268) (lf 120410819158163) (lf 120410819158163)) (lf 3326229)) (node (node (lf 114908697043081) (lf 9297978751853001097240) (lf 114908697043081) (lf 114908697043081)) (node (lf 62126769446929) (lf 129755190755376) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241820701) (lf 115454224302128) (lf 6241820701) (lf 6241820701)) (lf 3359063)) (node (node (lf 10330320810210796666888) (lf 864783492532666408) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516151) (lf 630578718380752904) (lf 516151) (lf 516151)) (lf 1974501) (lf 954870333050617872))) (node (node (node (lf 7158066364012550996100) (lf 107214598144054) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 532513) (lf 860280996443275272) (lf 532513) (lf 532513)) (node (lf 100344827939109294114897932) (lf 76973598965772) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16846250171)) (node (node (lf 13624500363) (lf 7600815242275805528080) (lf 13624500363) (lf 13624500363)) (node (lf 1053944578863022218) (lf 1004423673115541524) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 46734814781461) (lf 8707745998485074772004) (lf 46734814781461) (lf 46734814781461)) (lf 3309861)) (node (node (lf 5570256915) (lf 9298113859841822457880) (lf 5570256915) (lf 5570256915)) (node (lf 1351829) (lf 122609505796152) (lf 1351829) (lf 1351829)) (node (lf 1827031) (lf 990906273405468720) (lf 1827031) (lf 1827031)) (lf 3342691)) (node (node (lf 3959644179) (lf 8855401018067335692328) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 7674593206973476683784) (lf 581699) (lf 581699)) (lf 68727060930637) (lf 878307490654584856))) (node (node (node (lf 11074117765) (lf 107215269232704) (lf 11074117765) (lf 11074117765)) (node (lf 2751766533) (lf 990896930509520904) (lf 2751766533) (lf 2751766533)) (node (lf 1712209) (lf 6272631656766815633428) (lf 1712209) (lf 1712209)) (lf 14093889000144529899582)) (node (node (lf 85771370446980) (lf 954842291477512208) (lf 85771370446980) (lf 85771370446980)) (node (lf 26941189349415) (lf 1004417077119418404) (lf 26941189349415) (lf 26941189349415)) (node (lf 1540295949585793046) (lf 91263223595046) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 3506487)) (node (node (lf 10182981046451145187346) (lf 7822239228152575868956) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737953558553) (lf 1004413780866187334) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990887) (lf 936857579513495608) (lf 1990887) (lf 1990887)) (lf 3375485)) (node (node (lf 10477894764999764770828) (lf 9298113871936450363438) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630279) (lf 882780298319167496) (lf 1630279) (lf 1630279)) (lf 16175194347) (lf 864780749122306076))) (node (node (node (lf 11208417415) (lf 138551552344140) (lf 11208417415) (lf 11208417415)) (node (lf 127005875364007) (lf 1004410478438940684) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965201) (lf 81371645542420) (lf 7583965201) (lf 7583965201)) (lf 3285391)) (node (node (lf 13892968591) (lf 7084306412609045069848) (lf 13892968591) (lf 13892968591)) (node (lf 3288719377) (lf 105014769352746) (lf 3288719377) (lf 3288719377)) (node (lf 138003542139083) (lf 801734195918815274) (lf 138003542139083) (lf 138003542139083)) (lf 3227973)) (node (node (lf 1237015) (lf 9298140883638609985564) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 122609506091088) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 8117504250012521594950) (lf 6778560549) (lf 6778560549)) (lf 878285499884830736)) (node (node (lf 14832345229) (lf 8855301948771138011194) (lf 14832345229) (lf 14832345229)) (node (lf 99740291233317385788735498) (lf 6051198665889813790732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13577380161132323012656) (lf 878307491728326696)))) (node (node (node (node (lf 1204357) (lf 954858789453594670) (lf 1204357) (lf 1204357)) (node (lf 1826959) (lf 1080983764853276748) (lf 1826959) (lf 1826959)) (node (lf 59928820162629) (lf 7231889365801174908940) (lf 59928820162629) (lf 59928820162629)) (lf 2056315)) (node (node (lf 756688309946753158) (lf 6198808649475800924176) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11342766217) (lf 122605479002132) (lf 11342766217) (lf 11342766217)) (node (lf 133605092909203) (lf 936838887815643172) (lf 133605092909203) (lf 133605092909203)) (lf 3490073)) (node (node (lf 7674566190327676371080) (lf 7600923333064909127704) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11289920815357025861650) (lf 882810542271004722) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718556749) (lf 909834881834975280) (lf 68725718556749) (lf 68725718556749)) (lf 3359067)) (node (node (lf 10268893333) (lf 8043645199630836695080) (lf 10268893333) (lf 10268893333)) (node (lf 1564855) (lf 8117233999950018412552) (lf 1564855) (lf 1564855)) (lf 7315742795) (lf 1080953530431176720))) (node (node (node (lf 2483101701) (lf 1080963977066709046) (lf 2483101701) (lf 2483101701)) (node (lf 10805780625) (lf 105012487716872) (lf 10805780625) (lf 10805780625)) (node (lf 12322785372643846045710) (lf 7453367388276404027404) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 68727329366109)) (node (node (lf 42333143932939) (lf 6862972500923845558288) (lf 42333143932939) (lf 42333143932939)) (node (lf 7315267627) (lf 860278799299035172) (lf 7315267627) (lf 7315267627)) (node (lf 64327672045589) (lf 8707773020082839044132) (lf 64327672045589) (lf 64327672045589)) (lf 3424553)) (node (node (lf 12013707411) (lf 6420223628153316507676) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796951) (lf 14966227000) (lf 31339772796951) (lf 31339772796951)) (node (lf 193522637176864) (lf 1062964968028782640) (lf 193522637176864) (lf 193522637176864)) (lf 3457393)) (node (node (lf 10537361547) (lf 7822239238048180518958) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 6567806576947399835656) (lf 1630403) (lf 1630403)) (lf 110016824881924623630630988) (lf 963877532842246168))) (node (node (node (lf 13221798021) (lf 963875884313002048) (lf 13221798021) (lf 13221798021)) (node (lf 15369314469) (lf 105012488208392) (lf 15369314469) (lf 15369314469)) (node (lf 663631) (lf 8707628896098669903892) (lf 663631) (lf 663631)) (lf 1958111)) (node (node (lf 5301739535) (lf 8855391997673941401616) (lf 5301739535) (lf 5301739535)) (node (lf 91277957943850287122137102) (lf 1062954526426628132) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 999917328870719638) (lf 91267250126886) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326265)) (node (node (lf 86321931657363) (lf 8855301932278463594524) (lf 86321931657363) (lf 86321931657363)) (node (lf 1405154423445192728) (lf 1004423676470984774) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1925315) (lf 990907372917112888) (lf 1925315) (lf 1925315)) (lf 3539325)) (node (node (lf 10478164982626875768844) (lf 864791189114060854) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1035945575865442498) (lf 1062924286098341896) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16040943823) (lf 927848736091652124))) (node (node (node (lf 1140924423) (lf 1080977171206242382) (lf 1140924423) (lf 1140924423)) (node (lf 8486322021408760414342) (lf 1004417075508805644) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027440272) (lf 1062930883705405460) (lf 14027440272) (lf 14027440272)) (lf 3383707)) (node (node (lf 26939175837705) (lf 7895963151853741735960) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695688745) (lf 105015306240048) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956933029675162) (lf 909820588183715882) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424585)) (node (node (lf 10268893331) (lf 783718699239850024) (lf 10268893331) (lf 10268893331)) (node (lf 16980123835) (lf 115461539659858) (lf 16980123835) (lf 16980123835)) (node (lf 15906676933) (lf 8707854105766852788298) (lf 15906676933) (lf 15906676933)) (lf 878294295977984016)) (node (node (lf 221199) (lf 1080969471202000960) (lf 221199) (lf 221199)) (node (lf 1053962173398212802) (lf 6272631652368769122316) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16175194321) (lf 963877533915988008)))) (node (node (node (node (lf 1204359) (lf 1080959579020197934) (lf 1204359) (lf 1204359)) (node (lf 2214830097) (lf 8855419057754612645974) (lf 2214830097) (lf 2214830097)) (node (lf 59928820162573) (lf 8707628891700623392780) (lf 59928820162573) (lf 59928820162573)) (lf 8255135803)) (node (node (lf 9597722763) (lf 7822122127965194256400) (lf 9597722763) (lf 9597722763)) (node (lf 3959808043) (lf 882810540257738772) (lf 3959808043) (lf 3959808043)) (node (lf 8929188018558074372242) (lf 882795691481956388) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3490077)) (node (node (lf 936836693155217544) (lf 9298023787849274884120) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16308986035) (lf 1004418177570586674) (lf 16308986035) (lf 16308986035)) (node (lf 139103053766813) (lf 1062957271447273520) (lf 139103053766813) (lf 139103053766813)) (lf 3375457)) (node (node (lf 10268876937) (lf 954855485617045544) (lf 10268876937) (lf 10268876937)) (node (lf 70922862534705) (lf 738665109437841416) (lf 70922862534705) (lf 70922862534705)) (lf 15906726091) (lf 878287699444989976))) (node (node (node (lf 2483200005) (lf 864793393975787578) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 891817738707189768) (lf 1335331) (lf 1335331)) (node (lf 131405666967755) (lf 8707754992490189996044) (lf 131405666967755) (lf 131405666967755)) (lf 16980599005)) (node (node (lf 1946263557) (lf 7822239221555506102288) (lf 1946263557) (lf 1946263557)) (node (lf 3288637453) (lf 860285396368900132) (lf 3288637453) (lf 3288637453)) (node (lf 14295916693) (lf 990882085760368676) (lf 14295916693) (lf 14295916693)) (lf 3359023)) (node (node (lf 12013756563) (lf 8043537106642709839900) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 945863686705791044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942187) (lf 129750157590576) (lf 942187) (lf 942187)) (lf 3178869)) (node (node (lf 14698111123) (lf 7600923345159537033262) (lf 14698111123) (lf 14698111123)) (node (lf 5704884293) (lf 74770549178376) (lf 5704884293) (lf 5704884293)) (lf 138554573168874) (lf 756694358065217564))) (node (node (node (lf 4764803079) (lf 1080971125838446656) (lf 4764803079) (lf 4764803079)) (node (lf 56628003282983) (lf 860277698176778252) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436465169) (lf 936830091722620948) (lf 5436465169) (lf 5436465169)) (lf 1056893)) (node (node (lf 9731956875) (lf 6715317487938654404632) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 105014500917286) (lf 131403384938639) (lf 131403384938639)) (node (lf 1745049) (lf 7674728331454972461094) (lf 1745049) (lf 1745049)) (lf 3350935)) (node (node (lf 86321931657349) (lf 963856087936237596) (lf 86321931657349) (lf 86321931657349)) (node (lf 11585104751532957909018) (lf 1004417079669555274) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1597603) (lf 8117477227315245695044) (lf 1597603) (lf 1597603)) (lf 89620667195420)) (node (node (lf 14832345243) (lf 954863182198439990) (lf 14832345243) (lf 14832345243)) (node (lf 8486466157489704943750) (lf 8117450172732132589576) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040714415) (lf 1135014318951071772))) (node (node (node (lf 2751602697) (lf 981902379597906006) (lf 2751602697) (lf 2751602697)) (node (lf 31338833174565) (lf 1004423672578670604) (lf 31338833174565) (lf 31338833174565)) (node (lf 16107839632) (lf 8707610890496253411364) (lf 16107839632) (lf 16107839632)) (lf 3440913)) (node (node (lf 82209907356971112272592904) (lf 7084333434206809341976) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4362477609) (lf 108864469516336) (lf 4362477609) (lf 4362477609)) (node (lf 6241869909) (lf 7674737340853250474026) (lf 6241869909) (lf 6241869909)) (lf 3391821)) (node (node (lf 12282159251) (lf 8855220874082240544808) (lf 12282159251) (lf 12282159251)) (node (lf 1581213) (lf 120959097798748) (lf 1581213) (lf 1581213)) (lf 1958119) (lf 878301992559493136)) (node (node (lf 1319063) (lf 9298113881832055013440) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 7305649320498383061004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7852679251) (lf 1080956277062393896)))) (node (node (node (node (lf 1335435) (lf 837769597188259894) (lf 1335435) (lf 1335435)) (node (lf 4362346521) (lf 1004384089891045384) (lf 4362346521) (lf 4362346521)) (node (lf 59929625468941) (lf 909804095509233676) (lf 59929625468941) (lf 59929625468941)) (lf 16980598971)) (node (node (lf 11476787339) (lf 6715371526736136437776) (lf 11476787339) (lf 11476787339)) (node (lf 129204361715851) (lf 1004413777510744084) (lf 129204361715851) (lf 129204361715851)) (node (lf 51132995625029) (lf 7453367401470543560740) (lf 51132995625029) (lf 51132995625029)) (lf 3490079)) (node (node (lf 3422724115) (lf 981868287690899480) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 107764957872184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138553297944732) (lf 936859778536783920) (lf 138553297944732) (lf 138553297944732)) (lf 3490145)) (node (node (lf 1946378259) (lf 1134999473396219944) (lf 1946378259) (lf 1946378259)) (node (lf 96718788228421268019740704) (lf 747672308155727880) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16846250187) (lf 878297595049787416))) (node (node (node (lf 10000343173) (lf 963877535123947578) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 936853734980976648) (lf 1351843) (lf 1351843)) (node (lf 8191291231262545068174) (lf 8117504218126684389388) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1056887)) (node (node (lf 702640716170477700) (lf 7822284257551779889168) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1351106279309082636) (lf 891817740586237988) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 990909030104334484) (lf 765703199876530214) (lf 990909030104334484) (lf 990909030104334484)) (lf 3277107)) (node (node (lf 1220629) (lf 783712102170083356) (lf 1220629) (lf 1220629)) (node (lf 104465887019174) (lf 1062972120760156228) (lf 104465887019174) (lf 104465887019174)) (node (lf 1990885) (lf 990899676335603768) (lf 1990885) (lf 1990885)) (lf 3252619)) (node (node (lf 8043618171440365453450) (lf 8855301942174068244526) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 116561454579844) (lf 936823494652854280) (lf 116561454579844) (lf 116561454579844)) (lf 7584211023) (lf 819744752848519196))) (node (node (node (lf 11208302727) (lf 119859854393420) (lf 11208302727) (lf 11208302727)) (node (lf 96218610196615) (lf 105012756086796) (lf 96218610196615) (lf 96218610196615)) (node (lf 7583965261) (lf 81371645476884) (lf 7583965261) (lf 7583965261)) (lf 1056833)) (node (node (lf 11745222795) (lf 8855139800492854706200) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664227982) (lf 1004417077253636134) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12765696388745191309338) (lf 891806189405732906) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3473729)) (node (node (lf 10537312389) (lf 8855364982673246896156) (lf 10537312389) (lf 10537312389)) (node (lf 16845856947) (lf 122609103437898) (lf 16845856947) (lf 16845856947)) (node (lf 7315693637) (lf 8707854102468317904964) (lf 7315693637) (lf 7315693637)) (lf 105564055560256)) (node (node (lf 10805813389) (lf 8855392018564662329398) (lf 10805813389) (lf 10805813389)) (node (lf 5436383241) (lf 8707800026287440527368) (lf 5436383241) (lf 5436383241)) (lf 13577380161132323242064) (lf 878301994170105896))) (node (node (node (lf 92918464454791) (lf 1135039060579942512) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833174537) (lf 122604942688268) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438002440724053245970) (lf 7305676355290286866468) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3178773)) (node (node (lf 79724190736521) (lf 7084369463003828371480) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583834161) (lf 115461539381296) (lf 7583834161) (lf 7583834161)) (node (lf 68725718605901) (lf 1062947375842476080) (lf 68725718605901) (lf 68725718605901)) (lf 3457359)) (node (node (lf 14429905047) (lf 8855256902879259574312) (lf 14429905047) (lf 14429905047)) (node (lf 138551351525532) (lf 6124949611188743929864) (lf 138551351525532) (lf 138551351525532)) (lf 16040911015) (lf 878307490117713936)) (node (node (lf 1269911) (lf 981897974504865868) (lf 1269911) (lf 1269911)) (node (lf 44535388921869) (lf 8707601870102859120652) (lf 44535388921869) (lf 44535388921869)) (lf 16846315699) (lf 819750800632234030))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 95668450983982) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 1135023662652096588) (lf 1564823) (lf 1564823)) (node (lf 51132458688525) (lf 765688905688498188) (lf 51132458688525) (lf 51132458688525)) (lf 13724936101522781798484)) (node (node (lf 684626317392527492) (lf 684626313297985552) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920724719606218145800) (lf 860280997248581652) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 133604958691475) (lf 882795691481890852) (lf 133604958691475) (lf 133604958691475)) (lf 3375385)) (node (node (lf 114909770817677) (lf 7084387477402337886232) (lf 114909770817677) (lf 114909770817677)) (node (lf 1466419) (lf 129757338239024) (lf 1466419) (lf 1466419)) (node (lf 8389369933) (lf 129749620293680) (lf 8389369933) (lf 8389369933)) (lf 3424599)) (node (node (lf 10330428900450345598996) (lf 7600923341861002149928) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516143) (lf 8707493781512778776584) (lf 516143) (lf 516143)) (lf 1876137) (lf 963877532305375248))) (node (node (node (lf 1089541) (lf 927848737836482614) (lf 1089541) (lf 1089541)) (node (lf 10805813401) (lf 105012487651336) (lf 10805813401) (lf 10805813401)) (node (lf 1695823) (lf 882782497342423052) (lf 1695823) (lf 1695823)) (lf 16846119099)) (node (node (lf 7453250302387237781643) (lf 7822176171160722800656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 1062954525352886292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158293) (lf 882795694703280164) (lf 64327135158293) (lf 64327135158293)) (lf 3326245)) (node (node (lf 5570453523) (lf 8855419023669752184856) (lf 5570453523) (lf 5570453523)) (node (lf 11946721428) (lf 115461539381304) (lf 11946721428) (lf 11946721428)) (node (lf 1827023) (lf 1062963868517138480) (lf 1827023) (lf 1827023)) (lf 3244397)) (node (node (lf 3959644171) (lf 8855419032465845207080) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 8707610875103090622472) (lf 614467) (lf 614467)) (lf 8389533805) (lf 89620398833688))) (node (node (node (lf 13221601413) (lf 927847087293972544) (lf 13221601413) (lf 13221601413)) (node (lf 6778331173) (lf 1004423672310235144) (lf 6778331173) (lf 6778331173)) (node (lf 5436465229) (lf 8707601874500905631764) (lf 5436465229) (lf 5436465229)) (lf 2056431)) (node (node (lf 85771571798148) (lf 981863889644388368) (lf 85771571798148) (lf 85771571798148)) (node (lf 25841409253391) (lf 945860936114782244) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134471) (lf 882796790993518630) (lf 14430134471) (lf 14430134471)) (lf 3178809)) (node (node (lf 10182981044251920580612) (lf 837755297698627612) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772715033) (lf 936857586962661446) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892547) (lf 945864778902454328) (lf 1892547) (lf 1892547)) (lf 3391869)) (node (node (lf 10478164982626875818004) (lf 8855419035764380090414) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5839118407) (lf 891787497708126216) (lf 5839118407) (lf 5839118407)) (lf 16175194343) (lf 878307490923020316))) (node (node (node (lf 13355901063) (lf 954876383787122766) (lf 13355901063) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 891817738975625228) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7583965201) (lf 8117450179329202356244) (lf 7583965201) (lf 7583965201)) (lf 3293443)) (node (node (lf 1187857) (lf 756688305382555672) (lf 1187857) (lf 1187857)) (node (lf 7583703087) (lf 882810541734133802) (lf 7583703087) (lf 7583703087)) (node (lf 138003407855819) (lf 7231925411090868355114) (lf 138003407855819) (lf 138003407855819)) (lf 3260741)) (node (node (lf 3691192343) (lf 9298239962830412316700) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 990907379560972370) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1941733) (lf 8707800060372300988486) (lf 1941733) (lf 1941733)) (lf 734172510832263184)) (node (node (lf 8117288054694580748428) (lf 927847081589702720) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129207314800843) (lf 666609713886167052) (lf 129207314800843) (lf 129207314800843)) (lf 13577380161132188794928) (lf 107213658619944)))) (node (node (node (node (lf 1335429) (lf 963877534318641198) (lf 1335429) (lf 1335429)) (node (lf 8191210140627507527822) (lf 1135026961187029068) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 44535388872717) (lf 7305676342096147333132) (lf 44535388872717) (lf 44535388872717)) (lf 8389615723)) (node (node (lf 756688309946753156) (lf 6420169578360718196752) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11342749833) (lf 1004400583371014164) (lf 11342749833) (lf 11342749833)) (node (lf 133605361344659) (lf 990882084149395492) (lf 133605361344659) (lf 133605361344659)) (lf 3522841)) (node (node (lf 936828446616682632) (lf 7822284261949826400280) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12550856883) (lf 1004410480989077554) (lf 12550856883) (lf 12550856883)) (node (lf 68725718491165) (lf 936856480001851440) (lf 68725718491165) (lf 68725718491165)) (lf 3391835)) (node (node (lf 10268893321) (lf 8855301938875533361192) (lf 10268893321) (lf 10268893321)) (node (lf 1564847) (lf 6125057697579801018376) (lf 1564847) (lf 1564847)) (lf 7181262891) (lf 1080971122617221136))) (node (node (node (lf 4630585349) (lf 1080971125167358006) (lf 4630585349) (lf 4630585349)) (node (lf 12953329817) (lf 122604673761288) (lf 12953329817) (lf 12953329817)) (node (lf 12322920481182758551566) (lf 7674728317161321299980) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 14020102025499227619420)) (node (node (lf 1946296333) (lf 7084333429808762830864) (lf 1946296333) (lf 1946296333)) (node (lf 2885984269) (lf 860280998322323492) (lf 2885984269) (lf 2885984269)) (node (lf 64327135043605) (lf 8707800041680603316260) (lf 64327135043605) (lf 64327135043605)) (lf 3375405)) (node (node (lf 14161191059) (lf 7084306414808068325404) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 1004411581708681284) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585337443753263136) (lf 115456506216496) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3482023)) (node (node (lf 12550643867) (lf 8855256906177794457646) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 7674611221371986198536) (lf 1663171) (lf 1663171)) (lf 1135039063399416036) (lf 1080953530968047640))) (node (node (node (lf 7231862348606289805445) (lf 963877535526600768) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026913085091496068) (lf 122604674252808) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7583965263) (lf 765693308298412052) (lf 7583965263) (lf 7583965263)) (lf 1958079)) (node (node (lf 3154239499) (lf 9298140877041540218896) (lf 3154239499) (lf 3154239499)) (node (lf 96218744414351) (lf 1062972118612672548) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761493) (lf 882796790993584166) (lf 1761493) (lf 1761493)) (lf 3359035)) (node (node (lf 10268876947) (lf 9298023790048298139676) (lf 10268876947) (lf 10268876947)) (node (lf 1405158271937216536) (lf 1062958376529264710) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1925283) (lf 115456506216504) (lf 1925283) (lf 1925283)) (lf 3359103)) (node (node (lf 86322065875085) (lf 7822284278442500816950) (lf 86322065875085) (lf 86322065875085)) (node (lf 963883583311200390) (lf 74774575775752) (lf 963883583311200390) (lf 963883583311200390)) (lf 16040943791) (lf 981891931620196380))) (node (node (node (lf 1140924421) (lf 1080977173353726030) (lf 1140924421) (lf 1140924421)) (node (lf 8486322024707295297670) (lf 945860934504169484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131955422773392) (lf 747687701318516772) (lf 131955422773392) (lf 131955422773392)) (lf 3211529)) (node (node (lf 44533509398541) (lf 8855193843688383250456) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622097) (lf 12818251824) (lf 35737416622097) (lf 35737416622097)) (node (lf 9224371956933029609626) (lf 990885382684344362) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457353)) (node (node (lf 10268893319) (lf 7600842277067709333544) (lf 10268893319) (lf 10268893319)) (node (lf 1532061) (lf 122609640308818) (lf 1532061) (lf 1532061)) (node (lf 15906676901) (lf 8117513262709334491216) (lf 15906676901) (lf 15906676901)) (lf 783715955024183312)) (node (node (lf 188431) (lf 1135012667535753280) (lf 188431) (lf 188431)) (node (lf 981897982089117834) (lf 738667307924226060) (lf 981897982089117834) (lf 981897982089117834)) (lf 16175177937) (lf 981877088682983464)))) (node (node (node (node (lf 1335431) (lf 1080971124630487086) (lf 1335431) (lf 1335431)) (node (lf 4362346525) (lf 860264503768612872) (lf 4362346525) (lf 4362346525)) (node (lf 59929625468997) (lf 76969572433932) (lf 59929625468997) (lf 59929625468997)) (lf 16980599027)) (node (node (lf 10403029131) (lf 8855139796094808195088) (lf 10403029131) (lf 10403029131)) (node (lf 7181033515) (lf 1004410478975811604) (lf 7181033515) (lf 7181033515)) (node (lf 8929206032956583854226) (lf 891802890870915108) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 3522845)) (node (node (lf 1204243) (lf 927825091357147160) (lf 1204243) (lf 1204243)) (node (lf 16308920467) (lf 990896933328093234) (lf 16308920467) (lf 16308920467)) (node (lf 139103053717661) (lf 107759924707376) (lf 139103053717661) (lf 139103053717661)) (lf 3408225)) (node (node (lf 10805780617) (lf 963862685006004264) (lf 10805780617) (lf 10805780617)) (node (lf 11806208975238511067168) (lf 7674584199774221926408) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 15906726059) (lf 756694357796782104))) (node (node (node (lf 4630683653) (lf 878307492936286266) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 1004411577682149384) (lf 303139) (lf 303139)) (node (lf 131405666967751) (lf 7674755338759085572108) (lf 131405666967751) (lf 131405666967751)) (lf 16980484317)) (node (node (lf 5167620109) (lf 8855274904083629555728) (lf 5167620109) (lf 5167620109)) (node (lf 7315267621) (lf 105014366765092) (lf 7315267621) (lf 7315267621)) (node (lf 14832804037) (lf 1062939679798427684) (lf 14832804037) (lf 14832804037)) (lf 3506479)) (node (node (lf 14161240211) (lf 8855193845887406506012) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 1004418178778546244) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 106994141370981130044981282) (lf 7674728338052042227762) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277173)) (node (node (lf 12550627467) (lf 7822284274044454305838) (lf 12550627467) (lf 12550627467)) (node (lf 5704818693) (lf 882780298319101960) (lf 5704818693) (lf 5704818693)) (lf 138554371817700) (lf 878294296783290396))) (node (node (node (lf 4765048839) (lf 1135012670153392192) (lf 4765048839) (lf 4765048839)) (node (lf 88858040197222780681601030) (lf 1004392886252634124) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62127843434513) (lf 945837291111579668) (lf 62127843434513) (lf 62127843434513)) (lf 8658067521)) (node (node (lf 9731956871) (lf 7084252369413516525592) (lf 9731956871) (lf 9731956871)) (node (lf 855780147877691534) (lf 860285396503117862) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14363033752) (lf 801734195516145706) (lf 14363033752) (lf 14363033752)) (lf 3375425)) (node (node (lf 10537345173) (lf 981870486714155036) (lf 10537345173) (lf 10537345173)) (node (lf 11585104751532957843482) (lf 990902981514461258) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8929278100447367282850) (lf 8707773037675025088580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 107213658325027)) (node (node (lf 88521223348365) (lf 963870381587398710) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436399685) (lf 882780301540491272) (lf 5436399685) (lf 5436399685)) (lf 8855513644349823500462) (lf 783718705078321192))) (node (node (node (lf 2751668233) (lf 1080981569252753494) (lf 2751668233) (lf 2751668233)) (node (lf 22542605918217) (lf 1062954524816015372) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 765702099828031524) (lf 1728595) (lf 1728595)) (lf 3457297)) (node (node (lf 82209907429036952849072140) (lf 783709903146827800) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3288670225) (lf 111063492804656) (lf 3288670225) (lf 3288670225)) (node (lf 6241869901) (lf 8707800044979138199594) (lf 6241869901) (lf 6241869901)) (lf 3457357)) (node (node (lf 14429642899) (lf 9297942731852075089960) (lf 14429642899) (lf 14429642899)) (node (lf 2072769) (lf 122610311397468) (lf 2072769) (lf 2072769)) (lf 1892551) (lf 837759150552727568)) (node (node (lf 1319055) (lf 9298122889031309770816) (lf 1319055) (lf 1319055)) (node (lf 44535388921925) (lf 7453223273088327909388) (lf 44535388921925) (lf 44535388921925)) (lf 7852679219) (lf 1080971124227833896)))) (node (node (node (node (lf 1597579) (lf 878304194132918326) (lf 1597579) (lf 1597579)) (node (lf 270361) (lf 860277697908342792) (lf 270361) (lf 270361)) (node (lf 100344827939109294114947140) (lf 936825693676109836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16846315739)) (node (node (lf 13624270987) (lf 6862945479326081286160) (lf 13624270987) (lf 13624270987)) (node (lf 837765199679471754) (lf 1004417076045676564) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672045651) (lf 7674728330355460833316) (lf 64327672045651) (lf 64327672045651)) (lf 3178789)) (node (node (lf 5570207763) (lf 1080947480969445400) (lf 5570207763) (lf 5570207763)) (node (lf 1466533) (lf 122608700391480) (lf 1466533) (lf 1466533)) (node (lf 1135028616763703452) (lf 990902974870536240) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3514795)) (node (node (lf 1946378251) (lf 8855364989270316662824) (lf 1946378251) (lf 1946378251)) (node (lf 12953567392) (lf 6567788562548890320904) (lf 12953567392) (lf 12953567392)) (lf 16846250155) (lf 878301993096364056))) (node (node (node (lf 11074084997) (lf 1080971125435793466) (lf 11074084997) (lf 11074084997)) (node (lf 1368227) (lf 1004417075240370184) (lf 1368227) (lf 1368227)) (node (lf 8781650092566125297806) (lf 8707800028486463782924) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1056879)) (node (node (lf 702640716170477700) (lf 8855301925681393827856) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1351139265060618252) (lf 1004411579561197604) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 1761367) (lf 7231889380094826070054) (lf 1761367) (lf 1761367)) (lf 3309875)) (node (node (lf 46731190509587) (lf 8855220867485170778140) (lf 46731190509587) (lf 46731190509587)) (node (lf 104465887019158) (lf 107764958265412) (lf 104465887019158) (lf 104465887019158)) (node (lf 1876163) (lf 1062957271447273528) (lf 1876163) (lf 1876163)) (lf 3449251)) (node (node (lf 1286173) (lf 9298023799943902789678) (lf 1286173) (lf 1286173)) (node (lf 125357547602052) (lf 945830694041813000) (lf 125357547602052) (lf 125357547602052)) (lf 7584210991) (lf 878301993364799516))) (node (node (node (lf 13355786375) (lf 131952334995532) (lf 13355786375) (lf 13355786375)) (node (lf 100616656707719) (lf 122604942131212) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436448785) (lf 882786895388934164) (lf 5436448785) (lf 5436448785)) (lf 3162371)) (node (node (lf 13892706443) (lf 9297861658262689251352) (lf 13892706443) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 1062954526560845862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733439179) (lf 936842186350526506) (lf 121510733439179) (lf 121510733439179)) (lf 3506497)) (node (node (lf 117108525670533) (lf 8043735265026314502172) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550758555) (lf 945870283775557712) (lf 12550758555) (lf 12550758555)) (node (lf 7315693605) (lf 1062957271984472132) (lf 7315693605) (lf 7315693605)) (lf 119857706909763)) (node (node (lf 10537312397) (lf 9298113876334496874550) (lf 10537312397) (lf 10537312397)) (node (lf 180325276237832) (lf 8117513223126915891208) (lf 180325276237832) (lf 180325276237832)) (lf 13577380161132323242032) (lf 837761900606865448))) (node (node (node (lf 84122371432581) (lf 6198790635077291409424) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061861) (lf 860277698713649172) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438020455122562727954) (lf 7674611236765148987428) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3195157)) (node (node (lf 114908697059469) (lf 819738700165857304) (lf 114908697059469) (lf 114908697059469)) (node (lf 7583703057) (lf 122609640030256) (lf 7583703057) (lf 7583703057)) (node (lf 68725718605853) (lf 107756703383600) (lf 68725718605853) (lf 68725718605853)) (lf 3490127)) (node (node (lf 7896026202252887867526) (lf 9297978760649094119464) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564735) (lf 6272523563778688778248) (lf 1564735) (lf 1564735)) (lf 15503777959) (lf 107212048007184)) (node (node (lf 1269903) (lf 1080977167783411788) (lf 1269903) (lf 1269903)) (node (lf 51132458688581) (lf 738667312487628812) (lf 51132458688581) (lf 51132458688581)) (lf 16309182643) (lf 878301994572759086))))))
set_option maxRecDepth 524288 in
private def p23927 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a32fc65f000d0d4e1c1835286ab0e0c1aa435787060d5a1f1c3a707c511fe1d4847e9c9308947244e4585163912711c23f1c450f0e1d583c29c6309047184e29876238a26fdc5691bf537f61118dfc9ba719746e94e2f846238026f5c3af1bd537d62ff8df49bbb0ebc6ee4db5874636d26dec05f1b79361e1d78d86877f0eac1df4ddb8a46376a6d2c38f1b4936660238d949b1b14546c6404b8096366216cc38f05b10b7e1c782de8887149c221429f84820a7a151c24105450a8612082a089d3148c27443bd87560ef21ddc3ab07750fd61d783f487df0ebc1f743ed875e0fb221ec527087910ee293843a8883149c220433d871a0cf21a0c38d068112461d8849086cf0e2c1b3426d847e09b2134c23f04d109be11f826e854b0904152449987621262249c3b10925099e11f826687a70eb41e944cd8a4a133219dc38d06750cfe1c6833e863b090c18e42a784820a9a1eac3ad07a90f461d683d0879b0eb41e643cf875a0f3a1f8c3af07e10fce1d783f2892f0ec424b44f18a4613c2276c52309d913ae29184ea89df148c2774e2187623882707c2411c1d15562aa8e2e9b730e346dc4e5f808e0b5a72ec11300c209aa72dc1871cb31c64344c73f0d110b6e133826d0afa0b6a356c73f0d591b0e39f86c29caf08b40894e558d061ce2729c0611ca209aa16ac65105aa083a728c0e101ba0092727c0110a7e031a726c547003209aa725c38d02e20cfa724c65d0a59390e17b82f9117d38e632e8505028238e46f38e42892b0ec424a4e47871e03646d24e45847a15e46f9800904d9390e10b81c78342071a720c1b901aa083a34bc6e30d2d38ce1128e329c7f08b40cc4e3d8b8e17142ab4e3b871a05c419d4e39843214142964e078ae2381a24ac5ff092938de5558b6f094a2d0271acd1718ba1294697449582721252719c65d0a5a37543364e31875e16842ab4e2f8a8e00641364e2d83e607f40cc4e2b83f608240cc43c3809a0f0a714c12f092d389e00880190109389670f8e2380ba09b2710c5230a4a124270fc57d0ca10c2e11d830a9c3b089c0cc4e1b876204bc24a4e1987621252338c7130ce1385e3f487a90692212270ac03d032a022a709c3ad0aee0f42708c23f0af209a2707c5a1014a0a9216ec38f05b9310616c8c398ba6173c2ab4c319872383c61884011881383e61c8e0f07fe30ca707c405187330ec61c84171859383650684f91421357620384031ab900ce0198e0b8aba0ee2374c7130dd11a0e38986829b930e8c20c81c31b6a3724704c6eb0d0b1b543424e07809a031a5efcbdf17c6128c5ea4d6b8afe35aa702c5670af23792701c5bf070e0bcc06582ca9c030364088439b8caa0e04112839a9bff16fc2d385e29bfb1964233852e9bf715ac2b38ca49bf3045433e46b99bca194208ac7410d71043e08a81f7021d37de06d810c9abf37dc2b1855f1abd37de652855b194d37d609c849886670e141994df38ad6031a6e9c3811ba537c61d6806301ca0f526f7c56b1bdb01140634deb81360fba6f4c52502f600940d5820e8d6b1d4435a4de78e2e1a463a486909bcb186430b85569bc70364089424f991a332413b8bbc818f08f412740c38186002c063426b847e09aa6c3c09b07e135ae11f8d86986f349c2008d1c985f30dc6ad8c2f1aa530de61b8403080230fa61bcd6b083630da6f0c59d07e20fb400e861f0aad0e7e1c4839e985f10242008c2e9bbf16fc17685e4887f149c072843e9bbb026c1f94ddb8c3e120c2764dd98ace16542d94dd78a5e375636f871d8e3e1c726e9c225073937461c586251b9f17143284dcd8a460e2c3138650877f012c1df4dcb81b208c40854dc9895e04740a449cd86920d1c4e64dc78d4219be3a1866e9b8b172c2f84dc383ca03126e0c7050ea21a1a6dfc6370b6936f629f853907a11cf60df81488e4f0d7c10746e58dca1cf43934dbb83ba040c05e46658cca1cdc3034db982fa0cfa378c6f10e821a7a6dbc01f00160efa6dac561006e12bc1dc4db38bd219426d8c4a7023e05226d7c21903e214b434c87510e2936b60a48dab8d461a0639486809b5317242f84da783ea0d026d2c5cb05b9367e6cf82b7056a2e1a6cfcb7b05722e62047c099017902360478009011904ae1d785a1014a0fc2002c0050006367a094c12b0252083a21fc5d5087d368e1c782da9b43149c2ea84429b3f17dc1854d9d8a4e10fa6cdc7410de11bde39786f68d9b1014689417382e6083a334c6690d991af633286bc9b330eac25d83bc8d571d0c35542d7875615a41df4029871e0b5a013c02f005a00a40138d971b2a2fca1e0c3ab0781365e2b5856917e51aa63a086a89b2b0eac1df4d938e3619de39786768b7308a405d81e682f705dc0bd80248b6b16e429d85b49b2305e40ba80249b1f05bc0b680249b1b186c0d884ec9b17032c17780f89b13159c2f84d8780d209b23a2c6cf0ea21d12336c381073519ae2df845d0cb2032c111852f0e2a1c6c336866b0e1a19dc39684dd01ee10242f14d8580fa02040124d83815e03ca6c0cc15180e0aec6704c15856e0ad41548c149aff2fbc64882b318ed2ffe65b8c9305722ffa6bec2bb056e30926bdc4a9093a353a6bbcd7710aa1df417988049aef35dc40b82ef0f1d35e6230845908c623226bbc2f1060a1dc26bac06100ca083a6b9c2250731) (q (ReplayFast.packedGroup 6 0x13327abc5fd0ca118c630986308e130c5c193466b85e619aa37ec0cd0e121c1437e8715086218fc7a74dc79b8e09227aac0d501ae00920d6c1ad0356067e03f807b004902b6056819f03913d4e32a84f90a5d35a627b83e1088e35a27a8c65d1e9d3bce11184551de53d3e11184630a613d3614a83569e97142c0e44f498a161a5a7a3c0091e8b15e41364f439b220094188833e9e830264062495d88c211344ae4f3f8432068c27d8e7d9cfa14b279ecf3d182e0adc5f84f3d85760ae46424c2b98560ad464d4f3982fa13326b6c6111d2d355610f8188826f30c439b8d55083635b2099c1370266083a4b2c5070a1213dc4b2492b9e7216a44954f3b888611aa79cc5ab0b4e247a79bc231073d275e0b3816913ad3cd6005801301153b1610f8ec49e67002400980c4835f0e2c0d7820e9e6318843128d890aad3be615185cd1df13cbe2ea80e508813cb61578ab0866705ac1994f2b81323ca62cb82a29cff0a8c04e809902211ace1128e7e8d5f0a5415f86af0d661ad436e82cb0c7e19b2793c2f7015e2fba792c0cd042a1154791ced91e43364c07b46998d3203da78fc03b01791a4e10a869303893c7602982589e1317547844f1b8052081419d4f1980e6062278bc59f05493c5623a8d269e2718443184f11807a021a787c6fd0e353c3624c84bc9d2f195474b4f0b87620ebc2754f0981ca0b72199c60b06653c1e21f8e0f1cc919ee32982150b4e02bc33d4ecb9d961bea782c1b5041d3b0e34a86d08d2f06843098697039135762d382ff08ce19546fe8ec30e3619046ae435587061b3c333835502ca0c1c19f4f0384b600a410283409ccb03947324f01807a38140124eff9c0a0212720ce410a593bf60ff81129df701041de4ef98b4236726ebc2251bad30de61b8d0e9def1c1c38c470f8e1e1c5a77ac66d03921a5436f4ef3819a03da778ceaf0e0a1c54298431984c60c640124eef835606b46c246bd817637a2331c6bd0cc53bb60d581ad00493bae0b381888d3319dc34c4e838cae3a0a774cc2118320ffc60e4ee788063452772c3e10b8610ba771c5c305953b867708419080e3432770cd130806347a76fc6ed07bd3b7606582ef01ed3b6e38a852a9db3142c32a852e86af068430983569daf165c1504c11856a304276ac2250cba14c20b9c52502e53b4e32b8ed18cda18c439186d89d9f088417d80b31d051bbe377871a829b05540a680249d9b0a541ab4ecb8e0e1312764c07301f1179e06481ed0bcd3b1e38e85289d8b14c472c81889d8719647218dfc9c0702bc7014ec1808e0ef275fc02905ba173c1524ebd8342072434887170a553aee35386ea9c070bfc065829501ee380c75cc6b50ce53ade041822d1d521a36102819887330e6434681889d6b36441a04eb381a610c2758c62709e13abe1e38ead8c163aae0b584c49d53020c753c22d02153a965fc8c110552307a751c043017d3a0e3368e8301ed1d3606b81128d2f18c434b874c9d4306a430a83569d3f05c41a04e9d80ba09aa74dc2a306cd3a6632a85070b563a5e721852e9d2b15e41354e93836213ba748c57f07a53a3e0ff810c9d1b184426e4e6d844616f43a3ce6f0bc51cae30987470b7e0a5439586b50d9e39b416545e786ae0a4c6d145e18bce18fc2f04e8b842e3a12744ce7f1d0f1b7c38e85309d0b196c3364e838cf21b7a740c0d91b4539fe32e866c9cfb379c0e44e7b81b2399a6ebc65d1bae19b273cc1a1039139de689840f184139d604d80c49ce7103460c4e719bce14ba31dc63b0cd91cce37087329cdf39a4298468d8d1a1b7a736c1ed06ad39ae70280889cd31c743984e678b96368a732c5d51b450b362e182cc9cc715e47114e618ad20eea349c0fb0cee1a4a729c52d1c8718c4720c7230e2d389636f871d1c91382e115839e9c0b016402d820e9bff001c34d4de1845e0e7a33dc0f70bc619ec3994dcf8b9211026e4c013010936ee06680f89b4f321c2b08c929b17128c6284d8397022f041598baa9ae7023c05e80dd0051357639285e29883172c16c46d38da61c82317c62f0ab618c216ac38f05a919ae27b866a85b708fc16d4751871e31023a7c23f1c491d2611f8e528e8f194c6ff4743842a360a3a0c2f51c851cfe2918e408e6f10246ae4033883600ca397c6191b9d1cb611f8e048e530e8c705471f806e3722389c1f91b4d1c4601d8dba87cb0ebc6f0439d87020e72165c38705950e9e1d383e48dc708846c54335870a0cd212cc23904b1095e11c8256859b0e1c16642c9870e0b2219bc385066d092611b8248861b08ec186447d870235ca1ccc38107310e5e1c0839687730e8c1dc43a9875211f2370c6e30dc11b4e37186d28d1f1b8c347467b8dc619ea0f8c71f03e11a5638f86948dff1c7c37f46d58e3e1c4233cc71f0cf11a3638f868c8d4f1b5435346c18daa1b02003c713000d1c0e38987028e4b1cbc39646fd8e5e1bf2377c72f0ddd1ace39786b28e0f1cfc38346ed8e7e1bb2391c7490e8d1c3e3a4870e8deb1d2437a46b18e921ac2322c7510c89199e3a886668e1b1d4438647058ea21c1237cc7510df11b3e3a886ce8e031ca439b46cb8e521b2a364c7430d91197e3a0865e8d3b1d0438046458e9e191229bc7250a6d1a6e391853683e31a740f846998d3607c2333c69903e1001e33380068cc7198c00346618cc2) (ReplayFast.packedGroup 6 0x15942b18b3e8c130c8457086090e7a29ec57083210c121cf45288ad714de00e459a805104e6297239eca670e7a2a1c56b8aeb143600e412486a50d06051c0a48181037e2a64526818316551cf601c8ad707160e342578b4b04921a9435186830e0218142f9831d022e1cf45484b4b895e00e4028827301862bf40df85f51caa36c25a3c01b001a03025a1c03b010e2c9e00980c0953300ec7b04a91801a006c05f4a8795320142304c3210c122944533ca8b0ab60aa4543460980a22a4413a80e715c200e456b82490d4a1a8c34186710dd21c045908b270c12299c575c4a516d9299e028803901ce09d412486a50ce22c84341803907160e345268a67063a2d0c08b873c94cf152c5338b0905522baa5a1c03b07160e3418e8a4180360312304cad7095e36d45208105168612bc3044b43895e2b5c1c5838d1b6205245af8117081a102c18e8b6b16ce152c29e8a598c6e16da304c38b071206fc52c8608964f014401c827504921a8c3808ad714de129451e8a7a95232b841908b43152200e456b8b2716562cd659a8248968701441398aee95c32b845314b358bea129c7b24b2180a6060c03c4ae195e2156c1548ae6953309cc13a8aee94cf0e2c1c78f92948b128c30243e389b60f8a51cc2e505f626f250bc2f3060a23d21e0c11f1b62181c27f847e80a30f047c48051142e0e341c78e11051a0a2c7c28f9f071a0e3c708828d1f0a28e457a83d9144d28e61c6838f0af209bc0098009056a0aa47c18a5b1457077c0624a17871a0e3c708828b157228ac5784051942e2c840288b3e94570aa47c18ae69437047c5334051871a0e3c708828d0af209bc0098051001209c41458f85147228ac54c8a1a945700e42b282490d4a1a0c3388ae1166a051c0a5811d023e06fc5338a4514552cd60c18a4c95c312941938a6795ae2db2522ca6700f2039c05f4a39871a0e3c708828d05163e147cf4a35823a047c55a8ad7158d285e590838d071e15e4137801300a200247088271051a0a2c7c28a3514723e7c2b0803904921a8c3808a17148a060c54cc3d9153129162b08a1b095e2914520ca3d1481291656b8326942f158401c82490d4a19c43418a1701ce01e450d84af028e047408f8a2b15ae290250bc5610072092435286e90ce21a0c5228a1b095e052c50b81bf017d291653383d9017e2a640df84af029528e655c8a3115e22a542b1802d03060924352867100f2039c07680c114c528d6590838d071e15e41378e1104e20a341458a351572158c518802d04921a8c38086a50ce200540098051001228e4522807901ce0302522c56303be06040b1849b0302058c25a8b35147b17d43024a3995e20ad45314a35871a0e3c7088271051a0a2c7c28ae1146a12a452283d9169528d651a802f0ac20f641ee8abd16962d1c12486a50dd20ee41ff841716863e845a74a358ac2287c51a8a450072092435286e907720f5c1ff8417147a28e45248fa18b2a2de62b385ef0b652b861c6838f0af209bc00a801300a200247088271051a0a2c7c28b7915c23e7c10581f9021615841c683890072092435286710dd2285c5338073097222d41a288bc942f0e8c51a8a1707ae00cc51e8a490bde11d25bcc49b09462b840f1816303022de47cfcabd07b2287a5bcc561007209243528671041607e4085864f14ce28d452083d7147a11b428d84df0885299e03c83d915ea03b45334b21871a0e3c708828d1f0a2c7451683d916412dc65bc84a916e13e0e1c5838d071e0a847c1829e9f3b078c0b14f9b8bb216ca7ccc5390a8616ca7cbc38b071a04b418e4f958e0218127c9c099054d3e4600480c09f1f041423a4f8d87160e3c7c5c5a1014a0a9a7c4c56907820e341c7857904de00246ca466b8a860fc230ac1a90c2a19aa7c3c56304913e161c6838f0afe01a41374f838a86004c1374f818b2a37727b0c087002602fa570c1e101892b7e2638adb80be0f4a56cc4c709ad2ab60f2837c944706fc52c43c187822ab456c8a228ae3060c2b84ad987822ab42ad8f7d1ec10f0e02383c295af0e2c1c68ad5827217fc18e4ad38b2a16ba541c5691ebd2966315837c94472b4c1548ad48787159c6ca43c1878601146f9828f078229641928a8287830f0c0228df3051e288c56c831f064a0f0456b8a8315c200ac7c08f7a8ae30e2c1c783890ae1296609e83c30ab62b4c56c8207071607e41c78389144606640c18571920e0a5447a455b87160e3c7b743c3878629641928a8300622b8418f8ad715b2081c0fc83890782156c7038df315b600fc2b08a2303323dd40c188e48ab70f0c1928a8314b22b64103820b03f20e241478a230216066456a818301da22121e1ca59064a2a0c0188ae1063e2b5c56c83c11ef6156c56f8f7d15a60aac56a43c18ad60f0a026c04d0ae20f027c0cae10ac22b6c7bfc04d05ad0f0e57083251506126c25783c315b53df61c5838f1dad3dee2fb811d1ef20d147b94f758bee04747ba8f7986163dde08a87350c093dd61a38f73828e395672a86049ee33d941244f6f81320a7a7b6c035028e36ac1244e1b898e386a7b5c4c71ed315dc1e94f678bf2049c1d44f658c0a3d8e38086a29ec32b7c15d8a589ebf01046ca4f5d8dc6364c7a74dcf871a0e3c02e82668c8b11a46e743838706184c3224f598a8a0f447ac4f5b848208fc16c4f59891a))) (q (ReplayFast.packedGroup 6 0x325a7f6ce13079a132c13183408ddf1bbc2984feb86be028475f4fe986be0a927f3c09900513f961128fdc9fc70e7c7f0c22b01853f467e88fdf840a042a6eac0db0bad11f67248dd508f93f7632e8e8708f93f6e0f280c29fb304cc24c4fd784b60d027eac25b1d3d3f4e21a812a9fa314ec29c864f1f72042c7e7cef501b2175a7e6c05f1c253f2e17d82f7131d3f262ea846a9f8f08a47e2c46b02253f0e1ec8caa9f8303640144fbf8e361c942ee4fbd81b23276114811297ef2fdc64e840917e52fde20d840117ed3eee00980869f7307cc0ff810a9f6f041401d80c09f6b266c2d589a89f6710d46c34fb180be0f426dec4371b793eb629d85391f593ebe114810a9f5b0b44135801305453d2e16882a08d5f0b8c3574f318c8e3cc218cc24306312c8613e8b209adb13e46b646fd88a21bf26e7c2191e951d3e6e7874e9f4f0b947d347ad84321eb2771c2231dc53a4627d8e90894300d4124412189420482772c0d31dc93b761108edc9c3712d470d4ed984323b62019c3a3006511f632e847c9e0b00fc782464581b619126c6c5231b193eae0f981ff022103c607780f116f53ea617182e10fc53e9e170876a9f4b011c73a4fa389be0fca7c9c5131f253e862b582909f3f026404a8da29f2f14bc78784309f2712047c4c1b109d93e1603b83471aa93e0e32386011c793de60fe81f503cd3d6600a81771eb13d8e2bd83d09ec3018c1074f5388b2118c22688c2885b033422a842c9e4308a406b820e9e0b0a3c6f94ef58a4e036c10745b983fa16e23d6c4fb0a591eae3d587ad0aad3ba62e685569dc70bcc06584671e4237f22dcc22903ce16e405c8d8e9d170bf47454ee181320a9239fc6470c71067e116873f033e148c7824ed1844e3adc04180bb0172363c0cc4e9183463a0a747c22308aa3d4a741c219039139561fd842913fd28262fb830a92c71494291850909f628224aac5250a46255427b89629b5b13e44904121823e0482563c0351b5a092229ac527158d0f8e26d853507c538960ef8ea29bf3129c3024df5889a267a6d8cf630491314e01a814696db02641514a8f954229445474b6b8972146a583c2bb160d2d7e2358b3295c312e45704b4f8c6e14725a5c46b16a92cfe2cb82a4966b089432e8e2507392a3615c8a8c965701740454aeb856a2c0a570c525032a135a568c2b515e52b3673485e295132a241558a8c9593148c2938dea958f04142364ac38a4a12dc26b4ac1821611b255ac53b05492ab629181e50a352a9e29285271435199633286e6954715b4543c4b7077519a633486ea94ff148c29380a50b420fd253dc63f0a5d29c6292852314a129be27d891c84c30cfc1a0831304c2155a533c0d31dc5298673485e494b314942918117023e04745388a610bfe126252ac12f092529461d88df4949b148c2938a1f8b2a0fb250dc05f079d26b632b86111da1238e7708ee891ab2f9c629840318a122d60348e90910707cc74743e38122101c1f14703855e2ec229ac53508fd13a630d84e88d77165c2db46ab8b2e16ca34cc59507e11a4e2d083f28d0b06c4278466184b21aac33046698d0a051a301caa3082e2a9a1bfc5630bee092418581150d3d0d2e304832684af100453b41a9842e3bd20adc1270bf211fa091c55b15cd00063048ab9156e2954000812307160e240ad8a7f095629320adc38b0712077c1be41238c56048c563837b09362ad4028832b15a20c9c2b085f70c06010c097873b02c619a40c08195069a09f450f412389462b42000c0010ac22b42090c4db08fd001608e8037028e37e41854001956a295439e8a7f000206040028ab500a20cac0218ad10bee18140ef873502c6045408b830a800b2ad439e8a7f15a2001425a8ac6800b17dc028832b024e3de2000ca7f00a20cac52a8001024604840938ac7000a2b0c47184b506fe0e341c78389135a273c45a80cb05de088434c4005896a06a41ee8a1e800329fc52a815b00022b44028832b0bee0c2c35f81150e061ba439a83b914b2102c20683f708fe2b245668ac1158e137c7c0400180a20cac0008ad1000a1aec35586c9156209e412b82e3069506a61c681951201056e53f8051065629541c6838f07122b0c4718a5114ce2b1c01785f906161afc08a87030e6a11fc0ad89ad116a273c06582ef04422b44741860682b70e2c1c6815b02c2286c47d888311aa06a434948e380a209441c6810515620a4413c88e302b625ea533c051065629545288ac70bf20c2c35f81150e061cd423f86e907722b4452cc4d90c0e18ac27e8ac903c212e428f4a5180a20cac1c6838f07122b442fb830b022a1cd430384b5135a22d44e780cb05de08847414a358aee2b7a50dc38d071e0e2447e88f305de220a299c53306151cf609e83268c13182418f8ad10c122b5c18f873d14aa2ae450d8f9714fe0e2c1c6831d001a045c00d8ac7094617d4302803709461ce43418149037e031250dcad7158e128c2fa854b0a7a286c5668a3514a2181c39a869d08fe13646ee8ac109b629645644a518a9614f431585b69437286c51aca3514a1286e50d8a51864229fa50dc54b15ae2b1c25185f514361ce4303862b14a1286e2fa8a1a94a30e2c1c4862d149b2ab45644a1b894a1c0c374847f1b6a13642008ddd15811cf6304873d0ac20c7c55c473d8c120c7c56846098c12) (q (ReplayFast.packedGroup 6 0xbec4894d939d9610c26b3c2291de9356e6e0818899eb142c23e4cf3843e2632669c0b70a12301610c8e7897bb19642984baf8cb214a2076c56701d92e9e5d382e705fa23d25d3c91305c623e203ccdc700f1269e2268fe4934b00e41dc41e983d22f72076c5410b0e03b21b1c363041d263632c8fbf0a6125f632e8ec48feb04d410745b981b6025c04d8ef5147210f22acc17d06810f2601c8248849b005404341e99ab60f646b341ab9b2603d20ceccf319ea0f645d740ed9b2e3cdc0ce8d9701da0adc60a82b51f963eb41698feb180a09cc0f48fcb0baa06ac0e541e9856a0adc7e585d504e60bf44c38985089211ac61f41cb88d6043a0d5c99f131e193c3268df5187e36f40848c35041e0f1c4d2817302fa23bc4be80f0833b067479b8d96833b3f2c2ea80ed05520adc6cb81ab0396067413f827305ea0a040f48105049a02644f88cf6849b00ec669853f049907a65d88fad174d06760768fcb0356072c2ea80a9046e15642dd898f133e1fd449b82250cba266c28484470a5e1c5c34880ad035e072401a84a103da067434f8f970792197a0e5c5d5056e16ec17e82f9039624bc32c8219130a14247df852e83970bf46fd41ab9b2e3f2c06c85d501da0adc29f853b0a72193c323864d045202e405d81ab1b0e072c0e981e503be083c27785b9192a07a44c6827f04e6334a4c6c99f1336111c4d341e985fa0be44c388e51322263422990228397036429f85390c9e193411480b90176074c1b9820f0356072a0e6c5dd1d8e1cc20e5cc951d7d06be0e581e9039906ae327864d1b2206bc1078ebf0356098c0124d9781da37546cb8273056e305415a8fad1809365e6f885d50e820e7c108822b0e820da41bb8e151b2e0adc15a82ff113e22ac32c8f489e97142c76c8de7039938564cf88a91352260c49b82b708aa184c2858e969bab3f8c3a04d9785f20bfc4464caba02a01a42ea8f6281db161c0764ca59c0237523a7c2fd05fe22f21eac2ad18f103b607683d51fba193c32687411f96175406c856b17da3eb47f5874f02123eec107818f1c2a022c0058ebf17d70d64193474f9f862fac13c87411f96036480e8111195608b4389897c87ab03b429f864f0c9a00ec3a787411f96041407e8103194a3f047f58fbb01320f52652c56b0ad23f2c2ea853b1f5a3ffc6528fcd204d32ae17e82f91bf51d3e01d839f1e6e08bc6e4871087ab0094107816d01150936323864d0e9e01747a140ed8a7614e41ea824d073e07d40768fa10ad62fb41688f4b05460d64009833f04dd03b61268f371be217542b58d9f1f860a1465588a908e603b2655c28505fe229422984732039093629c824d19563e842b4856b1b3e3fe47fe83d91b2e3fca655ccab04993f0e79e8c9a99573f247e5424d821e1d0445f8fa105a209345f643d587aa0e7c79b8fe087ab14ec29c83d51f4215a42b58fc31ff23fb45b68caa9fdb14e47fc856b0ad20b446554fc38ad615a429d8fff1f86406c45f4fc385a2403c1ee8ca4917f22fc17e82ff05ce22ba6fdc453130d3256032826c87ab1d047e580d90baa32547fa83d4992b15ac2b48fcb0baa1d0429d85391fda3f0c64a90091f82401c19e4c959f96175464f902b0bb6404a1eac56b0ad23f2c3a085391bf6041c80483d5200232548148b8f12fb23bc4c7834512f940a617e82f90b522612804c5391f5a3fe4655d00f194a0f646554dfb8ad615a47e585d50e8214ec29c8dfb201240a47e08ee106b240ac70983cd001200542678163064d40ae64a8c9f0bb637d45c7c28504f22e3a814c53b1f5a3ffc6b58ca5204f0f5c6554c8186de03125f6cbed1901365e15c8d969bab37540884399843a0e6280cc9ed05c627021dec4b70779329680c8ca4995731f41568caaa04b272417288d0a00b025c8024cada04a32925fecca517fa100c656502585722fca4d3c8ef13523ed44d39023843e35b27fecbf518eb0ae46554beb98ea0ae45f54df19ffa0bfc17382f911351d066f8874105fa0bfc45050219fee381280fc03b1fed407665782b917f1402e17e82e72015406e2b4853b021e2db48078ca91bf60f7480cc2ad18f5405e2d389ee9bf737ec5cc83dd195d3f2e7e582fd05ce0be44b54fcb9f96263c1718974a02b01a413550138a763ffc6fa82f513e311344f850118b4e16a44ce4c8199020aac5fe4fe781ba3f9a807cb99201b0ab45c84bed85720ab45f64fff995e32a415c82d116da2fe2654ccaf055a31fa64fcb971952327a7f5c1ff1fd600a27fecffd11520b844584ffd85ca0bdc4ba4a3980ce132c1e949c785c626f449f89c70cba3cfa45fca39117e0b8c45843d59ffa0f527e5c2f505c226f26f8cfcb0e8222a21eac5d50c9e19341ea8df100263ffa7fec5d50c9e19342658f63002603847fe500b8b5226ca804c0d90baa3f1a7eec39f1e6e08bc04640f1843a11347ee40ed81e22fe40768b96992f087c2984c95992a325c5ca500786b23b82802c1d30179400e0b38ec49f8737ec7e18b98a00337ec5cc83d91956193c32685d51c26004c0708fff80ce3ff675f872700513fee0048ff69f77193c32680131c0a3eec7e04ff9886e01a41e84ff7812e074c0624fbb86be3afa76fc00b1f751bee76f86fa99530f646544ff5845a3f127f9cca505222e641ec83dd195632bc7f8c4371fdf01a47094c9787b2) (ReplayFast.packedGroup 6 0x98668a8d1b07b22f02125c24b01b217542e98f371b16191c1308fb10b0e18e47af8f05051a0dc4279846b1d7e3f9c7008713138e30ac4ed8a61a03a0adc53049db942a3e84230834513b2111c4ed4a61987e0ad480e49c7866625747198a1492bb323415d8c1e8667345468d83d71a4d09861258fc30baa173c79b8d8b0c8e161c1bd863906e213cc0e58d991dc202a47fc8f331b0e3f047818c391ec60a2c2358261099e14441999037142a0bf432e8e491e7e2572199d0591c722854833833284c3098465784d684c33bf4837424b9e6e362c1258f0506e240cc1308f8f17da0dec3238371200e18e2130c64706e240cc31c837b04c21444803903717da285423080a9138d098681985bb14c240dc5d38261142929862798a60a0d70fec2068d0ca0cf39fc1eb905f99b60ac46434e7f99120ac466e4e399a4e337c1588c8c95b3166c73f424b9e6e362c32385bb0b0e0dec31c837109e641648038ba70496111456c82e305fa27044d8907b127d092e79b8ba720b213cc2dd905f021e02a41258e3905c60bf44e089b120d624fa71cc9e715b341dc8058cf284c30b8c17e89b1127e38e44e1424b821e3ccc84289f10c8e036c2e685d104c24114148824b063e0314300809b09622b6421e500789e616ec530ce332115252e32c8a60839b25244a5894d0cb20732086d00720ce11ac0864a1588c22852846c2191d79422e279905920ee1964296871b0e4a11842f2502b833a07a41588c9e829f13ec501410d845a0434815814ea11308f41258024a10f281428289588bbf19642ef5085801e007406245df88ba16a43a343338b76177c3598e3312ba13ec19986daa1070b8c1a289ae9e7f1c6479f8332a103305c66c82af1909178e32d85e29b1717a483f4c579b16315a734ce690bc13a1e7438dd2a0ff164483ec5670b6541de4f6894d142a41dc4f2907b816e3af283cc6590e8d41de4f68509129941ae22c8ebc9d132b342954a1588b227b24f0c225124f19747444333942a278449383450665177e32d85df0e663a12130cfff04c140ae0fa8205021930c60cc905120551b4e835831c86af3b6436983568907120c29047378a2218e209bcc31026e1cdc20e84191aad41d63c184470efd096602b82588d2f168c34b5073844a14c2838d06b004941be278851a835706ac2974f978272125a5e7cbcf07b2350270ec1571c39285e01d808691f319547cb488191f2285c44282f1110123e6489888b05de23e2836c44d08b2216a720c50b1c8141ae327864d02621fd2377c6ef07bd41a612181351b09419e2a4854f0bad417e1d6905ea0cb13ec4f55063825e058a830c5a51ad9417e1d7900720bb036c21e448f891e180282dca110a16256282cc2250432087c46b50579dea11aa807c57b07993f7e0fa8fde8a7314e482b49f183ea403a4f3c9f108a611744f34f4b84323d2a82bc53b0bad121e32385510c02121c01250078a8e401a822c64f0c8e193482250558b320fc2829c0db08d54146327864d209f025c04a820e8e4f193c3269033137e1c9a452c44d1149413603183d097632ec45cc504b8b360a8a824c5091329411e050820e93730b844dc41cd8b5214040e650459c3e09ba23ec50508f940a66c7902900493f2606c8fc91cad410e18f8366a08305640ab80c4a07f073c0624efd83e63bf281ec459089a279a81dc043018a40e600d8162a06f18dc654503588b22112804c1f520111d162858f4d0e8a1b4415c869518091d167a687450c61373e2238e989b5f13ec0d18dae988b31141568c4698f3142c63c8dcea067166c15050318026038475f4be9856e0ad45f4502f814a0fc24ffc44d08b227fa79ec08b0076044278dc5cb1f9130ae79e8c2a9b8302dc6e04c4d856e0aa46264c73848208fc1218f1a974b2e941408c729e1f11341e38f0f0a6140b62ba858a9e1f3c3c7594cf781a6113467b414f8332053c0ac8f54a05705640625029829e0662813c23f047a0a42811c22308aa14c280dcded018e00fc0875013867e0cf40bc826aa01f08140895009840a0442803c54d0bad19c633886bea00316442d84fff847e090c19e4ffd86ce3ba62cd8b6c9cb316442d945d18ba23ba20c2ce5903093fe6008801f01893fd60dd837c9fe7010c0b14fed84860ec42ff85569fc300ec04543338c1605ac32387070d860cca7eec3131c953f0e120823f1f8132be244851a8667130c1998477060e18024b8c97105c20b8c4c44ca9995e32a27dfc6551f7d224610c88909f7f141c2944fbb843214ac38b80b70d223a424dfc09d054525de4bb82e305c226424bbc9bf05ea25da7d6c459089a2802657c2b7195d3e160b38f849b27087c0b38e1499ef05ac6c94971936e0bd44b84caf99ee0aa46574fa188b2113448b4f498b0a03b2765c9b305ea25b2720ce410c613b1676282f505c223d2762c8e105c623926c9c3c70c16364a74ec4b109e1397632a8ec4982b3a7472e4bb185522ec25f6cc1517d93b1e28683b50849145628a8e929ce30d641504e5b8b9211b270ace5b0a5522be70a8e7105ea0b844574e719c2a226c17188a09c2b0bdc17d82e512d537ee1878db89beb25dc17288aa9bcf14240588c3c9b8314246e04dd582d6130a6e3cfe71d7d37067388c0498f3379c2964bf198f22fc41548c0a98f30ad41558c789b7b0aac5f94d979116)))) (q (q (ReplayFast.packedGroup 6 0xadc5814b69823e04745b450b78bee17d45b4cb1914e22da284ac45d212942d62bf80e51fdd42ce0fa839e9cfb086473e50b18aee0f320dac1b90369426e01d909aa15342a422050af8aee2b6a856d0a30ca106d60da80249bef08a46fb50ab887a42a610284cca14f07fc27850a58c3613c2758c1bb1d61428e30f86230aad428606d84408147028c1f9509f801e00840b15039801640e27d1c4c70962137c7d1854b09211bc600a8162874f1bc41d345f9808617e284ec11d0656282284dc09b0049426604a809b1b39425e2678e60825f04bc01245f983be39d2185c5f90615425632c852ea1270e343284693814a1a4a848c5850b02155a828c00f003a03026bacd7504dd3e862e58da51f420b62826c01301ba09b46d2501d9a62347c2048c20a02b17ec3284fcf8ca217ec2664ca1893e3282658c4a319613ece06e8fab86c23c5a7d0c0dd05493e067098577209a01a46d24f19842a02bc0e44e6f84420bec33642cd81a60b326efce6f1bbd3ace10d8f1895bf08a423480db15be044264ec2290c6e079a56fcc9d08d2036c32285c91b3a17c47c0857715be363264ec46901b63272743c1e701520d2a5e7cbcf1a9539b645a82dd0baa403a16fc23f05bd3796110866c9b5705c40cc48bd806a09246d581428e1315442a9870900491d3e45e82fb0e9d22f645e82fd11991d3e3a789f298bb15148264c5998ba344c69984af18b132ae1e980631b3930fe02f80889723164c2d84731844a3a1a37fc6470be1052e2c285811bc905162b284a5023e3db2001c14b0006051236ac5770b1517761f085bd0ca6169427e86110bba1cc436a86ff09ba07b42174b21925a24dc178892e95b3196432a89fa8e5700ac590471385ce1caa2f5c5eb20551b4e2d18c3e8b8b170c75945158c3614522bfc57f2029092e2cc8fb2821b115c73640eda03a092c78285c5045a063c0ca86d301da172c2f68ad917da2e42076c575021a162c076871297233c145c84713a03a092c782818f032a1b4c03d807f045a15d4086864f0c9a162c29d8cab0202083c38980a1172132ae3278fab1f9e0442369c24b00f601fc116810d01fa414438985cb20ce3a7c19383710da6154472447138aea162c29f90908b8b092c782901d021a3cd41b887130b8a2fb42cd82a49297252c5ee45c5a03a092c782810d1e6a0dc43898fa10b8a32aa7d0c5750b163c1479a83710a7632ae1528b90982f30ac6838c850576305a2bec57d195530ee21b8f62985f17a47d04c2d86060bc44b643fb985e30ec206841507f630b20c2c21f030942467248326a11f003400a808aa117102c1fc8d0ca0f715d42b4858a8d5b01041de4287850e1ab436d4d5790f221ec23c8872987730ec1fe840f1aad30ee61983f7187527fe23089fea0ef003c00b808aa0e3017c7b1506f85d227022b6c56d1ebd419e02e8ddc9c6b191c26681fd09d92b3622e8acc98af38046ee4b87970e315c71a50638ade031a810c4130832343a7e8c2af19b531767e88c5d095231427e8c4ad0956345a389c24b021a00ec04581030c9e1934810424b84961c4c7e84baf97da2e466bf8b90959b19645668baea00f15f41344ff993a20d1c4894e898cb23a227e8cff90aea04342c580ed0c8e0dc431c837b06ee092c7e8822d200d40de4738985068a25e26c0c2f505f227b26bfcd7f056236025c8cc2319220abc6704b7b96f60acc15d8b908e6715ec21b85d68bc73a1439985e297c312a424e8be0a05715b472c4dff80ae37fa7e4cd8f1c7d318662f8c6509463182765c283173937b62b18d349bbb15f41354da79a6a12bc62d44b5896a418a6cccda70ac6159468b4d4f9b3212bc2528d4e9b3335042538d3a970f38d425384af1a2129060068a408c0f17d4303424b821a0ddc80e8b870b92172c2f68ee904963d246f68d0b9a1632a24b7c2e312dd342e81e845905c63b2a618cbc106672e4c1588baa839b07346878333176d07360e6833307ae2ee20e6c1cd17790cce1ed83dd1a15092e5c385cb1dd217b480e810d1cbe40ac1998ded04950cce72f85ed2056172c774856b04970ccc1254b87a03a04342ba858b0a760dc477086470c7213cc07685690ad60ddc5c385d51bba098483385d308d62ef4646828318612e1e80e810d06f615d42c583710c8e18e407683770a72036c81b81070aea04342c5853901b640741b886470c720dec076856b0a7a0ddc8038fc9170e366281bce57200d40ae2e48f6306f63cca80ec5e91ff304347d04fc9970e05c471f4fa18aea3e5e2b3858a9f1f3e3c7cb885505da20127cbc30305d2205a7c7c7f70fb20bc43f24ddd8af632ac6ee4f3f93e23bf40898ef5209937767e085d690bf1164230885e986330c4230902a986338cc4c74b998b9a377482e4b87831a055c6184b7b96fe0ac45bd4703970e1c0c5cc4ebd85a2412a724c24320e1366636983269b170acc60b4bf397e60f645fa4d878bfe3e5a657c55f049130fe2ae8d5e821b162408649e3866638e2389c5ed021d0cce833833284972ef468781cd87b23462086c24b0106362c32384d506f618e41b884f31f92020c79b81cd1d52036c08641cd845a16ec0548c3113e2111438989e3039a086483b900b1319278e17e82e3136224fc1128ebc938f08642ef47138b7638cc0e6821920ee3af42ef89e28ba733fc68083d91769) (q (ReplayFast.packedGroup 6 0x1e0c279865908a614bc38b869109b61de41d883af1d621e2c0d184f30efd136e27984da8c63169c31847858eea3ce43c344db89b630123bfce8309b702dc3bf41ab821a06ac26d87850032151c1cf81f71b4a162413647858b960e3c2a8854d073e07cc0fa81f703f63c2c19f8e670ca20ddc1ac862889d337843b244dba176136c3c2878f0f06113c23984e90a0a13d437bc7691de61e2a274c3ab076235646b784a31ae1136e3c790bb0f06113c1d683af0762133c3c383c71c161da42398d651ac2358c26d850b0f1613a43c941ab821a0dd40d546f38b5221920d5c10d003e004405f81aa885b13ec43d442b89f61fc2210c2a51b45107e1d783b109d106ae85d83ab075e06ac20f853f0a9a0ddc2db441f826e21842e5846d0be106ae0d585d90a7e15342d983ab075e04dc1bb88648357176485d853f0a9a0eac1d7862b0b6204dc42d87cb05fe033422b85bd0cf504360d585cb021906ae0d590bb1092107c215877d108a112c086801900220eb42c4846d0fca022403a8bda883f379c279877d21762124422844b0446107c42c80cd11f210841e3884e8843379c279877d21762124422844b0446107c42c86550a5e1c64344810d075a0ec479c84d310461e947c285890fc9107e37b88510a460e3c30d86508357379c279877d044642ec4248845089603340d5863f085e1be476d41ab8efa42ec42488450896379c27980cd04461bcc20f84210a5e06ac38a86f907b210b220fd0bb10921df406688450896088c6f384f30de61bdc42883ab075e02a405887c70a26212c20f85a32185107e1da841e8def379c279877d044642ec4248845089603341f090c50b461bcc05984228de71bcc37b86f90e3629ec21750c5a17621141d583af1cc6430e23683fa9bcf42ec424846d0efa2114225801f00220ebc6b488511de61f1c05f8de6821b21543be82ff108a1df485d884910aa115c1d583af08e2196408685a3186d11262248842a177175485d50c1906e184485fceb110a142f61e386fd1d5d42ee1d683af01ca110a85cc3ab076234f46a684a31aa142de85b830105d21dc285bc76d05de1f62856c3ad075e1724221506f8cba2baa833c5c908753bce0d88f0a9dd71df417288049d730bec171877094cf3bcc75c8a669d1303946d04e63803e00440604dfb861e0cfa575caeb1cdd3626859833e987f0cf42bc901282e72a9c6c4838f187e3bac6fd865102e6391c7444bfd9ad63c220b9ceeb1cc6167c0b94bf797ee2ff20b9ceeb1cc637ec7ad81729cc731040bed0b51b4505ce85a8d6b02fa05cc1528365067d37ee45a8f09143530fe2bb8adb1b123f347848e6301ca399436a854102e614ec6fd82a482e7017c1d6800b1e6a05cc61f4e8989a60232273c99b05fa26120b9c38f045a01fc0b980a11d12392a24bc65109ce125a830c21f044a244a823c71d1e9d36266c4808d1bc222ba24bd015092d1bee0d08509016e39f22e2c6fb0b89257e27b85090a02257a7bbc0db08d204425acc41b08062d6274bc50b04323a5a79ec59f06c20a9a6c4cf3d1b1204241cf8fca9e7b36242348fcc96af10642018b569b132a9c02f83ad1e7a3bac6c485f10aee3f3456d80db0bba134c2ca8fe11e6a41dc08881f9215a0fca79ec05f1f9a036c7e58de104623cf27b9c4e709793bae2e490708b2316442c986509d9725b417189849d1304d4012436386720d8a701c5910b2e3a026ffcf0920aa37fa6adc60b02d2356c7554dff82560b621f5c0df07d537f6784812a813b165c04e490f8bee0c3207dc0fb121d027659f82a1013a0b721f5c3eb1b39377e06c82dc8bbb036c2e484691b39112622485dc998b19642308dde992b05c464a4c618b3a13941f94c2d88663fba5bbc26d1c2201846d14b7388660f425b4c569150d0f2e2e483cb08812cee1a28eea96333d5c18e49198a7a16ba46dc5a71d1122262fa811f1ee50d6e1ad831c825f00f4097470f88ba41820d4c657034613fc0d444dd89ee0f84297870f09b91b3620086cc81f73cdc444891911d60bdc1ba88db015e0854231807501f619dc38d8ed91675246648c85891245246679b888905fe0dd446d89190b52142458c4b4d85ca032c07b42c1816e16ac1604b3b86ee249258ec8db0a1e246258cc4671cd237f2586c29f013a411a578c27504ee2ed2574cecb1989138610a8e02892313842484ae79a9e3182421c84510860092185c12706152ae68338340952b0ba45744a638b06161c2ab4a318a9e15042db48f391e626144d982ed13d923ce616906f13351fd61208bae85bf090416f4175871a05d43fa833e824723cc59d8af105720ab40918a6291e72d345188af11efa2c645738051040e07e41c6838f05560aa43048ab9161a0c9454a8199163a060c19588f2969b2bc47be8ae71e0a0aa455c4b39832a0d2a58cc051058a2b9a581c03f051e022a575c6df0e3a3d42574c34304a63312565c0491be529d62f88d78948f2ba459c8a7515963c145234239847237fa574ca751efe2b2a552c5250a4e42c2523ca470a4a149c1ec90b1169929d653a8ae905522c0a53acaa515d629d2552caa516060adc1e18b72954b026459c8aa516320d6459f90b8954b2a945bb8b69216e42e42578563167e0d447bb830c954b2a9458182b5217536c62b18db10c0d42ee53a80991457010c51550b996e6) (ReplayFast.packedGroup 6 0x68c2c4882f0b7a08742298bdd0e2a1be421783e11049113e2c4882e85e30ebc85d85dd108a1ffc41785bb01da2094178883309ee16945664447834621d41a4838107620ebc75883ad1bf60c3c0b28205067a113c12d84470cba14b4221836f09b914b66fd81fd061e007c2a6879289bb21ac6d787cc888f21d41a481a3089e0c3c19e825b075a0ec479c821d075e3ac41a8865d088e204c4028696888f0dc432e8dfb02ca08741c08daf09ba41cc296844709f2219226ec30f067a096c39086e106de1acc17187ba889f37ec0b2837107620e041d78eb10fe21fec32b8daf06de1eda0d1c4dd10ea0d1410e834903461f742c4882f2176209c227865b07620ebc758882b03da14c438a870d104a0f8427b8e8d06e220ca26ec18110ea0d1410e8349034642ec0f6839107620ebc758830f06e20cf412d8e170ff61fc432b8611089a13720d1c7470e1e0dc40d1470f8192007c2a683ad075e032c066880b1bf60c3c3e341a38e8e032438781a3215a202406985890fd120262c487d88f8f07f422187938c8e3a6a387c01f10361e4c0698dfb061e21c40fe87c70679068e3a3801f03461c3c40b8dfb061e034c0fe833d10de1f1e42286471d7a0d9a0d1c3911aee068c719470f87620ebc75887c710261c3c40447c785e20ec41d78eb10f8e38ca3a3c3ad075e1ffc06580d30eea209c82e85dd108a111441785bb01da209432e82f10e8e1694419487586d202c23e7c4f50a0a1f3a34bc3af07621a5a430c445089641b242ecd310d9a347a42dc36d0161216623c8dd490ab03b46ef48518d3a3d9a427c0730ee9212e226846110dd21261bb80b0908b0eb41d7877c8a23144420f484397e2420241eccd9190a0ac4683483b803e0044210483785c60bf440b4823810638fa402c5c31e1d1f96222905c89bb13743f347d5875a42ec3228f8e8f0b0eb41d887848f970eb41d887ed1e721f723e3c4f90a0e21723c5c46b08ea1df606d84428def0a8c5d745e58cb60bc42f242f3860a0bcc08680b11bc21e72379c27704e62eca34bc83d1d6221d2342c565079118562b085f706161b0439d8a448bbf0f242518f648a530d0c3ff45179bc202c226dc6551b5d0dce32a8c7884b31fb41e387e8835715cc12c41a389e6142c27c86f681ef168c6bf40b18de61f1c0d18859021a201400f854d075600441d783b1054602c44288eb1083e144441b884b108a031414a83b5016e3032058c10d100a02c442486f30f8e086407b84450046006400f801109f614ac38a86f90a5102c637987c7043202c40868805075a191442a88450b7e0b9c2ef40f78162068c42c83ab075a0ebc82e8849089a211407b87c70a2a21441f08d691aa6145c1da884a81ef21141d680b1075e4174424844d021a201406985c3034621641c38551004600641d5854707620864284852b0e2a1be42188ee5078e21444278eb1083e14443d68f39063a212c0cd826f10460ed43338cd5066234da058c1a310b206ac20f8851016202a408680f710aa20143be80230032007c0088ee309ee210a0d5c0b1015203dc42a877d021a20142798ee2816303dc42a877d021a20140d584f31dc61df40d1885907620dcc4288d8d01610dce3be84db09b2043440280f710aa1df40d18859108a146c30a8373106d136e0d188590a2e02c642280b10f8d06ae3be84db0446043440280f710aa16fc6bb81ab0b4641e207bc0230032007c00888430346216408688050efa032c34284f30446136c34b8849215a07fc295871b0cee1eb43c5884b0a2e1f1c05880f68f5b0ebc1d890a48f17126c28d86f383460dec42c46978efa136c111810d100a0ebc1d88eeb01662d345338673052a1be441b8ee5217d1a16731810d07560ebc77588e28a533b9442144db888a119c22a88550896212207bceeb01ed068e0d185ab1089068e81a81a288970eb41d790668347211428386550346390c29441a3875e0ec430990c0821b043479b810d003e15341d783b103462144758844b10aa11261528e7a8347068c3e38219089242ec42484fb089a14ac38b86f50b4621141f080b70845112e224853f0a9a3e6a224c3af0756211400f8011034603141fd87c7016e142485d9035043204342a683b108d639ec29582a50e2e3ac43488e9110a1068e00f854d03460d5e1b782a483570eac1d781371089068e0868f37075e0ec474086470d0a214473d88552176212407688590046006400f80110891043608681ab03460d5a210c0bd175d0d5e1ab837709b613cc1ba87d51aba1f421abc01f0a9a172c1cf836903ee10820d1c10d03561e2c26d90bb0346393c05781bf003e004405e821509e615341ab88710caa0da4152883b0d2e2eba1abc0af042a14fc2a683ab075e11541ab82f7183a306479288650b6e10046114357875e0ec43fd8ed90e2e1a4473c8e9103931f8475887f08347162426d80af037e007c00880bd09e642ec29f854d0b62068c17f8c230b4e1bca0d1c0af075e0ec4437887d0896068c43d8eb1107e184c7928e97055a0d5a0d1c2150346072434887171d1d112e22588608f4b06fc28e478b86ee04323b4d0bb20e9136e26d878f003e15343b482a51cce1dfe0fb839e8ed31dfc38b83750ed20ec41d78eb10f160db43c986550f591dfe1ba876907620ebc758878b034613cc348877e89b70dd43b482192176))) (q (ReplayFast.packedGroup 6 0x1ac06683ad0c8a024c1d583db04b22f3a1c9c09307560eb466883d9199d0d5603b879d04a61e7a12cc0930f3209643ee87e7099e1fac28084a71b250bce17983930f310c061d790bb0bba42da179c07700e61db20e4c6dd072d068e32e873081e30d540f583550392068c1d683b11e7203c418083411c9a42ec179439380ea1d92180c205215a0eb41d88f3905e7389c04983ad08620bcc3cc876d04b20e4a179c093075a0c043c3876505e61e0a218ce27085f024c1d583ad0ba50e762008d4885e701dc17940f186aa0eb432281c90346024c00c83ab0022022c2e982f50f3203c43f4439581260eac1d68d3907ba35121aac58906a90e4e0398bc686ab07240d187b1043a024c1d683af0cba0d5443790bb102e0b8c1ce86df0e3a14c4222905d08c61e3a1aac44d0392024c7f242f3878e2f1a0e4c0b1021a072472690b3068107260e4810d01623cdc0d183ad07623ce404983ab0b121ec443c88170f1e05a410d80cb05ca3acc039868b178a2f1c33b842e839302c40d1801900223cdc04341a38a2e068c1798e9f0b12393426a85172176024c1d583b115ce024c0e442f38642392a0e4c9a710cd068e0d1809307560ec426a819515ce21ca0d1c171012613544398e1d08fa1f42066c09307560eb41d88d471a760f645e540938346024c11280cd10c2249a0d1c53f039216240d18093019a0eb41d78225124e111482e884a83471624049865d012603340d1878f044a163a0d1caeb012702c46f081a301261ec40588f370eca1194086879d05e61e8c27087130f2a0de43d942f38346024c3d880b11e6e1d94232810d0f3a032c2df80cd10b60dac3d9867b0f2907ae29f81c98a8e162a0d1c0b101263cdc27480b11bc2043405885891c9a004479b80190112024c3ce879900ea0334049839f173a07d412983410f3d033604980cd021a02c479b8de10eca0b943ce40cd83460bcc049844921760e541c983af07620c043cc87e909a6135422880cd04b21fb43f586fd217a14c43ee87150df210c43218641098a13040f5847906aa07220d1c1a305e6112485d83950726024c3b2876d0f06134c1428787078e1da437742f3889242ec0d183950726024c2c48d79089e0bcc3d8886f09a63f54296444fa17635e404987650f061e3c2698fd517ba1e1c227877488933ae40d1c39507260e4404984490faa068c2aa84d30a521fb43f488050fb114a622481a31c9a024c2aa8e9f05d214a22aac79905d21e720d1c39108921f541ca83930126154429f854d0a8e0eb41d885550f321ea41428343089a1bbc3cf83c703451556224853f0a8e162c7238555192a39ec00f854d1bf60a92224c4490b1220da224c449010613541d884d3072a0e4c00f854d075e42ec06c8fd51cae111432b886910ce209c298860b05fa1c6443787071cf621641528eb110d5195e224808301b2395c2228fd509a60e541c9858905fa14b64178ef110f1113e77b8eae8893024c17e85890f61068e79c87aa8127024c0d18f370162087423082fd124d068e0498f37043e0eb422783290126068c0c0801f0a9a02c41a4865d0a5a1fdc3e586451c2e201422487d88a5b087c2c483ad07623ce443c865d003e15341d782a51e06205c40282e310de1f94493444f8cae02c41a2844f0a59195e79b80928bbf3cdc058458f88c2249a296c34506921f72223c0af07c30a5460342f1863e362207acaf115d1024e0d18181003214fc00f854d0a8e0044043809301ea0a9c7268e4f05e20d241a380b10b16007c1d58011075a0e7c0fa822b068202f43ba87ff175e0bac2f781cc85e3007c2a682a7003200440c080870fc21db43ec8073052a0b945d540f5812600640088181010e42ec0868391068a0d2470b87cb0eda0f1c03983ad05f62ee2049c1a3003e024c086834501ea0f8442740f5821a03d4837878481eb043410e90bb003200440c0808707560eb41d78447104e1dd40668451078e0bc45e88bd901ea100c4124447803e0f8612d8341040a3afa049c44707c200640088181010e007c0d1854d054e1624138853f0a9a024c2968d7706ee0dd42d8883a8a5b0eac1d88bbf176e2f0c5c98d99047317d42ef40938b120e841d583ad075e0ec41458341067a07d4191839f1aee2eac5dc8bbf176e2eec5e18b9d171617d42b080370126163c2b9811f047113765bd870288af1b243504447888e01cc3b8444780e616243c782e700e6007c0d1854d054e1de414a83ab075a33741ec8cda87c3007c0d1854d054e00640088181010e154401183ab0a8e0eb418e826f07c202c422384dd0ef21dc414a84570a5a0cac65f83d9198114b61d583ad19d20f6467344dd83460f8405884470032151c13780230aa20c740088181010e007c2968e0b00e61eec05e84dc8a5b068c1f080b1088e00642a3826f0046154418e80110302021c039801f0a9a0a9c22b8e0b003e004405e82950f8613760578b7d06562e0a22bcbad06562e6a223c019003e153415380110302021c40f884f0eea1ffc70587bf017a0a540578b7e885f0f5c07c43e1868a213c3ba87ff05e21b8c232844e85e319dc38d8f50834721d41a283490346111c3ee82f10eea0f843ff865d109e118c7ae43e1a176209c2278775043a196c182845720461c6c33b884f01f10bc643a8345088e0ec41d78eb110560bc441383490fba) (q (ReplayFast.packedGroup 6 0x11c20b5c15b02d63f0c16f833508aa0c043c6416b82b605ac11f82411f863d6c62080290b761e340fb839f047a09043bd822505fa337c64682b10bc505ae18280e705e6056c11f8241188205ac3f1823d0a8200742a78241001e0dd41bb80bd0b622eba0b5c15b060a31cc120823f005207dc0b5839f104105ae0ad830506aa0de411f80e7047a0a440b590bd09a621321bcc241047e1dfc0144355848208fc01481f704de0e7c42343058446056c1828335060231cc4168fe5068a1ebc26990bd10ed0cd6137823f048231044364305860a249a180c23f04823102179c15b047e090462085410a9209c42c542df82b609bc23384530f010b1e2858dd6858b08f412084dc853301d403b876284df03942ea82de84b308f42a0823f0a920a442c5419b8a9e16ca0adc243002e08f42a0854f046a08fc2a482410eb2066c401880704b220542d982fd0b520b1484281df03ca09bc0df88191a6232446708ccb19fa316c27e850d006a0474408880d0292032433e88010d3a0a640ad865f1a5a015c24083d31a350b1612c82a78a9e1504143c5b3047109be1bd908484b3066c4018259050e09bc3b78221124d09be1438259100e066c401801d0a9e375c284850709ee09bc3dc4287850e201c11e824117da28c431b82a70f7202dc2848c1305522fea153c23d04820a1c5f6837b14610a1e12c819b100608f400e823f048242141438dd705ea1f5c148837b1f6e28c46544287a10a4144403801d0a9e141c27b826f9032204456f83f10a29096622c8806847308f43fa41eb88ba071e2848dd68337066c1ba87b88337066c1bb8818833706fc1b488010486005c00e823f001e37843cd8213047204f419e87fd0336071c34a874b03d620542c48f370fae1dbc05e8085068e02bc0388b848473090c11e832683d7194c318419b8a1e201a0c3ca31175d03260dd80c882d7003c00b808682cf00440418fc8824b15e41468e228243131c45a410d806e15847ba40f18b962ae2069c0d32116347c1fb8d1281a7347469283ff1a1d033600886210c4a4242064c2430482189c1b340b1842e08543bd409389e213ac30d852080db24cc4c48cf51345008e60e8d0d0836348200cc5670b5d004600c80110bb207aa00cc019085e0eac0498cff07623414138828f1a12366411c8c84803f17d47b283c88033004417e85df00220b9c17f82fd021a1dc2008c06d01e2024c00c801f0a9a0eac2a383ad075e0ec42c4882f002234e40648873099e21e40b583c710de42ec40b826f199e033425e84f300463ac4151887b19d60b140698b350fa2382c05840d381e220bc1c28093058a0b1c59a84db10b621f2011c0cd002201b404983ab01e200642a38589075a34e40648873099e21e41e3886f217609bc667881709aa1544011801f0a9a0c74153832719d62c0c16285d2819b01b42c480c910e6004404983ab0972058469e87d1085a142c288887c81930eac03680930762004469d83ad1a7235040788589105e0e1400c801f0a9a151c1d7849b15ce353c24f80c909a606540ab88791aae2f143e8816b078e3ac41ed821910de20fc29590bb03421c5440b826f054e199c66782c719d5032606487b08023024c01183ab00220ec4069849b15ce35ec85c80cd032a3e72066c09307560eb45e784a301990326078882f01260eb41d783b10302059c10f8e150192135a069c06d0b1203c44178093075a0ebc1d88873099e135443c87b10c1605ac10f80d31a86352c6a38d5b1d5617d42b083dd0e161c14302868f0e2a1cd40c3852b0d3a0482069c0f100da162441784cf10f205ac26a87b101260f641eb8e5d12fa212443e40c9888a42ac425406d81a603c403680c9024a07ac00c854704da09643ba82f50335096600c854704da024c1d686451c8e3cdc05882e90ffe202c112865d089a14c480187190aaa1c1c2698eaf101d066e049810d01621dc46f082531c4e2e82092c1eb019201b400c80f10022066c09280190a8e09b41d686451c8e0964143882684b30bcc129825885e7202c143c44d06a9096604982871ba5066e058801900223cdc092c08901262ed2069c0110032039c04480c901260eac1d682f70ba50326036801901e2151c13687f70fba034c3b680c9088a114422587e88193049406483930f31032604981671d66086c345867701f236ec06490ad0fd1049604981250f32059c759821b0d121c640498e5d12fa14ac3fd80b109e60de420f842b0f6d04962698de10fda02c485e83010fd1034e72387d9024a1e640b383ad0c8a1fa406985c3070a024c6aa821f089a33dc72e86870d1225f43f687fb0cce1c6405884cf06f2066c29587eb0f5a1f3a092c3ad0c8a1fa42e184d319ee1fb2036c01901e2151c13683ad04b2134c26a82f30fee1f743f687eb00da191472387e90fb201be2e18cf680db05ac30583850eae024c1d083af07621db485e806f00da088c23187e9217642b43ec80c903fe1f9c280852b0e321c5438b87070d86199c39184c50986216419a81250ae611ec3f88eb109e21eb43f0860d0ff6069c32a8383000e18bc2e0869a8727145c1aac09303450bce07880190a8e09b41d6806b01260eac1c9827b0ba5096600c80f10a8e09b404983ab075a0ebc17981eb1c8e0e4c1aa82591a72350c1ca85ef073a1f9a12cc0190a8e09b4723839306aa) (ReplayFast.packedGroup 6 0x8fc00785f7061a1afc360868301a202f40f281bf0286000c12284ad191d03465f78c03048e095429b40c98eb61d84064836f08e1021600380b500a609c400b800f030201c4042816a819f001c0ad80b505d608f411f8241052a32e463b827519b102d605a80530f22001c138842b02b608f400e8241001e0a543bb80c906de0da43c48767017a1dec30884ff01ee0bca05ac00704e210ac00b823d047e090400780d080a7001c138842b00a6001c138815b002e08f411f8241001e0dc41bd87c1052a32e463b825304ee033c3de40b188f20212029c00704e208f400e823f001e06fc1bb8371085602f4058805303420cd43bb82df016a3c9c601867704ea0722029c00704e2056c00b823d047e090400783710856014c3bb829501a332e463b869704ee033e23c80851755014e1bb837100a619e400e81bf001e02f400382710856056c1208447016b056c065801d037e003c05e800704e210ac11e823f05be3c9c3a182771805014e00e81bf001e02f400382710856056c11e823f0dbe014c0658f27015e1a84601883504ea0e5a029c6df0da2001c138842b02b61dec05a8776800f056c0c380070f220ddc1b8837b0ef61ddc3b3821703420c0402986d10dbe02d631d8ecc80a7001c0c3879106e21ddc34a80b500a60c247ff8772816b001c0c3879106ee0c040ad83710eee0a54121824119ad014e11a8007030e1e441bd8767047a090c3a983770ef6085c0ad83710eee068402980d1019e03cc05a865f0d3e05947c38007030e1e441bb830102b60dc43bb82950482338a0b2c007030e1e441bb830102b60dc43bb8295070503ce39e81c480a7001c0c3879106f61d9c1b8877703420ddc18086a102b60a543bd8217070e090c11f824100a61dcc079832f197503ce0ad8387047e090419681f080a7001c0c3879106f61d9c1b8877703420ddc18086a10ef6085c0ad8387048608fc19d816503e1001e0ad80cb003a003c003837706e20dec05e805301e619743e4845b1d9d03ce003837706e20dec00e800f017a014c33d815b015e03cc35986df0cf23b7422d883881e702bc003837b003a003c05e867b02b609041f0405380a619ec0ad80cb070e090c11f8241066a1f1441a80af052a1a846048c0103e20cc40b2833b1041014e11082150f89001e0c380070442085442b83750fa5001e0c381a90a82153c003884106de16241374007830e19ec0ad80cb052a0d4c0d081a7034a1f4c1ba8857000e19cc33b86b50dba0b2c31f8e6e800f0dd442b815b052a1d8433d80cb046a1acc36b86d90d6a1ac416486870d5e03cc15e802d00a6001a1a9c15b052a032c350815b070e090c11f81f102ca0d4c19d883086a708fc1208353065b0cb41988cbc8d43056c14a86b70da20b2c3208ecc86a7056c1c38243047e09041a98cbb0da20cbe0f8832f19c91a6e7a68ec31cf1061e315823d048241440c34299815e3c8a0d4c017001e1a6c0d48085053205aa0d4c42b02b6090c11f824108f21f6c0d487b506de1f7c14a8cb919ae0cac66c41a988f21f6c34d87f908561dac0ad8243003a08fc120800f037e02bc05e81a906d21f7c14a8c0918020cac605469b88561dac0ad801d0482003c1b8837b0fbe02f422387b4800f001c3528cae835306fc31587e306fa06a406487ee8d2f056c3b582530ee50a6614c876b00e61e5a347c41d1a2909be2d8826e847328c411c468b8d223c62343c0b310c519ee172815a8ccf08040fc8e868cc7019c7b045e385fa178a32bc5072129194e28881e68c8716bc0f345a1814a168415146318bde11aa317c0e3004911fe08f847e8bcb010c04b903e8bbf167c261457b8af20a342c5412f8af61942008c011025d17460088a628b8b004484d45c38022428a0dac0110369170600886bc8b5f0044776414b8022052a2d6c0111d69163e00890908abb00447e44557802239222aac0112111154e0088eee8aa30044814454d802241a22a4c0110ba1067e008819e8a8f0044768453f80223e0a0d6c011035914b60088f548a5300447a1414d8022053228bc011187114560088f308633004418c451180223c02287c0110e9114360088e3c89fb00443a844f180221cb2274c0110d7113860088de889bb00446c844db8022363a0bdc01102f513160088d84804b004401244c38022155a260c4c105523042260cc7f05562fe2243c48717fd124615a82b71865121e15a82b7188511f63318a0888f70f1c2e24479848608fc71d446582b60a5440e847906de03241b487bd105211944104479903a0dc441844718eaa1d740d4875e88cb085c27f81a9056626b2228c243047e0cea1d8c21907610dce10c8372889f16fc2f2444b84e62bc2224c21f198910c630d8736885f17ec24843cb81c60f2a1adc13506b510b632e8ad888573e9c0ad44219f52056a20fc0991f550fae2e683ea87930044161815b1ca10ec632a8e40875f154c24343ad89ee3eea1d5cb9921410e862cd8726873b19543a2439581ea31bc642827d17250e4e2ae85ac870b31dc65c827701122eaa1c1c23d048231da1bcc0db1b390d562a085490b150cd641a81a10f890c161a28fe48603056c17182e50ef50bce17482171da50b7e3e080af0eed0b1632a853082d7414451882c482b7056c11f82411f8205aa137c23d003a0904007842082d705ac0ad826f0602))))) (q (q (q (ReplayFast.packedGroup 6 0xff40178aa7165e10a410681fb0a4e044457980ef118505a60e480c902d2291a0e4c64d0be22ccc59e81c90bb62bca0e4cb330a4e00bc5538b2f038a2cc472a8b3c838b2b245268b330c9a08340fd811114e905ae2a2853d0b1500ce29a802f8192291c292802f096e135c0258e2a805f05ac0648a47041a07ec293802f09722a9451b81c504de2b02017c16b146600bc52785630066032452382090a4a07ec0cc8a1d09ae09542588a430bea181439d86a70d0a09fc514416b805e00cc0648a47005a0a0c129849b096e12c455282450ac63dc40b585f507b22d22017c02f14420324523820903f6091c09e81991586072455d4247805e28845408aa50096091a0e4caa5039109de5688a6484df03245568a4684ab12bc5274247957607261ec8abe82d3079412341438a4a148c547402f805e00ce1298a2f0192291c25b8b1f154a0f64591402f84a6126c0648a47006612dc25884b9005e2a940a18285161607241428af3050a15840428afe82872a9412981430192291c25c84b7005e12c40b4826f0936149429388ed11d209141e38a9b16922cbc2b088888287094c0648a47097212dc019818304a900ce52780c9148e094c2588a430bea12dc5198561154a28dc25c802f093618140e2873902861ba42f783b9149610040198a3b159228620b4c16904a6032452384b7154a28dc0e28589028505a612980c9148e05a425b84b904ab2a940e4ca9b07b22a5a0b4c1830516083432682dd039209bc2c48255110205a2137c2530192291c25c8e2a84ab08340fd85271f89094e0648a470a4a148c12a825309ad0956104852503f6066426b425382ae146a123c0c9148e148c5a74245949e2d041ec8b528473366c34e83e2846b00b41418db0844317dc2b08db51f2a1b9a017c221006e00bc50e4221952e00ac519421786560c2a0b4c52708e605a210ac5790b1507160e28b3307b228fa101c2f705c222ca0e2c3d707b628ca0b4cd7915f5053e6da80370cd103ce34285651d762692068c5250a46045c08f849316dd033e2f985f50bee388458a40c98406032429180cf029e085c0b481c501a203cc10681fb06ee088432e821507323f94035844508aa08d408988c6846b080c06881c50a46033c1bb82210192053c10b80f3042a3f9422a84450cba05a41cc806b041a07ec27d8113112508868328948842f29bc46c4215819e148c1a48589133213ec4984203829e03cc0678523042a0dec0d48e0b042e0d242c4820282cb232c27c88c6829f05940a7421586ea0dec0678523042e08547f2421793d613e44f74215819e148c293903d1f5a13e44d389fc8407267427c8998830f004c0444165819e148c26a837b040503ce07981bf01a2033c0fd852302ca13ec10c8a0d17ba1c843708e8b073e27aa079c0f3030e08540b080cf0a46080a10ac37b030d080e101850309ea283a101ca0709f2280a0d4cdad1239061e067852301a225640b280cf039206a44a440f3819e13cc32481fb0406148c07981e701a207140b2818712b216f431c85a3029e236410f85e3073e25220a7c4d5029d07260fd839e830f13cc10181fb01e6079c29180cf01a205940c38527038611ac53641c5819e148c0d3c1a712b613e44ab418781e6294c0c385670b66165c5444187951a2aa2079c523019e13cc07981871c1a148c06781a70a4e071427c89fd12ae114c1ba81a913d507162938a0112b6114c1ba89ef03530bf44f041a789f6142c50741878c9218e2079c5b506f6053c2798a410a4614940798499078612f20b2c45312b213ec506414f819e148c07bc0f70a0a053a07bc95709ea254a079c54b0a7a16ca068c0cf0a46149c4fe84fb12a1033e06780d10a4e03cc1fc83ff01ee2d7a0a1c52708d503de07b80cf01e60344293846b080e0fe41e18a6c81ef050c067c5230a4e293406783ec81e7034429380f31662102c5a540f381a2149c23580f316aa0f0c2098a6a81a3061c293852302ca0fb40688e5f01ee2cc45ad840b0bde2d52068c0d114d617bc2098b54830f149c291816507da0fe4203840507fe069c2f780d11cbe2cf20b2c18702ca0fe420383ff034f2ccc72f8a6c82cb05942ca818716aa104c535840b1cbe2cc20d2c009164d061e2f7816482d717d42fb8b3714e22c3a0b2c0cf0287034472f80f716b60ffc59e40f7882e101459840f381e610442028b5481e72d6c1fc8b6281a3034453c840716b5034620e840514d5033e29d85230a4e37ac1f78db7019e2cf420e8a64819f105c20c8a788193258c4aa40bd89ca3dca05ac60b1ba902c601d8efe811f0774047408583062222029c11f094a0ea200ec5610952105c31686650e51005e2598e60800f033c003815b016a0bac11e801d047e0904007801700a60da41ba87c1017a0b7c07b8f26802f001c0ad80b505d609c400b823d047e0904007838480a7014c04280a904710216058815b052e02140678007016a0bac02980c901e603440a140b1800e056c05a82eb04e2090c00b823d047e003c6618c8304a61bcc058846482870214067800702b602d4175823d003a08fc120800f028602f40ef836f18921e84129847908c9050e5f780f7980609d442140f3810a033c003815b016a0bac00e800f01e60dbc05e8c2481e7056c11f88350f4211e454a881c81a30474003815b016a0bac11e801d046a) (q (ReplayFast.packedGroup 6 0x232417289c085ff409417f82e7116516f638285bd05ca176a382c2ff05ce223c4598703876222b237cc00507a506f636c82450379149615a8c74875b08a40f341438286083a182c47d075a14941718305135d0eb623e82fd05ce1be44f383ad13751bf636b89f305c6270a2fbc6f90bee253237cc2fd05ce24ea379c6d71fca27ca377c4b300991b8e5d882b720191b7631a80ce8db3041c07f80c88daf0bf417389b68d87172c1c7864c84db018413642f98d860bdc17c888a8da300141e746c986d2260a361c87f05fe23ba35fc6bf10fd1b062e5838f019d1afe1a2889c8d7b0d144bf46b99b7a31ea35bcbf5055631f2359c621098502d64e980b513ed1abe11d84bc89e33c2427846ad9e12072a350c1331c3119e633c82fb05fa234234bc9f312460d144ee43d187a21a5c25584ad1a811a5e69e84af1aa10f466328c5f0952318a097c12f07a11a566358c6707b22e32346c4731af22982343c5c3036a13ba33ecc4d188919ee2ce80ce8cf3230417f89fa830b061464b4491892232b2334cbe917ca0ae4623466586b2180204ec09d05b1198e2cb84c2858701f404180810586056c14d8359098a0ebc7ac84d68cc3377c323807d01020364161815b071e3f9c08184c50aae04cc300465386be028459f465186be0322326c633019d19261c580ce8c7f136c70e43578b9e0d5a31dcb85184e0f64614463181da4002305c1f90416044a2a0c2970b6203b42a04605852e16da053c4c50a5a029a2fbc2e3127d17ce2db8617098513c623784f11bfe0fea2f1c44308d9177e0c681930191176e4e4893f076226c21b9c1a106e516f644b88b711a20e74458459182560fea2b9c0451ae515361fd84f189e20bec17f89ec8a8304a42d845378a6e0bf46cb4537910a0bfc489453584a201440e282970985139e6c084e68a4f147429085c31d3914964a683ad13f1148e1a289d88a2b33bc67583ff19d9144612880510192137410744f59cb20b62278c8c905fa22e2274c17f0191130670185b2808f011c060447da0320bf417389b287c70f8c23e44a5845a044224bcedf032f063c0cb80c888fb25bc4c344798b26033a238c245018111962b385b688b7165c83e44538b5e0322215c92f05c624b2214cc931afa34d211ccd311a42308c11c8d2c882729844ae8d26880f03b409443fd83f2082c08843f9826205fa1face7f1a350fbe2b184a087db090c2a684c5026203221f1c2f505c226d21f0c315076f03b41be43a99e520a8c82585430be2162a1d1cda520f60b721cccca91c710abe75280a9098232341578cde872f170c27740918b86024216fc38b019a033a11cc11f038600c411c867d029106462e4902c8317118c45240bf8086062c0c8824505be02fc0e781a6870f159c569438583f63cca1c1cc191a1e0ff468643639cbe2a0c0874353986e41ac69083f71a290cd679f81cc866311a46d4407b844e01ec0d680c901aa03f40a681e6865f118476a432d83ee1a32186c57714710c2e11680d901910c2623088a9089a42844cf430187ce188c853844285e717bc175c5670da90b7e00382450086053405f406580ca018406440538bea014a0bec57d02fa15fa137c1cf0191067e2bc8515019d05d6084810102e2392c064819f02ea09bc0d680a103790b5605080c88597159c2788b9085930e246c48209038a177a002c0050cc502c600280b0825f001409742bd800a194a14bc0050b2109de002849684df00141b14255800a2c32129c005163105d60028174848f00147e74245800a413a11dc0052029083e0028d74841b00147354209800a424a0fdc0051e4107160028f568267001409941c1800a14420d3c0051c0905a600282d4829f00143974143800a387a094c00509d1046e0028db281df00146e840d1800a04a2067c0050ca10326002820e8123001480a8fd880af001433183d0806725940d3402f823607040a4400582d203bc0198005005e149c7e683d7153500ce0778005005e1494291852707ae00cc50d8b530ac212bc6da82210dce2c443808a51147a2d22019c5270a4a00bc50d800501de0f5c291840d07ee2d4450f8b44800b05a40198057000a2a7a02bc033005e3c145628b2504fe2bea002c0c9148e0014258803316c2047c24d80ef006e00bc7828ac516ca36c431581fa806700bc7828033038a033c0688a79056e295a002c02f1e0a03bc29284d7000a06040198057038a2ebc53f809101a2296453c8a6b0802053a068c0cf038a00bc78282b505722b3a067c1c5006600bc7828ab3160e297a048c1c5006600bc7828487161500160778169153e00bc5b284af0ac200dc59282090a4a135c0c0888916c229c4589833f019e0014092832b15b9015e01781690066149c2928a1b01de0edc02b8b53095e2a6a02bc49b01de0ecc1d1802f04121494291852702862cb471b8a7d15562c2c0688a711c42124c58d833f0a96006c11d812507ea2b8c5ae857300ae09e419580910cc1050e24d80ef074600bc10485250a46149c25784a31526294c550814314e23884249823b067e152c08b801b024a0fd45428a9d00ae0cac048847c83f703bc2b280c9148e148c3d28ac6839301741468e9481df03bc01780c90d5a291a077c02f01de3c1455d41c58a4e18c20b4c02f01922b8452340ef81de00cc13b40ef838a2cc4599816914ca) (ReplayFast.packedGroup 6 0x5cc26982d1078e06541af834b056a2af2215c5bd019d10867828325065a3a9a1f0c1af0122406c53043b79e6e02440d78585076a17b421083b71e0a3cd45f682df053d0ede04884210b0a06bc2de82e2876b043c2f8901b1e6a412c5f643059c0641f2161c4830a3906de0948604835f3cdc0d780d9071e02440db82b705ba11dc74042b79e9240b20dbc38f1cf6172c1e241af856e02447e584211bde02a472f81b7035e17bc16180911f960adc6f784211cbe06dc0d785810bde0b9c7958f3309a60f4c32283e3089a050417ec0fd032d0b4616882f513710b8e2c082df02520df2161cb390c1506de05c81e503be02ec333855d09b601ea0d7c0911cbe0adc7e584211bde02a416184450bda04142c2858109aa06bc4b881b70dc60b7c142837d085604a42828123211a0ed44c042d192e60b8c4c542c381223f2c6f785f106623ba468542b781223f2c15b81df008603142108f3505a217bc2f485670c160b0a168c2b703be02447e58043018a026c2ee8f3507c6026481d813d1d8a10846f780a90dc601dc25c842b089a3d2c4bb814b0c710ade15b856701223f2c2f484211bde02a472f834b0b020b4409485b685a302447e585e908f10ade04882b703a608a476280911bde02a472f834b035e37bc39781a705550ade16882b685cf407c77e42d18ace02447e585e9084237bc0548e5f06960b0e2c081290ace17a41be85b70c4a033a15bcf3301223b147e5842105562db47b78ee90a8614ec07742ab9bde3f8439740919e6e024214ac5610aca1b4c65b416d8136110a048c09102da3aa406a858905ce035c14a8083045a0562154c5251b3d0a560488eb702db0244041816d064a0a44128805103be010c11681b3831a1c3a0b6c58905ce02442a38823040e05b40b781b3052a161c359832707c2145a0d9c091104605bc0b682070b120b9c2a38083045a36ac716819d05221624173855501321acc32381b3076d06762bc820e82b305642a84141993e0aa40ce40918b1202440a082c31e0a159c54182ab056d0b0e0a085bd0122159c2c482b7852e16ca0a0c0910ace162426080a90122159c2c482e7174e050415b807d01020f0c08285b51b7e18cc2c18dd91cb211f4343812904120de422c834b03be0c1215bc1410122159c2c4829104a20b2c02881cb9cb2033a0a0c589174e0244795856705ce3c14022831f0b061504105860b0b6a0dec0a0846a812316241738091056e0b445f681cb051a3c246ef8f490a2e11ac1618e0104520eda0e5c0910b120adc06c838f05ce3ebc0e585d50d6505160c1814485a33c1414586ac856f02442c482e708fa0b445f687050b420bf4541849117ee0fec09b83b5056e0ad437e8a770b0e033c23584b1206619942a442fd81220b445f68705021e16f46cf8587019e0a447f8904b1b6e1492168c589012211f42c18f051efe16f47dc810f0ad60b9c23580db1f5e1acc21a813701da149a048c58905ce024414682d11bbe3d24330851685a302440828f050b1211f40d78459073106be2ad81ae8123162404880d905fa0b441ef846a88ef107c04c8ebd019d0f7e1c78e650baa0f1620f80ce85a30a4412d838f0b120b9c7de86b30baa0b440db89db07310bf614580451fce32046e3429585163f9c2aa40918b12160c048847d174e1164148825100a206bc3718ca9036e060c07f846b0cfa010c0ef8321028106be20f8ee9019d02d6187837c81231624145856b063e0cf472f8583008a1cd47fb847d174e0b9c10f84590e4e03fc2358141017207941b7837b085a14c438c87150e0e1b3c04885bb0c8e193c12585490db213bc300817b08ee06bc14a8fe50a2a27e405a82ad1ad906be10f82fd0e5902465d3821f08fa11642b58045063e1cd407f846b02820dec21685310e321c1c0f280b9020e397c19282e7035e3f941e886f3099e12f423b8091016a141c59441af974e087c23e8459085a14c438b86f501fe041c72f82e7035e135c25e80910246180c0c18a25055a2922048c091019d06be7fb847d01520b9c267817b0d2e1b6480586d716e2048a0a0c47d08b2087c7fb80a91e6617dc0628509013614ac38c87170dda1a440d78141078a110c3238367076d0f161e283d307be133c0c186f28e4f160c305872704523cfc0f482ad03391a5e5d3908313f61a5c2d58ec68e6b02646408f6e8e630b44148472f8dc606dc0c1867c8e5b33cc5ee85a70e321c1c05a47278c163bf435986471ffa0eda099c011069604ca359c5870b0604a4067837d0c4218942e840ef8716033c07786b28d7307a415b8c9e8a4b12441ec852509220f645f982b7186918ee31d82b91a7e2f341ec8d4887ab0f5435c83d7055d1946328825486bf063c0cb835f04a9194e79486531efa035406447138076401476f8713142d0aae7be872705520aac0004727955e0ad452d46b791fa244447a806f12190a5684186b7137a0a544f246b7a10627e475089e48b630a5c2d842e782b60b9c35b45c181721702382c59f0e091c4e38881a68d6f056c171885287ab1adc15482b5181d06de0db8cf10552326a0dbc2b707a902c601d9005016106ce18f8367036e06cc2aa470f848a0312386c15b05ce0b843f9470b9b7222d235cc6b905520ad4606470586c20a8211dc23b1c31176e1b3837c8b7b07e4105810a85ff0bfc2de85ab0b4e))) (q (ReplayFast.packedGroup 6 0x159c14882cb039506be06e808f0516011c2b384f50283011c17f40dd811e116c023c58901ba011c1cf81f71cce08ac0a041a1838a163a0a0c08f0b4602441b48377035e0bdc17082030e06223a06ec141011e165c02383890bd2159c0488007073e07d40fb8da50af2130c0e2833f008e050404785670b2e162406e82a88283023c02385671dae03761b686ba808f023c0a0832501ba011c2f785890342399415582ae8343159c36086330d75050606e808f0bd2159c04880070b1205047338c41040a03842bc8f450a6a0cfa0a0c5e90ace1b047d58361001602746f985790a6a0c9a058d04306f9011e0488fe3012206842c481e9012206841c78589016216246f7808f012217a40d08f9f008e0e3c2f783df07aa3e0423b82ab028106860488fe301b9066610381f906963c140cc40dd8122162445740b180763724058408f8122037404781d9011e37840d0808f01ba024400388af071e172c2c0858503d22fb406782d905c63eac64a82cf044e0b520f4c5cb071e3e7c71283d503d211dc73342ab8122062c231844d05ea22ea050c0a11fd107a6070832d007602220d0c08f01ba02440d081d99bc21d020d0cf05064a067c6f9800b065a378445785cb05a2399a047c08f01ba06840ec82ad01220aac17c8c2b011a367c0c1866900960e7c1158bed071e0adc16c80cf0a4a15e47d5806903d20f4a156cdf3073e0da4178800b03ee391475f42ab83b206841c7808f01ba024400385cb0b0a16041558bed0592413416842ab873e0bc40fb8e451b490aa61528fa10af241320ecc1a1071e023c06e8091000e1d040ec85cb0b0202341558bed1b3e033c6158fab0b3e060c826858f0cd20c4c19f804b14720aa2155c1a1012203743a085cb071e37cc18f800b05b2033c7228fab067e081473341a181ba02444578e0b06d20ddc0d782f705c2080c44788ad0762068432a850b057239f20d7c0911bea06bc172892d06e625a20d7c091113622341ce889e811f06bc1c780dd1bde0244156839f011e0be41558e2501621cbc20f82b7019d0aae06e8091035e0ab41cf808f05f207dc1c7801301323f9c15582db06423622047c1f7000e16142c085cb1cce36941648f47011d0ab60d7838f01ba37bc048874103b2172c0468f9f1c4a0f1439740b18e2202c20ecc1d905f60bdc47241d98122221417a887e835f03740488fe3115d03760488589060a03740d781d909a61a340728e6d08ea3cba0ecc1af01ba3784182858901223c141458325078e3c2419684d50b9e00a40268473205e15320d7c0dd060a0e3c2c48091035e0f7c2398d790732107c23b80cf05223fac1698196835f001c782828b008a15cc7f3863e81bb161c2c18305071e1624048800701ba06bc5f681d91c160e7c34681f70baa3c24067812906c23eac2cf85c30c52383c0e28da1064e22d40f4c4cf2071076606e81af0b12024434680dd035e2fb42c38583060a0e3c048800701ca175406786b302520d847d5859f0b8618a470780a1038a36841938a3903b203220d7c1af060a0374048838f0e260a4412e85890a6e11dc1ef8e130e5e012c1db40dd8b0e0c14048800705160ab406e839f03ee0b74323851703d21bbc18f860083d3024400383050b0e0a2c1cf81f705ba145c32380291e1216246bc84731c163fac78283692062383c709831f06ee180416184ef03d20ae40198c3c81bb024400383050b0e0a2c15682d90a2e191c18f86010b120244377830505163c2423983570a9a0374052802886af0c1414580910b120d5c02684f086af02441828589096613c216cc38f05ba0b647d980ce855b0c141458feb1e12161c1928f050b060e3c2c48091000e3f9c0228573076a0c7c1bd81dd03ca0dbc29b867900ae40c41ea851706ae0ebc3a7804d07a20ab41f08695095218b463443e1830612bc2568bd4855b0f8462782ad18d90f860c18be309562f5a1eac38f078a0b621e3cf0505160c9419682dc876f02442398d790d710dce0578372876b0dd42b943058b120bfe04888bf06ea024445f836906ee0bfa15ac36f04a906be0488fe2833f07e4103819882e706741484091812205cc0cf8f37060a3f2a0cfc19f01b20e3c0d782b51e0a2fb404881730e1a0adc16e85791c460ed40ba84a4876b024415a819f02e60adc1c781af1e0a2fb479a82d19f56033a15ac1af033e03647d78dcb0b7a043c0b98091056e0b742bc858b0ad615a41548e6d185a139c06784cf026e18d4290419f82e6024479b8fca82e706bc0b9838f01b23f0c72385cb056a17bc7178111033e1b0c114837c856b05cc72385791cf63f0c06c838f035e02446e282b51d4e05d471142b582e6391c2bc85cb1cf6024415a8e231e6a3eac10442b582e63cdc2c285cb1f8603641c781af1f5e0b8a0b9c1af01220b4411482b50ace17bc0879009203605cc54183c6856b06bc16882291eee02442c282b50b0216140d782d104523ddc04883b50bda0edc5f68e071e0a0c7c79b8c3f1f7216f41bd8ec507c625dc02b821f0c76033c3068dcf139a3b2a1dbc0910e0a0edc79a8649053d0ede38281af08550b460d7809105a2159c2f7810f2012406c0b98a83076e08b41e3c65307a90ede04881af021e05cc80d8f3507520f52168c1af0122161419883b7045a0ad66f083e3089a0f842f6842117da1c142158a830202) (q (ReplayFast.packedGroup 6 0x1040508f5f1df63cd47bf8b2b0a76126c02583bd096608e46ff86f68473407411c841d080a307211cc23918b50b2625285a0811715b401fc04709d2028479a803f05920a94011808b08d213041f883f3086a3734278829f175d0b2623482c9011a00fc08085b501da376479d42c985e600fa045c4330cd63ec201fcf35011a02841ea81af0d3200fc61790a0807f02840d783d508d2017c045803f05910c0e1a4834312090b262da8303014a0b22181c5b5035e1a641818f2905930b24157840f081618dc610430386e23c1a152c2a51dce308a152c40105490bb65fe8f2e85d30ba4176830316410a962048c188143028479b808c84430e8417840a1808e2a0c27780a1007e022c595848283832a2c5768125895e0882050d08f1e6a41dc046847d08d213040928109175e0ae415280a103822faa151c2a5175d049623484c11e6a023423e83fd078e04945d783f708260a8c24883d70baa41c460d8d1b057632221e3c08d20123cd423484ad078e0d040768009007a315c11480b489e339947078e8889df11f460b84e9807e37ca273ccc3198e31240868ccc8983150c29d858a878f3cd459583c6895b0d046fd81c904ca3a0455a858a894b3cbc09540b5816a0c9a248c0cf1bbe3cf2184c44506110ba6174894c890f191c3008548875316845d742e585ca0ea44e7834701f5120e02d8341076b0ed481b447d88d211e62b38f990b150046008860085d32c84174893e85db2c84176893a88ef152c48c446980ae0232214c48708510fd602383f4810b129c042445b808e27821e2c0570c6100be018802e821b12bc08643b7889613f215fc047057d0bee1e283b684eb09d417d43018b9a0c02185c38f061511360b88e1c88973f0c003439b808e0e6a215c4a71111108602b8ca4883f015c7e342c1808e0b021c1cfff0a5104be7fa812e835f06bc1c18d1d0806307a20acdb904ca3fb21fbcc871a2a0aec60c435b86b60c9a0c3c00b030d0ed64e683b487cb340467f83d71a050f8e20b8d2487c327bc285894887ab0f546118e73183d0f561ea8d0f0836349a1eac415081e3452140cbc9050232621e8c01304d5068612185e903410f1e7ff85ac826b04d406443c580a209f413c8a26876f0144577827b14590b9617288ea876b242c1a188fe84eb014413a827915610ec6582841b14b90ea61a4834312010bee17d805085e30bc448a43a18d7a23c21cec21f12150d9e283836686db141c284894e86cf19547218fbe86c72d5c539436181da08221afce131f9a1d321abc1c90ab242ba19dc3130a190cce084810101910cc607a8c85172a09ec63843058b96401a07ac0f508960a0413f8ba085ff0c9c1b8831c85f72bbc1398ab685f302e405d802484070d240d140578b12015c101856f0bde406a17bc4f70a1224d217ac38d09ba009406481350675028e0da80a285e326441a389d285cf195472942e593120d144bd42e3834e13a2170c9e113d10b761878e4a81ef257c07b42db85b624c4280893285b7141482442d5983e343c6948c5519f61c7c692420380ae17bc101860b0595080e16e82d50206015c1e180a90bd2159c2f7858905ce080c35d82db1bc201bc1a580ce85bb0b540818057078616042f485670bde162417382db06f602a48428b3902510b6e01d80a91e6a3f8406281a703be0d2a16ac0570bde0ff4165c5e90ace080c06742c9808e30647e88c8683d3134c8074079805a01e2037c1df00dd04be1be830f06cd01be19085da80af015c03781e905921724838812e810b00ac04242c980ae17c20f4c1e900de015c09741e98b1201bc6f78057008e2a0c2f88dc51dd2278a066c04703d1023e2cf82a080df015c2c4810f20123c145d785851b8a17c41d483a1045a3cd202bc06f071a11a42c48581011e033408281071cbe37bc02b82aa819b2ebc7828fdf0561023e0378f370bda08242c28581071a1624120859f019a130c77082a11f420a940e282630016392c045808f05c501be03785891bde01bc083810508d217b472f8581056e0aac15480579c263fec02b42b7848208f62ad82df019e167c770406f8b120b24703823d08d2011c2f68f050ad637cc2c08e450b7a3ee400480491c8e384c15b814108423cdc06e82610596033c114837b03ce170c1f284f30a32133c03780771c661ada037c04700de23542d5818311e10ade16485891c8a391c2f6823d05be0ada164c2c9175d0b464f0899080df25e44c9896d00de265a167c9e113090b2612082b90592023c165c5ed0b0a3cdc17142c9857216042c481010212388c723870506be3cd482580ce8573011c52e8b0505762ac215bc2a1053e14ec00580c6856b387438742b1863e0cfa0f4c1e91a290ab60238c308557011c1fa826103d20f6419942a9808e2b9458282b11561056611681591c7d023e7ef85bd1f5e0364047422b972632241ec8c8683973df40e542038c66164c2db41f9944e048c1ec8af4825f27c477e860b070a0d8c37f8047066204bc0e641e9808e417a0ecc0471079072e0238ae51e5a29720d7c383081e0fdc60e4141808e360a06ec04719b2362c68340918abe37b2047c2290569011e06e81410122011c04787411be20e7c0fb8c2f1b4505060478047035e0504146856701ba13d20d7c047011e06bc0ec838903950766023808f012222fc1c781af0397) (ReplayFast.packedGroup 6 0x8b402b8401021d0ba6174850911e51006829810a808316ac02043fb881634521cac4a9093a34ba140c4bf10a109fe1ca827f05010fde285850911950f96449850711310f862838509127105961f08164836b14740da852687c3141c27b88ce879f34ac2518d32870b011c1fb41a5870a069214cc04705310ae628984568397072c15c42d38b360b4a1e4c2410cc50ede02b85408267008409943358c160cd20dec1070379029e04080a682eb05d474f438f847e14420afc2430a69054e0af815300490db66bd8d4085a70b4c4df43658a8a404a198c3c90a2e368a172c4f712510b2e1118890818f031c5ef427b8416193c6ce41939ad63a240c941db887e15fc0ed424d801a093206fc0df0b8a10f2072cef50da1038673680e101ca0f3a139c27b04e62e5a15bc0ff1e7509e66fe8f8a83b307642bf42459a22345c24f8d1284773c246ef846e821b39943498e88813b043404e41e986da0f820edc43d0876038c6ee41d99cca3fbc1db8c5d005107460e88e771a4907468108c190816307a0dbc3c91b45064e2bf8267200e01842214155859e141c16840df81be18ba086c1db03a20322045c10d01163284653410d996a32c465140c797c22f4c24f8bd6813b0024378408b89521274659406d80ae1624045806d1bc217a400382df013a22bc2f784d30b02031c2f485ef05961932063c0c70b2a1192063c303039901b62c4808b09aa134c0368e9f00ae001c0aa85ed1bc20b7c0638acb1be60cb40cf800d080208ec1298b87021a262483788a6818f05542f680c700ae001c16f81930572033a0c9cbaf05b2023a0aac08b0be236a40f482e4818f162404584d30b0237bc13c85ed09260adc155406d80da17a42c0858900ae001c0ec81b680db16242c2806d018e105460b40c781161624269858502aa031c0048f6906ca0cb402b819282ab305c036c06d0b1237ba036c08b00ae16240ec806d044e09140aa818d08e10916045806d044e015c2c481d909a638b419684ef06ca064e20085d280db015c2c481d9011601b40c9824483b30e240ec406d8116067c02b84d509a60c9c24a8ae71bc201b40a7848280db1624198806c83b30e3c0ec439388c6228a14cc22305310d966f0808a869f2b543138d8685df1c145d742e5808e073213ec04707c90436086827c8597048c57c83dd144d09160c682451d450b0e254862d072506de2b381b6850b228c03988e684230f745da41fd83fa0d241a389ca83fb241c1a188fa81bb0d9427a40af89be24c405788a2811703741a08205071a16040fa81fd0ab21be419e858500ae001c189858f0a1a022c1de85e30be103762c4805701ba0e241c7812305f6084416a88af08c60e2451389e10585084617d838f07122bbc51683dd05de14020ecc8af15dd03762c48057000e084416584450bda17bc06782df03b20b9406e410d869e0a14086427d869e139c13e847c85cb0b64457808f175e050456585050566060c4f088e485ab1afc45040dd83b2015c00382cb0bda17bc06782df05b2023c06e41d9859608442c28057000e17b42c085890bde04a416f82b71bde0df47ed8c4103be22bc1938c5915aa076425e82e485970b2c10885890be236a46e28279008e12141fd81cd07523d8c0048df284f3015c2f885891b8a36a413c42c380e6239213ccee90a4908462c4839f1c160ddc1b4821103ee369416185ed0bde033c306808f05aa2ebc565831f088e0372086c27917122e7c0868ba888fb2f0c5d9810d1715111e2228057028211f4159818310fe23844788e99088d0ace02382b285ab17bc2c48def0a290b0e1cf81f71b4a16241b483771c161614161829708c90b0e02b80070be236a402390330a1a14945d78acb063e14fc1618f5305a914966f780f503160e621fdc3fb0769146626786af1e1905b604a816c888f011c484844711b10e4e1c987288a2b12945d742b398b6312c1598be68a0b0c7c23e45019fca2282242ccff176a0f74681409f813e0fca22bc4851f110e4e372839286cf16ac309836685df01cc177434f869e09e41428ba2869f2edc13e8cc685df239417788e084ff09fc1428b96860732ac85842f1869e115c124422185e20c0c11040b38a0202dc05988948a03254c05788c489fb0ffc69044f58b3e18a2236c05708d913be2bb86f889d3038c74a4395991a2ef41418d0281eb0e5419880f5171d137e05b80b3111912b60bd83f889270f4c0098492894b015c061449380ae3e441e944918af22dda241c1d91dc202647128bea88fb011c0a0827d09cd11a68098e1088672f045c982bb17010f5e1eb891e883b405c4f640d181a23fca20dcbc10506324215fc725057d105602480c6881316fc4e3406580ca3a521ebc5a712410afe02385a70bc1069e8088fb4808302dc15f403f808e010401f8fe100be02340828af915ea0f5c54181228083023401f8fe10082040c2f281a6808300fc04681031fc2069c02d805700762cac0b58def008107760ef909e826b07740e980c8826318240988134880b015c2da44018e82369445743f18362144c1d643c7877a0fca1acc35918321a3c689435986b2105c20c8c2286b334c420d8c20854b0d645d74023854a008a1dec5990cf50e86230899a85e71524850423989be124a050c4151e71022e1c68296807f011c01f404186820d6a01fc08b007e)))) (q (q (ReplayFast.packedGroup 6 0x40403e808102120bd419e809b020a0a3c052805708d63c243be82a52065034600880a7888a116a051c02100f63cdc051409b804201ec79b809b014708941ce409b8b460084008844500f600fc14680a3013601ec02b891e8147028c010801f1e6e015c05389ed00ae148a053c0a30b46008400f801100f600fc79b828d00ae11ac7848093888a263404985bf068a26aa051c01100f600fc2c38583051a3ffc2ac90af071a015c23583c5080e2b4c3be409b931a01ec2dd85bf1bbe23da049c44519e616ec2df8ddf1365008602b80211bb2015c008846b004201ec01f828d1e12041414783a88043008403d803f002204141478baf0126015c14b907c812701ec01f858700ae066c2028057002211ac327877d215e0084082820100f600fc09180a7099e026c049851b01ee0d8a04dc011020a054464e402180f600fc02b8011020a161c01081231f1a1aac5ac825714d10086120807b007e0a3402b801108d6161c2c1807d0102028c0108407020a015c8008067808e008a010c07b007e020403e828d0b06161c008805708d6028c1208f0902120404082809b215e0d5c0948021026e06d427085530036019c77a40a3832e3f4c04dc2410efa029471882790d260094310831b091d007e008807b007e0a3c2c3801e804311dc1e4401f820a015c42186ab182d004600880211f9a09f2008c07b007e0a3c1468021003e40241a08f3700220abc04cc07b00ae276a008c01100f600fc00f83fd0b0e160c02b82410792101c23b401180f600fc1478021003e2ebc2c8807b007e0a3c7e6900900ae27fc120828d06820ff42c38f370b0601ac203842d0022191c2cf85c31bbe174403f8247064e06cc4eb813d0309004603d803f0b0e160c12083fd080e0a3c02b8f3700fa0204067859b084217442eb822900220a6c1be4011804a1c2418b8010803f028c054802100f600fc2c38583051e026c00f832701c2090c04c834b076e0e6200fc09b00f600fc04084b500f603f4081803f0222034424d8271008e36646948c8d1a1e007c6914111808e2be2070c10301fa02a41a583ed064d028e03d803f051e02e408180fd015201f4040807b070628ac0e9834b064e032412184ac80430444054807b007e01f414780210146193c13d834b214217140ee84cf215d028e03d803f051a160c088802101460cf408180db00fa02042dc80251b8642147fb813505c6019c26490a91c6a0eaa051c1030152090c30485b90989008608881030152036c098807b007e0a3c06d807d0222040c00d80a9026602042c3802103824284857817b099e0de4051855302a204ea051c07b007e01f406d81030036008414780a90266028c3258123069618042e883e716d60382051c07b007e01f40818021010203241de80a28383155c243411180f600fc2c3807d0102044400d8021038215240ea8317075d0756010854900f6135c2468317090d070603d803f07fa0444010801b06f207042a580cf0c3e0fca0e0c3fd06f219ec2e8411180f600fc14785830b0e070426283eb0ba2075403d803f1e6e020406d8111045201ec1be83150c42180425a832683ab0ff420341c18a9e015c14341b3923623dc23d8916835b015c72d419f8026002c044c03f00f602220cbc57716e5063e236846a80cf132c033418d801a0054044417f9ad6064c13b84cc829b10742d5814c82173f7c08580d904a905d66d38d1481af323c06b8d3082b311844ac415781323be2033c06702fd05362d489fa81bb01ec02b892b00f6015c1eb40d78576308204dc05713fd020e26486a080ff071406e80ce80f7026c0ab807b09aa01fc04180a91df60662041c07f00f63c140e5407f80f6081c71f407b8136055c03d809b03a60bf404d807b017202ec20a407b8136015c041835501ae06b426a8efb00fe13040b5822d031e06540cb84d300f60c2c77a852d0876378406786dd085e04ec1ae86290b6a13944ff817481af015c041835502b1020e041809b00ae3ebc06a80d7031a0a9c0a6418d8136020c7dc810f1fbe0eb404d822d00ae075482b41759f96008c5c382e0818f09cc5d2408b818e0a0c045416f88b20e820b3c1c116110386028864b040213b407b8b29162e2d9c5ba832b0c29024e24580928137026c782809b01c2082c07e80d90106015c26089bf175e30bc326801881c3026c78280e1045a0444054809b032a063c03f84d51df6102a070c09b1e0a026c0ca818f0106015c0b5810503960ccc1ad84511d3e05d42bd8567175d02c622d8988813708b4200809b0226182c4f8832c8137100404d8def00ae026c200822d0162010c0c6847920821c3c04c82a88163026c02b84c109aa100476084d3045a067c71f8dab1c5a05bc23c846b09de3d147848b6d0555026e26a84011d82134c116804701c2011404d818d1e660ad47b481f8813701148138de1045a067c71681670132026c05882b681c3160c20084d3045a0a441288051036622d41168057041e11ac2ea80e11b9a13c2196c32d00861c3a0d9c04303650566116810b01ae03547ef8158852b0a546af4447847e01a4012443d8a16251221dc5392059083e12880511b5638b410740e181c2043220ac05704b2157215bc05709de0ada058c64701da02c2205c34b0e1d10266eb892f12d6263c204898485431684076837108860a842a18a388803) (q (ReplayFast.packedGroup 6 0x75204ac095020b0414003821b0076136c78f8189031d086e02f8a16812f086c7884095812a025c13e421b80b6016412241fd8bd62de42c98122833327840a6411b84e2046c6f7811b017202ec138807b007e0664114814501ea08fc12484dd01fe04d208dc19904e201ec01f8fdf1f723ebc08d80d905623a5407a41ad80f600fc11481ac83330dd4138807b007e08a40cc8445021e27c477e8fbd022602ec0d28267019a418c07a419986de01ec0fe8271076a06641b3822083330dec112807b04e20ed40cc865903fa086c1a383491b82250210dc07b04e20ed40cc865903fa116c37d88d6833301ec02b8ff900f6015c1a483431205062603d80070872017c0cc40fb9e0a0c9a044c07304361c6438d86890cee06240f78088814f011c6eb4029805203ec053807b11d6087402b89a10cb6011c74286df0e3a265422e8530835b043c02b85b50353033408940a780ae03ec023807b014e248c1a481a302b7116450240a781f60266230845a805303ec053820102b603ec1138011008e0974053802904b606a47f780991a062ed41ed8d0081330e4404c845a835301ec78381a9087e3e9424241a986e206a4719402981b200a413681ac84bb0dbc11480d904ba3c246e3818f1c01097611480d900f6096c12e80a71f7a3804144813503be09041fc8326835b03646ef81ad005106a61c8829b068a10f40d4429b963a2492113c227138a03ec02b89c3065e118415f871a844f056c2c18587044d03ee79b804700f603ec10f805713e627a422e85a91cd22f7214bc04711b5093e5de8d2918aa3234691856301090006000824e833700040cd42878002359a13ec001092d034600080d082ff00040bf410b8002042a041c001010501fe000807e82e700040b940e58002039204ec001013909ee000851880cb00040324275800213ba132c001078d094e00085b0848300041204135800204d2113c001080d083600083bc834300040d0420b800219320dec00103790676000819c83f7000436c41c98002177a0a1c0010285069600081a4800b000400241c580020af20a7c001052d04a60008252823700040fd40f180020712070c00102510326000811a81630004064408984363b2202ecde1008e0004725832102e20ac47ee807b000e017422680b50112053c2c740899d3e392c0b882b10642017422680b50af2134c26a8495116a0b747ee807b011203842608f97170e35e4058827f055611cc2788e708113000403d80070b0e174409482970b3617342398d791c71017674f81c901e23a7c1328fd500ba05c415882dd00f6130404481871f2e0a8a078cfd51d3e099402e8e4b02e20ac47ee807b000e03c42c2858f041202240af859f175d072e10e8b3a83872f040c18c5a836b082c4ff41ad80221cc20ccc001044e114a067c0010ad615dc14581370afa42d46b5857f1cce066c06741678ad21b5207ec5c9041a419a06ac28b1bdd033606d80ff03ee0d7c0668f7f008e03f407f81cc819b036406682d301aa3cf4091c001019d033607e82ad01fe0e6406d81f706be0f6c1fa40c587ba0332055c1ad08e902a6055865e80a3060c0e180028003011c57780011efe2c24000804b1516014455882750ac60fbc34f86a3022a1c040cb8afd15ae42745764001808e00040918a8b006e03140548a5d0c120d2c2ad8aed15ca2c24782819915de15842578f7b0ae2289a054c1230152103c1d88af90bde072a062c0011516059c091838b07122b5c57e80c51612047c2b08db50dce1c040da8a230c0d059e0b381228397048c20c840316022bdc31b838680030c9400081ca8207015c08142798af211a213bc23f0a1a172c1b2830484e701d403b888684df015c03d88ee8473131c11c426d808a3d0211cc4b10472006c7d1425f801637ca12bc2eb039909561418f6c849f1b74290424980423052123c3b306a509160eb800104dd0896112905900f60b2a06fc03b01bd090611485c0845b112c198420f882e0b0a106c5770605028605085588417015c7a9420789e2063a100c011021d07e664680f31a1d020603d8080826f15ac09b41e18bde11e20eec61109f20b9a0eac5670309074e102833f04d9070620b84fc837706ec1b68d50837706ec6a684a31a7906ee6bd849f1a7506a64ef834513e9058e0d4850705c902fe00080be818b2c242518afc800300040f08043018a030c00d807b0972058a000c0a90096048c0dd83250002011c5848b01095203cc1ff85f915ed06ee138810105f5035e02380d6837312ec77d41b5806e052470483b8804303640104025837606e401241b386260d920cdca390252170c03f833e832f17d46fc41858b2617ca0bdc50b05cd05162bc80f4826f0a2c10a413385060512098c563005a0a0c124408980760222012c02504be0c72088c5bf1295042623188c4820702340364101832a00fa07bc007001a00545a3864281c315a410a40d18076041410640c7848a0e541e740c1818e093a051c0570181026e0a582088127185c30c85d080fb01ec03e803e810300fc087402180f600fc089401f8db6374a008c07b007e02042c38d9500f600fc79b828d051e015c00881050202042400f80210136028c06880e108d627b44858f0901262ebc0e5814d05421942070c07b007e004404d8105051e2ebc03d803f051a156400890af1ffe) (ReplayFast.packedGroup 6 0x6401f824d199201442c481ab0bfe0ca417f85b516860f5202ac6850d461c042b2819680a742bc51a84bf00a6348a028c031051a332201accfb023a09c45de8183006a32340288d0f0aca3db42578d2880a300c46648035191a2ef409e8d29049e397c2b18121183e009468c403580620a2c664403199f60474138832b00622ef40c1805f0d8e0d32018ccfb06560474138828f191a00d41bf8d28805f126c62c8e29018d0066146803e801f09cc14240099cbe15a46ca8f7f001607f400485ed005e048a004c1fd0ad236540058e5f08ea063c00c80db0012059c26082150efa0fcc00783a31e6e0efc1dd847507e210c42228031008e1022018c44502aa08ec174400f8ad2002410a8f7f1ebe03d2004c58308ea00640c785691b2a003c0058009212e0f4c05f877c805f3eac5d74025830608dc02a806b074a09c401884a107b601e4178869f0d4a0f643418025005e126c02888bd023a398467c4051806204fc054402f80a2375a012c18304e2128435186cb069a0ca4352868300620bc41c0839100f203a4075829104a20c1c0128255005e04640f886c50dbe0cdc31e866c804b039c2c3849b0776126c1489027170e013c2ff84950992361c1a78ad5027200cc012836f046605a40a140a19cc2027e0da80a1096e12cc04485c9088207fc04f83011bb602c602b80070b1d027e04480a10b921104833809f0b3a048a050cd791cbe12cc25b8089036a4174850864715060b5c441800b09da099204ac0b909ba04d2044ce6105ae00242678f6880e30dec2da405f8d5204542998f1c806713542698e18804f11845ee40138b1200fc019806d0af2015c00380270b0a162401f803300da015c003805f0b12015c2c2803f006601b42bc800704120b7c009826b04f2023c004817900c2057c6f98135175d004e02b80070b1200fc019806d0af2161410485c300260dec03880f102be01fc188822d0dfe006c18f804e80e3162402b800705be08242c2803f006601b42bc837b1b72074c45a8da309e21aec0c786fe80bf14341898276804f09a41828491209a048c16f8f168027162401f803300da15e40098269060a124482680b4802705742c4803f006601b42bc81510a1e05842c28057000e17641bd8acb0026172c04a81b702460a740cd85c3014229540f186bb00be00fc02380c7004d004e2c48057007e00cc0368acb0af21614003826b04f206cc009830f0a1a0a7c0af821c8067012c5b480710b1200fc70380f50112015c01981891d8236a402384b30316093a019c0710b1200fc70380f51c16015c7bc834105aa00cc113408980e216242f68e5f0bde048c70382d905dd01c62c085690b12015c003837b00e217b472f80890412170c0258a871ef20cfc078807f0b1e0764058818e8113162404440b59f56048a038c58900e202261158f4480e3012c2b4858900ae001c0388f7f006501c66e285f1067609e2037c07101a201bc03880b5011101c6023894913c20564037c06f020601bc2c4893101b225442e480571126088c2318071058a02261bb895a80e301c402b8893008e1c5438d80890d9e19dc1a380f91286032c1048369127a18342f3894681b301bc02b889301b2378403988d880e3015c44980710207378446c40d980de015c44984550446011c6dd86730d6a162449880d912860e7c3e4804703ea07dc1a0833f04a20b3449e85cb1cce0824078859f0b1d03660238271073e08bc01f88d9068e2ed2037c94900ae01ba06bc14b0245034679b8892816b256423380470b4e18ac2da80e71e2901be837889280b734543668d0c80b3065402c805b013900ce193814f0341008e6818bbd18aa343c0998d228033006421b818e8033015c00c856b008e3cdc076825300661114008819904c1006678d804700ae004400c82910982035c07680330e6603d40d3826080333c6c03780ed00ae063c2e68019086a3cdc03d80d920b200cc22285bb008e008c068406f9e6e015c09b80ed0c8e041c05a81fb033a0ce41938ee900dd02d6076805701b23cdc09b8f330bca02d482240d9802215d406c818f0452036c7d780bb01723fdc1c740d98baa036420f40d780ae41fa019c0572056040c2b48057002241ec54385751cbe3ee481383970ad20044543873f1cbe012c7dc83ad1efe00cc06b4103886a063a068c94b13c227b200dc5890036063a058c20d00cb110c74484e88037006c2f6816d1cbe16142c08057000e048c2e180bf021a110c0ff81f701a20194036409584c60e0a02fc057000e172c11e8da28037015c00d804b012e12940eb81cf00da22d47f784cb0161006e00d84cf09aa22d42c48e5f0205006e02b8ec100be006c00a8a91020a30ec2c480150246015c003800d0b5e16041bd8a390b0a3dac2e1806d027601fc0ec405f80be3b0402b80071876048c04a85890b0216147098f69147201b40bf819b03b1017e760805f00d201b2115c00905ad02fe09185c304c9025e05f80971531089e2318412841f0fdc1f2402786b20a54112838501ae10a41ee80270772104c37586a702623244115820f185a16346454225808e10ca110c057000e143210ec1df175d086e10d8d2707f634c210dc21b1a1e1044689421b881a0f8a0c2cf990ace061409140b1887202c2084c4590211082e2f4820a83ab04d41be41898bd2048c02b80070b02))) (q (ReplayFast.packedGroup 6 0x69c2f0405f808e0b42013c3e109e6142417b861b00be18e4469802700ae223402380af0186015c039808d1701009e2d188d3043e24dc22e80270e361c9449b80470bc1017e26a82da80bb397c03640218462008202cc04705c1015602382ce80a33ffc04d4025843205ea00fc45907250016002805100ae007c1bb8a14803f1164023805100f6015c230891f000a009402c89d9068a007c028805708b211840128055000a01644ec807b123e1a2438381cb00ae0f6c75684cf1415016630d8360800b0014028805708c2116482d400580a2015c42f8055036a036c01284f3088a06c4114805907d2001485086470572017403e8112800b06d422284f3004a014406d8059045206c400283e900ae217c02f827480b336743238e9280ab014402b8025036a111402a81b100b242841bc83e910be08a400284f300f6017c26b405d85f2017202fc28701b605dc120805c80b313cc012805100aa06c403d86471f12016424484d680bb08a40e28df680b308a40da80db01060a1a02ac45900a2015c230908680a300942798d7900a2186c105863880a3118c22c8025041e35e40da84f3088a232c28188c502c2005c0038051008e01640d885c9000e110402a81f701ed01662bb805280ab172422081f701c6079c06f81cc80a72b6c45a806c80a306c42e483cb09023e4c27583e92152054c04480bc804b0094028846300ae0592012c05300ae116423080251419014e22c8463118e009627d802480a311642308e0c80930a6476c81ed0d161c5a01ec6551e9d00e60248047007227844854039807a248401c891f009201341ba806e809b086428585a7052e190474b40498072118448f40438352043a01ec377121600e404c891e807300e402b888706ee0dd41b4892100de0dcc4844039921600e402b8887008e17242f6891708aa006201cc057110e118c2c085850f4e011c07081230b86058c6eb4037888a028200bc047001239845b4809f002d00d602b8070806711d400c40318e160cf200ac011000e16042c48585031a023401880150bda03bc07d805d025100560198031008e0052019c5890b02004404684d3030e161400384450066172405f80fc806700447a940318b120402016c5cb0b8e17241e89054805716542db820b0b6500961bd806e804715fc8038440803b011c00cc019002a007402581cc803b007400a80170962131c52a84e31c36151451c8f6b00c6072404e4015803a008c377801d002e12c462a80150032340c01a802b0929008e00c801d002e12c462a80151a0600d424a84c7039a006400a8c8d003a005c2588c551a0600d424a84c71a322ef47608aa3183e02440124017802e00b462a801505163324681831f0061005e6948023002e0072016cd29064a012c011cd0f1a4a12a4011402b898e073200ac019003a00ac24d80151cc2073200ac577098e3dac1e680151c3214f42fd8191024500ae0158c55009600b4011c01d0032008c0e6402b80322ef401581831a0500ae01c801d00322ef401580370d0200cc0a3811d19f617fc1218117007a010c24a827f09a623aa021c01d003212cc0e6403d8aee131c36a84c3093242c41f380fc807300645de802b006e1a040198147023a33ec00e8039098e12542598022807300642b481cc806f00cc6948c8d0d46006413f83ee80670074377802d803a00640e6856b024201b436a401d9a5200645de801d005a010c646402d9efe00cc01c401d803a3dfc00e869f022a348c019803d18a9007635286e9003a126c00c8bbd191a00b42b180371a1e00cc1dc8c55097207442fc80d2806f158c00c8bbd005a1a8c38086a50d061a7c34e8d230bea007424d84bb096e31541e08d24803b348c00c8bbd1a5217d401b8c8d005a158c00e8c55023e129c024869f0d4a1a8c34e86830e0211fc0a4860709b206fc27f862b0a3e3492024c037191a34a400c8bbd008704c4681401d80322ef401b8c8d005a34a4691801d19f6049c0218cc901820dfc1958d02808700646918d29006e012c00e8cfb1a1e128c6468bbd1a0604c40e6869f050222d200ecd231a52012c68784a3006e00640248579003a010c13f81f88087090c02583d5035e159c2ca84c30bfa03246ec401d825a012c00c8043039a00740348fef088e162474a85d521310126694804b1a1e128c6468019177a030468181f900da0a4411a89a10b4a095c693403d9a0601246f98323051633ec10b8cc8806f00dc01cc32518a900de026803280332a0c01b801918a900de0088195007a021c0dc8195007e0a3c64680371a4a09c4687803901e612a46944039812e074201bc4b900b1008e687803703f2008c0908a350ace01b414886d4806f28d413f4023848e08e410d401d9a1e00dc2b38d27177a34a464680391fde0484681827f1a46008c25185f5046a00740fc862b1a4a091c1ea84b903c6147c1f48a2a806f2ef46948c8d0aca1b546818291026204843518d230e02128c51e40339a1e348c00c8bbd1a5215840428d028033343c01b80331a4634a42b0842b030200fc138828f003100ce7828d0f1a5212bc2b08d03002200dc00c82711eea00fc0c680328033323468786850d4a1a0c69484af00aa348c00c818118a6045c08e803399f617fc01940199a1e32346818d290d0a1a7c34e80531a32015469186a50dd236d43548011027a) (q (ReplayFast.packedGroup 6 0xec0cf80a2801b006c00685850b12191c2e5806100b9000e01280210b92000c6f0803f068201b4102830d00121102001c025004217241bb8d8901e2048c05880030c46007a013c01700d900660c48018804b011c000401f82fa35ac03f80308033012c2c28589020201b42f886470b960182000c0010055000e00180328023000c05f400f8006033a003c00101550016000800e8007001c000c0190006007c0088001000a08c40314005808e009402b80051429006600b8018803f000c0088057004a039c00f856902ce41ec2c581450611007e013803d008e0094008801f1e6e106c01a840d0051009e01281b50022015c1aa80270ad2011c67f8039176900d667f8c8705062eda00fc01f0049009e02b816b0daa009a019c58f0b3a0192017c171002a3872015cd790065009e00082f28007000c0088001021e0dec02280ed1cea0de4017400380220004087802b006a000c0668011000227c40ea8351064a0c7c008802501aa397c0238041008600e45c58bc1004e2eca021c01101ce33e45db8cc718a2047448786710e5501060088bc31a2e00e61ee80248007000c72f8059004a00440238210806b00ac00880010462010a015c02f000215bc1e2802b06f100be0da8024805301ec1da80198052160c023801100020cd401480031ffe011c008800100ae07d40fb83411fae006409b89ff00d2055c06282ac8053000c023800100ae00a40f981f5034a0d0400c8e9507be27fa014c0290022011c000802f0026133c01a81ff040a03940e6403580220004089402f8022011c000807b0936135c2ac8579066900a6023800108b20062013c40d02490096000801c804306d40c7801c801b06242f84005800a38ca001c2010003000479b8445004a000c00680291db21c64344804d0a16029c02b8047004e00847c289d1088a3b6438b86b10a16029c026807b20b2015c4f6814d00823a6403982930c1a04ba014c07b20b2011c2228057005225342d3806f1cd2195a014c4450072375a012c00d008e000c222807b1e6e0094017802911be080c4a7402f80ae00d44fd402980063cdc03d9059008e015c21684450a621c6c39087250dc23a2c0a685e0804b011c02b8021127226440f5899c801b3cdc0238003001a00940148057085a01ec82c844503d239a4297402580ae10b4006800300f641641388445005e009c64b89e10e2e253434886b10dea1c8c28580251e26183c22289ed031e02dc05684250582109c21183a70d0900d622280351bae142c01cc50700dd00d602b8967038e2842017c05713c227ea014c44513c1009e222807b00ae2374163891280070dec2028047005e0dec0148229037e0024008802706de042c5d78141064a0acc0c180dd1a2a05d4001402786ea00bc01a80268007015c07380030cfe1a0433786a30e561a146658137192100d60238009002201ec01a836f03be079470781c300b600e2013c0bb01fe011c1ba802f005208a40df8009002201ec0738035178234540ef8ff703ca316c0e18d31007201ac0e080270cfe092c813866f1d02025439581730516332a01ac04706f60032017c375008e0dec01a800d1a0d00a6023811b088a015c01a837b06ea341c0d1814c801b111402b8198800303b4091800110aa1874047801100ae09640498377008e01ec1bd90590c36002423c8049001a0aac5d7830d00bd00061bb80ed047e048c049861b06f600a4000400d8ad61b54091800d0f16097c630400d8246186c1928df3001a09ea014c4cf01da002445a81230c36187431a82071c2209e4188832104f5000603d9059088a015c0238029008e015c0b58009000200ba024c009088a015c091816b0c3618d4017802980520444024407380f6015c83089fb03ba27e2038c08b0375018e77e8de302e501660238cfe80a3082c023805100ae36a47a9801880a317b402b800701ad0126023804913e6197402c88cd00c63792024c07100a2258402c88cd02b60122038c3771425018e82386de80a301441ba89f280b3014479b89f280a30144509801308b23efc39086e1073501461bb89f306f6258400984590a12029a01ec1e101020f0c023807b007e015c12b401f803e015c0b7401380262814023846100663cdc0098a050cb2118401e8039192e1c6c39289e900a22314227802880a3004c5028461008e039c019403d802628142308062802716244ca801300ea01dc462807b0071004e4ca807300e2004c6f08058802726540398057008e01c400c80ab00362314111803f00722e0401e80f903de01445038e5d002602ca028c05706f602ca01ec057118a19d433b86890e363e1401e89d500a2281a039c047140a118400c847500f600a4224803880e3015c084406380f6018a030ce1103660884104402385da099c030802280d712ac001405b80b62172034c5671cb2061202dc1c100b501262858048804300846bc806388ea0072010c063131e01c4010897504de01ac49b821300d226a44cd8027016e0da434d898280e301ac49b80691352018c4c784451db21c5c348899b19a61b22035c0691352018c4c7826f06d6260c309806b088a087c74c899a80d706b4034c06306ee263a031c04702de278202fca410379009e013837b0a0e018c01383751156117c02f406380ae141c4d4845d00f623c402b89a90cb2325c38d8725008e) (ReplayFast.packedGroup 3 0x8e000400a80270022002c00681890042001c0018005001e0892002c58900c9000e008800b002a009c2c48021000e01942c48009000a00540048027116a0044010800b0b12064c01784450006005c028800f09a2048402a80130a4201c2004c00b001a062403380090023002c2c4801103b60082008c01d002a00dc036400b804200542e485890022381c005806c80230054008800d0b12006400f80a502560b2470785a1011215dc036804f00a6008c18c8db8802300340c4801b175e00542c48e0700da00b4005c5791be615ac0058010803f00340c48bae8037383c34986271fa6048a006c589001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23927 : (runProg 6 (evenMask 217) (s23927,get4 s23927 0) p23927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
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
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h22 h36 h48 h86 h88 h90 h94 h100 h102 h108 h112 h116 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3071 124)
  have u123 := (R u124 (R u116 (R u108 Z3105 108) 116) 124)
  have u122 := (R u124 (R u116 (R u108 Z3111 108) 116) 124)
  have u128 := (R u124 (R u116 (R u108 Z3114 108) 116) 124)
  have u92 := (R u124 (R u116 (R u108 Z3117 108) 116) 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s23927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4322,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),(R Z5795 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1930,Z6917,Z1930,Z1930⟩,(R (R Z2961 u122 122) u123 123)⟩,⟨⟨Z179,Z4736,Z179,Z179⟩,⟨Z982,Z6104,Z982,Z982⟩,⟨Z2110,Z7200,Z2110,Z2110⟩,Z3417⟩,⟨⟨Z386,Z4984,Z386,Z386⟩,⟨Z1199,(R Z6386 u88 88),Z1199,Z1199⟩,⟨(R u48 Z2359 48),(R (R Z7503 u88 88) u92 92),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3697⟩,⟨⟨Z565,(R Z5249 u102 102),Z565,Z565⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6717 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u124 (R u116 Z2678 116) 124),Z4018⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4426,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u15 Z766 15),Z5964,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1946,(R Z6955 u88 88),Z1946,Z1946⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z237 65),Z4773,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1071 u86 86),Z6148,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2143,Z7251,Z2143,Z2143⟩,Z3489⟩,⟨⟨(R u1 Z420 1),(R Z5028 u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z6458 u92 92),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z7544 u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3764⟩,⟨⟨(R u15 Z621 15),Z5295,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,(R Z6767 u92 92),Z1659,Z1659⟩,(R u113 Z2745 113),Z4074⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4510,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z6006,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2028,Z7032,Z2028,Z2028⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4858,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R u22 Z1102 22) u30 30),Z6202,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R (R Z2210 u44 44) u47 47),Z7298,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3561⟩,⟨⟨Z472,Z5116,Z472,Z472⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z6568 u122 122),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u113 Z2529 113),(R (R Z7651 u92 92) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3866⟩,⟨⟨Z676,(R Z5478 u102 102),Z676,Z676⟩,⟨(R Z1762 u100 100),(R Z6804 u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u63 Z2821 63),Z4142⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4612 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z952,Z6052,Z952,Z952⟩,⟨(R u48 (R u36 Z2047 36) 48),(R Z7112 u92 92),(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,Z3319⟩,⟨⟨(R u79 Z343 79),Z4922,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u22 Z1183 22),(R Z6290 u122 122),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2327,(R Z7409 u88 88),Z2327,Z2327⟩,Z3619⟩,⟨⟨(R u90 Z504 90),Z5175,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u94 Z1482 94),Z6632,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2549 49),Z7769,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3971⟩,⟨⟨Z715,Z5644,Z715,Z715⟩,⟨Z1873,(R Z6873 u122 122),Z1873,Z1873⟩,(R Z2882 u52 52),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4336 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),(R Z5802 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1934,Z6933,Z1934,Z1934⟩,(R (R Z2991 u26 26) u60 60)⟩,⟨⟨(R Z190 u100 100),Z4744,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z999,Z6112,Z999,Z999⟩,⟨Z2121,(R Z7206 u88 88),Z2121,Z2121⟩,Z3434⟩,⟨⟨Z397,(R Z4993 u102 102),Z397,Z397⟩,⟨Z1247,(R (R Z6398 u88 88) u122 122),Z1247,Z1247⟩,⟨(R u48 Z2363 48),(R (R (R Z7511 u88 88) u92 92) u122 122),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3721⟩,⟨⟨(R Z590 u44 44),Z5261,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6732,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u124 (R u116 Z2691 116) 124),Z4030⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4450,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R Z5976 u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1978,(R Z6973 u92 92),Z1978,Z1978⟩,Z3175⟩,⟨⟨Z247,Z4781,Z247,Z247⟩,⟨(R u22 Z1077 22),Z6164,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2153,Z7258,Z2153,Z2153⟩,Z3498⟩,⟨⟨(R u65 Z434 65),Z5050,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z6478 u92 92),Z1341,Z1341⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R (R Z7551 u88 88) u122 122),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,Z3823⟩,⟨⟨(R u15 Z634 15),Z5311,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6778 u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u22 Z2769 22),Z4092⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4524,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z888 u26 26),Z6022,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2033,(R Z7054 u88 88),Z2033,Z2033⟩,(R u127 Z3255 127)⟩,⟨⟨Z300,(R Z4873 u102 102),Z300,Z300⟩,⟨Z1150,Z6218,Z1150,Z1150⟩,⟨(R u108 Z2219 108),(R Z7313 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3582⟩,⟨⟨(R Z484 u26 26),(R Z5139 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1411,Z6580,Z1411,Z1411⟩,⟨(R u113 Z2533 113),(R Z7658 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3875⟩,⟨⟨(R Z695 u30 30),Z5507,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u36 Z1772 36),(R Z6822 u92 92),(R u36 Z1772 36),(R u36 Z1772 36)⟩,(R u127 Z2840 127),(R Z4154 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4628,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z965,Z6070,Z965,Z965⟩,⟨Z2066,Z7135,Z2066,Z2066⟩,Z3328⟩,⟨⟨Z354,Z4929,Z354,Z354⟩,⟨Z1187,Z6336,Z1187,Z1187⟩,⟨Z2342,Z7414,Z2342,Z2342⟩,Z3639⟩,⟨⟨(R u15 Z519 15),Z5210,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z6660,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7799,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3980⟩,⟨⟨(R u15 Z726 15),(R Z5718 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1912,Z6899,Z1912,Z1912⟩,(R u116 Z2886 116),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4350,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z758,(R Z5815 u102 102),Z758,Z758⟩,⟨Z1938,Z6939,Z1938,Z1938⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z201 1),Z4757,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z6122 u92 92),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2130,(R Z7213 u88 88),Z2130,Z2130⟩,Z3452⟩,⟨⟨(R Z403 u88 88),Z5006,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1264 90),Z6416,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2380,(R Z7525 u88 88),Z2380,Z2380⟩,Z3739⟩,⟨⟨Z602,Z5267,Z602,Z602⟩,⟨Z1606,Z6749,Z1606,Z1606⟩,(R u113 Z2727 113),Z4046⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4466,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z792 79),Z5990,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2002 u47 47),Z6997,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R Z3201 u30 30)⟩,⟨⟨Z262,Z4810,Z262,Z262⟩,⟨(R u22 Z1083 22),(R Z6178 u88 88),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 Z2163 108),Z7279,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3528⟩,⟨⟨(R u65 Z446 65),(R Z5064 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z6540,Z1355,Z1355⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),(R Z7562 u88 88),(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,Z3831⟩,⟨⟨(R u79 Z648 79),Z5451,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6791,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2801 u86 86),Z4112⟩⟩,⟨⟨⟨Z88,Z4536,Z88,Z88⟩,⟨Z917,Z6030,Z917,Z917⟩,⟨(R u36 Z2037 36),(R Z7085 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R (R u127 (R Z3263 u123 123) 127) u128 128)⟩,⟨⟨(R u15 Z317 15),Z4902,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1168,(R Z6230 u122 122),Z1168,Z1168⟩,⟨(R u108 Z2272 108),(R Z7334 u92 92),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3595⟩,⟨⟨(R u90 Z491 90),(R Z5157 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1447,Z6596,Z1447,Z1447⟩,⟨(R u113 Z2537 113),(R (R Z7684 u92 92) u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3881⟩,⟨⟨Z704,Z5605,Z704,Z704⟩,⟨(R Z1814 u100 100),Z6839,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u127 Z2849 127),Z4180⟩⟩,⟨⟨⟨Z158,Z4648,Z158,Z158⟩,⟨Z970,Z6080,Z970,Z970⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z7176 u92 92),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,Z3357⟩,⟨⟨Z372,Z4936,Z372,Z372⟩,⟨Z1191,(R Z6362 u88 88),Z1191,Z1191⟩,⟨Z2347,(R Z7432 u92 92),Z2347,Z2347⟩,Z3661⟩,⟨⟨(R u79 Z544 79),Z5215,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z6694,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2577 113),(R Z7829 u122 122),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3992⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5729,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1920 u102 102),(R Z6905 u92 92),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R Z2909 u88 88) u128 128),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4366,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z5956,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1942,(R Z6949 u88 88),Z1942,Z1942⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z226 65),Z4767,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1031 22),Z6134,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2135,(R Z7231 u92 92),Z2135,Z2135⟩,Z3460⟩,⟨⟨(R u1 Z408 1),(R Z5022 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1273,Z6436,Z1273,Z1273⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z7532 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3760⟩,⟨⟨(R Z612 u92 92),(R Z5280 u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1629 u30 30),Z6762,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u113 Z2738 113),Z4056⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4478 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5998,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2010,Z7012,Z2010,Z2010⟩,(R (R Z3224 u122 122) u128 128)⟩,⟨⟨Z275,(R Z4850 u102 102),Z275,Z275⟩,⟨(R u22 Z1092 22),Z6194,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u108 Z2175 108),(R Z7293 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3553⟩,⟨⟨(R u65 Z452 65),Z5072,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1381,Z6556,Z1381,Z1381⟩,⟨(R u113 Z2525 113),(R Z7643 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3848⟩,⟨⟨(R u79 Z659 79),Z5458,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1737,(R Z6797 u88 88),Z1737,Z1737⟩,(R (R Z2805 u86 86) u102 102),Z4130⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4552,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z941,Z6038,Z941,Z941⟩,⟨(R u48 (R u36 Z2041 36) 48),(R Z7091 u88 88),(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 Z334 79),(R Z4912 u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),(R Z6246 u92 92),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,(R (R Z7399 u88 88) u92 92),Z2295,Z2295⟩,Z3615⟩,⟨⟨(R u90 Z499 90),(R Z5162 u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u94 Z1478 94),Z6622,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2541,Z7750,Z2541,Z2541⟩,Z3915⟩,⟨⟨(R u94 Z709 94),(R Z5622 u102 102),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u36 Z1822 36),Z6848,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2859,Z4196⟩⟩,⟨⟨⟨Z162,Z4684,Z162,Z162⟩,⟨Z975,Z6096,Z975,Z975⟩,⟨Z2084,(R Z7190 u92 92),Z2084,Z2084⟩,Z3397⟩,⟨⟨Z378,Z4963,Z378,Z378⟩,⟨(R u22 Z1195 22),(R Z6374 u88 88),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u48 Z2351 48),(R Z7491 u88 88),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3680⟩,⟨⟨(R u79 Z555 79),(R Z5238 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1542 94),(R Z6710 u122 122),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u116 (R u113 Z2624 113) 116),Z4004⟩,⟨⟨(R u79 Z745 79),Z5744,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1926,Z6910,Z1926,Z1926⟩,(R u49 Z2932 49),Z4250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4326,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z5797 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1931,(R Z6918 u88 88),Z1931,Z1931⟩,(R (R Z2987 u26 26) u60 60)⟩,⟨⟨Z184,Z4738,Z184,Z184⟩,⟨Z984,Z6106,Z984,Z984⟩,⟨Z2115,(R Z7202 u88 88),Z2115,Z2115⟩,Z3418⟩,⟨⟨Z390,Z4988,Z390,Z390⟩,⟨Z1200,(R Z6388 u88 88),Z1200,Z1200⟩,⟨(R u48 Z2360 48),(R (R Z7505 u88 88) u92 92),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3704⟩,⟨⟨Z579,Z5255,Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6718,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u124 (R u116 Z2682 116) 124),Z4020⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4428,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z5966,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1948,(R Z6957 u88 88),Z1948,Z1948⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z238 65),(R Z4775 u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1072 u86 86),Z6154,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2144,Z7253,Z2144,Z2144⟩,Z3493⟩,⟨⟨(R u1 Z423 1),Z5039,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1322 90),(R Z6460 u92 92),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7546 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3773⟩,⟨⟨(R u15 Z622 15),Z5297,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6769,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2753,Z4076⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4518 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z6008,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2029,(R Z7036 u122 122),Z2029,Z2029⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4868 u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1129,Z6206,Z1129,Z1129⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z7307 u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3575⟩,⟨⟨(R Z480 u26 26),(R Z5118 u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1399,Z6570,Z1399,Z1399⟩,⟨(R u113 Z2530 113),(R Z7652 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3868⟩,⟨⟨Z689,Z5491,Z689,Z689⟩,⟨(R Z1763 u102 102),(R (R Z6805 u88 88) u122 122),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u63 Z2826 63),Z4144⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4618 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z960,Z6062,Z960,Z960⟩,⟨(R u48 (R u36 Z2048 36) 48),(R Z7114 u92 92),(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,Z3323⟩,⟨⟨(R u79 Z344 79),Z4924,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u22 Z1184 22),(R Z6292 u122 122),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2328,(R (R Z7410 u88 88) u122 122),Z2328,Z2328⟩,Z3620⟩,⟨⟨Z507,Z5178,Z507,Z507⟩,⟨Z1490,Z6648,Z1490,Z1490⟩,⟨(R u49 Z2550 49),Z7776,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3974⟩,⟨⟨(R u94 Z716 94),(R Z5654 u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1896,(R Z6880 u122 122),Z1896,Z1896⟩,Z2883,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4340,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),(R Z5804 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1935,(R Z6934 u92 92),Z1935,Z1935⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z191 u100 100),Z4748,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u116 Z1000 116),(R Z6114 u88 88),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2122,(R Z7207 u88 88),Z2122,Z2122⟩,Z3436⟩,⟨⟨(R Z400 u88 88),(R Z5003 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1259 u26 26),(R (R Z6400 u88 88) u122 122),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u48 Z2364 48),(R Z7522 u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3724⟩,⟨⟨Z593,Z5262,Z593,Z593⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6734 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u116 (R Z2696 u100 100) 116),Z4032⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4452,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z5978,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1989,(R Z6980 u92 92),Z1989,Z1989⟩,Z3177⟩,⟨⟨Z249,Z4783,Z249,Z249⟩,⟨(R u22 Z1079 22),(R Z6168 u122 122),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2154,Z7263,Z2154,Z2154⟩,Z3500⟩,⟨⟨(R u65 Z437 65),Z5055,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R (R Z6490 u92 92) u122 122),Z1343,Z1343⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R Z7553 u88 88),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,Z3826⟩,⟨⟨(R u79 Z645 79),(R Z5434 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6779 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u22 Z2773 22),Z4098⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4528,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z904 90),Z6024,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2034,(R Z7068 u88 88),Z2034,Z2034⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z308 15),(R Z4875 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1153,Z6220,Z1153,Z1153⟩,⟨(R u108 Z2224 108),(R Z7318 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3585⟩,⟨⟨(R Z485 u26 26),Z5141,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1415 u26 26),Z6586,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2534 113),(R (R Z7659 u92 92) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3878⟩,⟨⟨(R Z696 u30 30),Z5587,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1809,(R Z6823 u92 92),Z1809,Z1809⟩,(R u127 Z2841 127),(R Z4156 u102 102)⟩⟩,⟨⟨⟨Z141,Z4632,Z141,Z141⟩,⟨Z966,Z6072,Z966,Z966⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z7141,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,Z3335⟩,⟨⟨Z364,Z4930,Z364,Z364⟩,⟨Z1188,(R Z6346 u122 122),Z1188,Z1188⟩,⟨Z2343,(R Z7424 u92 92),Z2343,Z2343⟩,Z3641⟩,⟨⟨(R u15 Z531 15),Z5211,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1529 94),Z6666,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7801,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3982⟩,⟨⟨(R u15 Z731 15),(R Z5720 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1913,Z6901,Z1913,Z1913⟩,Z2888,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4352,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z5851,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1939,Z6942,Z1939,Z1939⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z213 1),(R Z4759 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1023,(R Z6124 u92 92),Z1023,Z1023⟩,⟨Z2131,(R (R Z7214 u88 88) u122 122),Z2131,Z2131⟩,Z3455⟩,⟨⟨(R Z404 u88 88),Z5009,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1265 90),Z6424,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2381,(R Z7527 u88 88),Z2381,Z2381⟩,Z3756⟩,⟨⟨(R u108 Z604 108),(R Z5277 u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1623,(R Z6750 u88 88),Z1623,Z1623⟩,(R u113 Z2731 113),Z4048⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4468,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z810 u112 112),Z5992,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2004,Z6999,Z2004,Z2004⟩,(R u94 Z3212 94)⟩,⟨⟨(R u22 Z263 22),Z4812,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1086 22),(R Z6180 u88 88),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 Z2164 108),(R Z7282 u122 122),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3531⟩,⟨⟨(R u65 Z447 65),Z5066,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,Z6544,Z1364,Z1364⟩,⟨(R u49 Z2515 49),(R (R Z7563 u88 88) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3832⟩,⟨⟨(R u79 Z656 79),(R Z5455 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R Z6793 u88 88),Z1712,Z1712⟩,(R (R Z2802 u86 86) u102 102),Z4120⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4542,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z922,Z6032,Z922,Z922⟩,⟨(R u48 Z2038 48),(R Z7087 u88 88),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z320 15),Z4904,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1171,Z6234,Z1171,Z1171⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z7341 u92 92),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3596⟩,⟨⟨Z492,(R Z5158 u102 102),Z492,Z492⟩,⟨(R Z1468 u30 30),(R Z6600 u122 122),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2538 113),Z7741,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3895⟩,⟨⟨(R u94 Z705 94),Z5607,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1815 u100 100),Z6842,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 Z2850 127),Z4186⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4664,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z971,Z6086,Z971,Z971⟩,⟨(R (R Z2081 u100 100) u112 112),Z7181,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3392⟩,⟨⟨Z374,Z4953,Z374,Z374⟩,⟨Z1192,(R Z6364 u88 88),Z1192,Z1192⟩,⟨Z2348,Z7446,Z2348,Z2348⟩,Z3671⟩,⟨⟨(R u79 Z545 79),Z5216,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1536 94),Z6696,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u49 Z2610 49),Z3998⟩,⟨⟨(R u79 Z742 79),Z5735,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1922 u102 102),Z6907,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2912,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4368,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z5958,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1943,(R Z6950 u88 88),Z1943,Z1943⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z227 65),Z4769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1063,Z6136,Z1063,Z1063⟩,⟨Z2136,(R Z7236 u92 92),Z2136,Z2136⟩,Z3464⟩,⟨⟨(R u1 Z411 1),(R Z5023 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1280,(R Z6448 u122 122),Z1280,Z1280⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7537 u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3761⟩,⟨⟨Z618,(R Z5282 u102 102),Z618,Z618⟩,⟨(R Z1630 u30 30),Z6764,(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R u113 Z2739 113),Z4062⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4484,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z6000,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2024,Z7014,Z2024,Z2024⟩,(R u63 Z3232 63)⟩,⟨⟨Z284,Z4851,Z284,Z284⟩,⟨(R u22 Z1095 22),Z6196,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 Z2177 108),Z7294,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3555⟩,⟨⟨Z455,Z5091,Z455,Z455⟩,⟨(R Z1388 u92 92),Z6562,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2526 113),(R Z7646 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3849⟩,⟨⟨(R u79 Z660 79),Z5459,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6798 u88 88),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2806,Z4132⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4592 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z948,Z6042,Z948,Z948⟩,⟨(R u36 Z2043 36),(R Z7093 u88 88),(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z335 79),Z4914,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),Z6254,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2300,(R Z7401 u88 88),Z2300,Z2300⟩,Z3616⟩,⟨⟨(R u90 Z501 90),(R Z5164 u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u94 Z1479 94),Z6624,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2546 49),Z7752,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3927⟩,⟨⟨Z710,Z5629,Z710,Z710⟩,⟨(R u36 Z1825 36),Z6849,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2875,Z4202⟩⟩,⟨⟨⟨Z172,Z4700,Z172,Z172⟩,⟨Z976,(R Z6098 u122 122),Z976,Z976⟩,⟨Z2086,Z7192,Z2086,Z2086⟩,Z3399⟩,⟨⟨Z379,Z4979,Z379,Z379⟩,⟨(R u22 Z1196 22),(R Z6376 u88 88),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u48 Z2352 48),(R Z7494 u88 88),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3683⟩,⟨⟨(R u79 Z556 79),Z5240,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z6714,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,(R u113 Z2632 113),Z4006⟩,⟨⟨(R u79 Z746 79),Z5751,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1927,Z6913,Z1927,Z1927⟩,(R u113 Z2955 113),Z4252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4328,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z751 79),(R Z5799 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1932,Z6930,Z1932,Z1932⟩,(R (R Z2989 u26 26) u60 60)⟩,⟨⟨Z188,Z4740,Z188,Z188⟩,⟨Z987,Z6108,Z987,Z987⟩,⟨Z2116,(R (R Z7203 u88 88) u92 92),Z2116,Z2116⟩,Z3420⟩,⟨⟨Z392,Z4990,Z392,Z392⟩,⟨Z1202,(R Z6394 u88 88),Z1202,Z1202⟩,⟨(R u48 Z2361 48),(R (R Z7506 u88 88) u92 92),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3716⟩,⟨⟨(R Z587 u44 44),(R Z5259 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6719 u92 92),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u124 (R u116 Z2684 116) 124),Z4024⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4436 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z5970,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1950,(R (R Z6958 u88 88) u122 122),Z1950,Z1950⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z239 65),Z4776,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1074 u86 86),Z6156,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2145,Z7255,Z2145,Z2145⟩,Z3495⟩,⟨⟨(R u1 Z424 1),Z5041,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z6468 u92 92),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7548 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3774⟩,⟨⟨(R u15 Z630 15),Z5300,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6772,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2767,Z4080⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4520 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z876 22),Z6014,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z2030,Z7038,Z2030,Z2030⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4869 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1130,Z6208,Z1130,Z1130⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7308 u88 88) u92 92),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3578⟩,⟨⟨(R Z482 u26 26),Z5120,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1400,Z6572,Z1400,Z1400⟩,⟨(R u113 Z2531 113),(R Z7653 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3873⟩,⟨⟨(R Z692 u30 30),Z5493,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1765,(R Z6819 u92 92),Z1765,Z1765⟩,(R u127 Z2834 127),Z4146⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4620 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z961,Z6064,Z961,Z961⟩,⟨(R u36 Z2049 36),(R (R Z7117 u92 92) u122 122),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3324⟩,⟨⟨(R u79 Z346 79),Z4926,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u22 Z1185 22),(R Z6294 u88 88),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2329,(R Z7411 u92 92),Z2329,Z2329⟩,Z3635⟩,⟨⟨Z512,Z5186,Z512,Z512⟩,⟨Z1491,(R Z6652 u122 122),Z1491,Z1491⟩,⟨(R u49 Z2551 49),Z7778,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3976⟩,⟨⟨(R u94 Z717 94),Z5660,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1897,Z6884,Z1897,Z1897⟩,(R Z2884 u52 52),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4342,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R Z5808 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1936,Z6936,Z1936,Z1936⟩,Z3124⟩,⟨⟨(R Z192 u100 100),Z4751,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u116 Z1006 116),(R Z6116 u88 88),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2125,(R Z7208 u88 88),Z2125,Z2125⟩,Z3437⟩,⟨⟨Z401,Z5004,Z401,Z401⟩,⟨(R Z1260 u26 26),Z6410,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2365,(R Z7523 u88 88),Z2365,Z2365⟩,Z3733⟩,⟨⟨(R u108 Z595 108),Z5263,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6744,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2706 49),Z4038⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4458,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z789 79),(R Z5982 u92 92),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1999 u47 47),Z6993,(R Z1999 u47 47),(R Z1999 u47 47)⟩,Z3194⟩,⟨⟨Z256,Z4801,Z256,Z256⟩,⟨(R u22 Z1080 22),Z6170,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2155,Z7270,Z2155,Z2155⟩,Z3510⟩,⟨⟨(R u65 Z440 65),Z5058,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R (R Z6492 u92 92) u122 122),Z1344,Z1344⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z7555 u88 88),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,Z3829⟩,⟨⟨(R u79 Z646 79),Z5436,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6780,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2774,Z4100⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4530,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z905 90),(R Z6026 u122 122),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u48 (R u36 Z2035 36) 48),Z7080,(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z309 15),Z4886,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1154,Z6226,Z1154,Z1154⟩,⟨(R Z2241 u123 123),(R (R Z7319 u88 88) u122 122),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3587⟩,⟨⟨Z486,Z5145,Z486,Z486⟩,⟨(R (R Z1418 u26 26) u60 60),Z6588,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u113 Z2535 113),(R Z7674 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3879⟩,⟨⟨(R Z697 u30 30),(R Z5599 u102 102),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1812 u100 100),(R Z6827 u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u127 Z2846 127),Z4160⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4638,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z967,Z6076,Z967,Z967⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z7172 u122 122),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,Z3341⟩,⟨⟨Z365,Z4931,Z365,Z365⟩,⟨Z1189,(R Z6350 u88 88),Z1189,Z1189⟩,⟨Z2344,(R Z7426 u92 92),Z2344,Z2344⟩,Z3654⟩,⟨⟨(R u79 Z539 79),(R Z5213 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1530 94),(R Z6670 u122 122),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2573 113),Z7813,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3984⟩,⟨⟨(R u15 Z732 15),(R Z5722 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1918 u102 102),Z6902,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u116 Z2891 116),Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4358,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z5854,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1940,Z6944,Z1940,Z1940⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z221 65),Z4761,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1025 22),Z6130,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2133,(R Z7228 u92 92),Z2133,Z2133⟩,Z3456⟩,⟨⟨(R Z405 u88 88),Z5011,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1268 90),Z6428,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2384,(R Z7529 u88 88),Z2384,Z2384⟩,Z3758⟩,⟨⟨(R u108 Z606 108),(R Z5278 u102 102),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1624,(R Z6752 u92 92),Z1624,Z1624⟩,(R u113 Z2732 113),Z4052⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4470,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z811,Z5994,Z811,Z811⟩,⟨Z2006,Z7007,Z2006,Z2006⟩,(R u94 Z3213 94)⟩,⟨⟨(R u22 Z264 22),Z4831,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u22 Z1088 22),Z6182,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u108 Z2166 108),(R Z7289 u122 122),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3536⟩,⟨⟨(R u65 Z449 65),Z5068,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,Z6546,Z1366,Z1366⟩,⟨(R u49 Z2518 49),(R (R Z7566 u88 88) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3842⟩,⟨⟨(R u79 Z657 79),Z5456,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1723 36),(R (R Z6794 u88 88) u92 92),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R Z2803 u86 86) u102 102),Z4122⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4544,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z924,Z6034,Z924,Z924⟩,⟨(R u48 Z2039 48),(R Z7088 u88 88),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z328 79),Z4908,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1174,(R Z6238 u88 88),Z1174,Z1174⟩,⟨(R u124 (R u108 Z2284 108) 124),Z7355,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3613⟩,⟨⟨Z496,(R Z5159 u102 102),Z496,Z496⟩,⟨(R Z1470 u30 30),Z6604,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2539 113),Z7744,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3903⟩,⟨⟨(R u94 Z707 94),(R Z5618 u102 102),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1817,Z6844,Z1817,Z1817⟩,(R u127 Z2852 127),Z4188⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4676,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z972,Z6088,Z972,Z972⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z7186,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,Z3394⟩,⟨⟨Z375,Z4955,Z375,Z375⟩,⟨(R u22 Z1193 22),(R Z6366 u88 88),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u48 Z2349 48),Z7454,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3672⟩,⟨⟨(R u79 Z550 79),Z5219,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z6698 u122 122),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,(R u116 (R u113 Z2621 113) 116),Z4000⟩,⟨⟨(R u79 Z743 79),Z5737,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,Z6908,Z1923,Z1923⟩,(R u49 Z2920 49),Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),Z5960,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1944,(R Z6951 u88 88),Z1944,Z1944⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z232 65),Z4771,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1065,Z6140,Z1065,Z1065⟩,⟨Z2141,Z7249,Z2141,Z2141⟩,Z3465⟩,⟨⟨(R u1 Z414 1),(R Z5024 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1287,(R Z6454 u92 92),Z1287,Z1287⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7539 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3762⟩,⟨⟨(R u15 Z619 15),(R Z5284 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1631,(R Z6765 u88 88),Z1631,Z1631⟩,(R u113 Z2743 113),Z4064⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4492,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z6002,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2025,Z7018,Z2025,Z2025⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z294 u86 86),Z4852,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R u22 Z1097 22) u30 30),Z6198,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨(R Z2187 u122 122),(R Z7295 u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3559⟩,⟨⟨Z459,(R Z5093 u102 102),Z459,Z459⟩,⟨(R (R Z1389 u92 92) u123 123),Z6564,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R u113 Z2527 113),(R Z7648 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3854⟩,⟨⟨Z669,Z5461,Z669,Z669⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z6799 u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u63 Z2814 63),Z4138⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4604 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z949,(R Z6046 u88 88),Z949,Z949⟩,⟨(R u48 Z2044 48),(R (R Z7094 u88 88) u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z340 79),Z4918,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z6268,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2319 u47 47),(R Z7402 u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3617⟩,⟨⟨(R u90 Z502 90),Z5169,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u94 Z1480 94),(R Z6628 u122 122),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2547 49),Z7764,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3931⟩,⟨⟨(R u94 Z711 94),Z5635,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u36 Z1831 36),Z6867,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2880 u52 52),Z4204⟩⟩,⟨⟨⟨Z173,Z4728,Z173,Z173⟩,⟨Z978,(R Z6100 u122 122),Z978,Z978⟩,⟨Z2107,Z7193,Z2107,Z2107⟩,Z3412⟩,⟨⟨Z380,Z4980,Z380,Z380⟩,⟨(R u22 Z1197 22),(R Z6378 u88 88),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2356,(R Z7499 u88 88),Z2356,Z2356⟩,Z3684⟩,⟨⟨(R u79 Z557 79),Z5244,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6715,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,(R u113 Z2633 113),Z4008⟩,⟨⟨(R u79 Z747 79),(R Z5791 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1928,Z6915,Z1928,Z1928⟩,(R u113 Z2956 113),Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4334 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R Z5801 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1933,(R Z6932 u88 88),Z1933,Z1933⟩,(R Z2990 u26 26)⟩,⟨⟨(R Z189 u100 100),(R Z4742 u102 102),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z995 u52 52),Z6110,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2119,(R Z7205 u88 88),Z2119,Z2119⟩,Z3432⟩,⟨⟨Z394,Z4991,Z394,Z394⟩,⟨Z1235,(R Z6396 u88 88),Z1235,Z1235⟩,⟨(R u48 Z2362 48),(R (R Z7510 u88 88) u92 92),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3719⟩,⟨⟨(R Z588 u44 44),Z5260,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6729,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u124 (R u116 Z2688 116) 124),Z4028⟩⟩,⟨⟨⟨Z35,Z4440,Z35,Z35⟩,⟨(R u79 Z785 79),(R Z5974 u88 88),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1977,(R Z6972 u92 92),Z1977,Z1977⟩,(R u127 Z3166 127)⟩,⟨⟨Z244,Z4777,Z244,Z244⟩,⟨Z1075,Z6162,Z1075,Z1075⟩,⟨Z2146,(R Z7256 u122 122),Z2146,Z2146⟩,Z3496⟩,⟨⟨(R u1 Z426 1),Z5048,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R Z6470 u92 92),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7550 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3813⟩,⟨⟨(R u15 Z632 15),Z5304,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6777,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u22 Z2768 22),(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4522,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z877 22),Z6016,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u48 Z2032 48),Z7051,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4871 u102 102),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1141,Z6210,Z1141,Z1141⟩,⟨(R u108 Z2217 108),(R Z7310 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3581⟩,⟨⟨(R Z483 u26 26),(R Z5129 u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1402,Z6574,Z1402,Z1402⟩,⟨(R u113 Z2532 113),(R Z7654 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3874⟩,⟨⟨(R Z694 u30 30),Z5500,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u36 Z1770 36),(R Z6820 u92 92),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R u127 Z2837 127),Z4148⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4624,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z964,Z6066,Z964,Z964⟩,⟨(R u48 Z2050 48),Z7133,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3325⟩,⟨⟨Z353,(R Z4928 u102 102),Z353,Z353⟩,⟨(R u22 Z1186 22),Z6310,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2338,Z7413,Z2338,Z2338⟩,Z3637⟩,⟨⟨(R u15 Z518 15),Z5191,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1499,Z6658,Z1499,Z1499⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7780,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3978⟩,⟨⟨Z719,(R Z5717 u102 102),Z719,Z719⟩,⟨Z1911,(R Z6887 u88 88),Z1911,Z1911⟩,(R Z2885 u52 52),(R Z4220 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4348,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),(R Z5810 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1937,Z6937,Z1937,Z1937⟩,(R u63 Z3126 63)⟩,⟨⟨(R Z193 u100 100),Z4753,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u116 Z1012 116),Z6120,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2128,(R Z7211 u88 88),Z2128,Z2128⟩,Z3439⟩,⟨⟨(R Z402 u88 88),Z5005,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1262 90),Z6412,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2368,(R Z7524 u88 88),Z2368,Z2368⟩,Z3735⟩,⟨⟨(R u108 Z600 108),Z5265,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6748,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2719 49),Z4040⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4460,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z790 79),(R Z5984 u92 92),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2001 u47 47),Z6994,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R Z3200 u30 30)⟩,⟨⟨(R u22 Z261 22),Z4802,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1082 22),Z6174,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2156,Z7276,Z2156,Z2156⟩,Z3527⟩,⟨⟨(R u65 Z441 65),Z5062,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z6536,Z1349,Z1349⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z7556 u88 88) u122 122),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3830⟩,⟨⟨(R u79 Z647 79),Z5440,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6786,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2800 u102 102),Z4110⟩⟩,⟨⟨⟨Z87,Z4532,Z87,Z87⟩,⟨(R Z913 u86 86),(R Z6028 u122 122),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u36 Z2036 36),(R Z7081 u122 122),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z314 15),Z4897,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1167,Z6228,Z1167,Z1167⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z7333 u92 92),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3589⟩,⟨⟨(R u90 Z488 90),Z5147,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1420 u26 26) u60 60),Z6594,(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨(R u113 Z2536 113),(R (R Z7677 u92 92) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3880⟩,⟨⟨Z702,Z5601,Z702,Z702⟩,⟨(R Z1813 u100 100),(R (R Z6828 u92 92) u122 122),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u127 Z2847 127),Z4172⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4640,(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z969,Z6078,Z969,Z969⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7174 u88 88),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3352⟩,⟨⟨Z369,Z4934,Z369,Z369⟩,⟨Z1190,(R (R Z6354 u88 88) u92 92),Z1190,Z1190⟩,⟨Z2345,(R Z7430 u92 92),Z2345,Z2345⟩,Z3656⟩,⟨⟨(R u79 Z543 79),Z5214,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z6672 u122 122),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2574 113),Z7819,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3990⟩,⟨⟨(R u15 Z735 15),(R Z5724 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1919 u102 102),(R Z6903 u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u116 Z2897 116),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4360,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),Z5954,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1941,(R (R Z6947 u88 88) u92 92),Z1941,Z1941⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z225 65),Z4765,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1027 22),Z6132,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2134,(R Z7229 u92 92),Z2134,Z2134⟩,Z3458⟩,⟨⟨Z406,(R Z5021 u102 102),Z406,Z406⟩,⟨(R u90 Z1271 90),Z6434,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2393,(R (R Z7530 u88 88) u122 122),Z2393,Z2393⟩,Z3759⟩,⟨⟨(R u108 Z609 108),(R Z5279 u102 102),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1627 u30 30),Z6757,(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u113 Z2733 113),Z4054⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4472,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5996,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2009,Z7009,Z2009,Z2009⟩,(R u94 Z3223 94)⟩,⟨⟨(R u22 Z267 22),Z4846,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u22 Z1089 22),(R Z6186 u92 92),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u108 Z2173 108),(R Z7292 u122 122),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3542⟩,⟨⟨(R u65 Z450 65),Z5070,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1367,Z6548,Z1367,Z1367⟩,⟨(R u49 Z2524 49),Z7590,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3847⟩,⟨⟨(R u79 Z658 79),Z5457,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u36 Z1727 36),(R Z6796 u88 88),(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R (R Z2804 u86 86) u102 102),Z4124⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4550,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z938,Z6036,Z938,Z938⟩,⟨Z2040,(R Z7089 u88 88),Z2040,Z2040⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z331 79),Z4910,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),Z6242,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R Z7398 u88 88),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,Z3614⟩,⟨⟨(R u90 Z497 90),(R Z5160 u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1471 u30 30),Z6614,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2540 113),Z7746,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3906⟩,⟨⟨Z708,(R Z5619 u102 102),Z708,Z708⟩,⟨(R u36 Z1819 36),(R Z6847 u122 122),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2855,Z4194⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4682,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z973,Z6094,Z973,Z973⟩,⟨Z2083,(R Z7188 u88 88),Z2083,Z2083⟩,Z3395⟩,⟨⟨Z377,(R Z4957 u102 102),Z377,Z377⟩,⟨(R u22 Z1194 22),(R Z6370 u88 88),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u48 Z2350 48),Z7472,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3675⟩,⟨⟨(R u79 Z551 79),Z5221,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z6700 u122 122),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,(R u116 (R u113 Z2623 113) 116),Z4002⟩,⟨⟨(R u79 Z744 79),Z5742,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1925,Z6909,Z1925,Z1925⟩,(R u49 Z2921 49),Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4424,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z5962,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1945,(R Z6952 u88 88),Z1945,Z1945⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z233 65),Z4772,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1070 u86 86),Z6144,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2142,Z7250,Z2142,Z2142⟩,Z3488⟩,⟨⟨(R u1 Z415 1),(R Z5026 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z6456 u92 92),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R Z2399 u102 102),(R Z7542 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3763⟩,⟨⟨(R u15 Z620 15),Z5289,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),Z6766,(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,(R u113 Z2744 113),Z4072⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4504,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z6004,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2027,Z7020,Z2027,Z2027⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z295 u102 102),Z4856,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u22 Z1100 22) u30 30),Z6200,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨Z2189,Z7297,Z2189,Z2189⟩,Z3560⟩,⟨⟨Z466,Z5099,Z466,Z466⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z6566 u122 122),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u113 Z2528 113),(R Z7650 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3861⟩,⟨⟨Z671,Z5463,Z671,Z671⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6800 u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u63 Z2815 63),Z4140⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4610 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z951,(R Z6048 u88 88),Z951,Z951⟩,⟨(R u48 Z2045 48),(R Z7108 u92 92),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3317⟩,⟨⟨(R u79 Z341 79),Z4920,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1181,Z6286,Z1181,Z1181⟩,⟨Z2326,(R Z7404 u88 88),Z2326,Z2326⟩,Z3618⟩,⟨⟨Z503,Z5173,Z503,Z503⟩,⟨(R u94 Z1481 94),Z6630,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2548 49),(R Z7768 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3955⟩,⟨⟨(R u94 Z714 94),Z5637,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6870,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,(R Z2881 u52 52),Z4206⟩⟩,⟨⟨⟨Z178,Z4734,Z178,Z178⟩,⟨Z981,Z6102,Z981,Z981⟩,⟨Z2108,Z7195,Z2108,Z2108⟩,Z3413⟩,⟨⟨Z383,(R Z4982 u102 102),Z383,Z383⟩,⟨(R u22 Z1198 22),(R Z6380 u88 88),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2358,(R (R Z7502 u88 88) u92 92),Z2358,Z2358⟩,Z3686⟩,⟨⟨Z562,Z5246,Z562,Z562⟩,⟨Z1553,Z6716,Z1553,Z1553⟩,(R u113 Z2636 113),(R Z4016 u102 102)⟩,⟨⟨(R u79 Z748 79),(R Z5793 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1929,(R Z6916 u122 122),Z1929,Z1929⟩,(R u113 Z2958 113),Z4320⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23927 ok23927)
