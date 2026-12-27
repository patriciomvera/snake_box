import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s27236 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 8707854102468317904964) (lf 57349)) (node (lf 6912663591) (lf 1008889885857382424) (lf 6912663591) (lf 6912663591)) (node (lf 1071978770998050958) (lf 860277698713649172) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17181819112) (lf 8560036924712169029644) (lf 17181819112) (lf 17181819112))) (node (node (lf 1006739467) (lf 1116999919636250640) (lf 1006739467) (lf 1006739467)) (node (lf 4362477615) (lf 1008911876090232860) (lf 4362477615) (lf 4362477615)) (node (lf 14430134423) (lf 860285396503117862) (lf 14430134423) (lf 14430134423)) (node (lf 16712130793) (lf 747678905225494548) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013756563) (lf 927837191689322542) (lf 12013756563) (lf 12013756563)) (node (lf 4362543129) (lf 8043645202929371578414) (lf 4362543129) (lf 4362543129)) (node (lf 123160135155924) (lf 1004423676336767044) (lf 123160135155924) (lf 123160135155924)) (node (lf 2056415) (lf 882795691481890852) (lf 2056415) (lf 2056415))) (node (node (lf 10477894764999764770828) (lf 1008926176385433690) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 47834057990151) (lf 105014367084580) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547813) (lf 6789032397843495747592) (lf 16443547813) (lf 16443547813)) (node (lf 3506479) (lf 8707691958588081111082) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3408249) (lf 9003002015344788996178) (lf 1597587)) (node (lf 7046750217) (lf 7822203197156533583896) (lf 7046750217) (lf 7046750217)) (node (lf 102158438020456222074355730) (lf 1004413777510744084) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 1044912086343614476) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020038157) (lf 1008913529116033048) (lf 3020038157) (lf 3020038157)) (node (lf 1089973376418857106) (lf 954858784151683116) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16711852185) (lf 945849386612178986) (lf 16711852185) (lf 16711852185)) (node (lf 8255266907) (lf 990873288056373268) (lf 8255266907) (lf 8255266907))) (node (node (lf 954846693886673028) (lf 1135014320695902262) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104751532957843482) (lf 9298140893534214635566) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12987084341976450695248) (lf 1062958370959122502) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2105597) (lf 8560118002699601379364) (lf 2105597) (lf 2105597))) (node (node (lf 1319055) (lf 864770297587531792) (lf 1319055) (lf 1319055)) (node (lf 1613961) (lf 105012487651336) (lf 1613961) (lf 1613961)) (node (lf 16577781927) (lf 8560027915313891016712) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 1044942872669356080) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 837765199679471754) (lf 9298086838244058185752) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 46734814781461) (lf 105014366699556) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 8117450174931155845132) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892722831) (lf 119857706909724) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 927847081589604396) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 134155384815664) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227553884) (lf 909808493958610964) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1253401) (lf 981890282822516800) (lf 1253401) (lf 1253401)) (node (lf 516155) (lf 8043744292016778559552) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 122610311200848) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 1062939679261327396) (lf 3326217) (lf 3326217))) (node (node (lf 6509830173) (lf 7600842263873569800208) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 990896930509520904) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 909801896485978120) (lf 16846266603) (lf 16846266603)) (node (lf 3342663) (lf 8707691962986127622194) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 819744752043212816) (lf 11208417415) (lf 11208417415)) (node (lf 11068532859376786243596) (lf 113254932512796) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16443482325) (lf 122606553006116) (lf 16443482325) (lf 16443482325)) (node (lf 16712130775) (lf 9003001976861882023948) (lf 16712130775) (lf 16712130775))) (node (node (lf 720655664502898824) (lf 116559171977260) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4362543159) (lf 1135023662652096556) (lf 4362543159) (lf 4362543159)) (node (lf 68725718605853) (lf 1004413779926663224) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 7453232293481722200100) (lf 1056891) (lf 1056891))) (node (node (lf 101715631349897) (lf 1135020368882270286) (lf 101715631349897) (lf 101715631349897)) (node (lf 565315) (lf 8043744303011894837332) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1044957723861254236) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 8560118003799113007142) (lf 3522845) (lf 3522845))) (node (node (lf 319523) (lf 9150512881256066826256) (lf 319523) (lf 319523)) (node (lf 7315529741) (lf 1004403881369075724) (lf 7315529741) (lf 7315529741)) (node (lf 7449731119) (lf 7231790286609372577804) (lf 7449731119) (lf 7449731119)) (node (lf 3195219) (lf 8707773031077955321912) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 945866977925791818) (lf 1138821)) (node (lf 1035923583015338118) (lf 819738698689380376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465169) (lf 1004393986301149204) (lf 5436465169) (lf 5436465169)) (node (lf 7852679219) (lf 7231889365801174908940) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 89620398571544) (lf 9597722763) (lf 9597722763)) (node (lf 3288702993) (lf 963886874261880860) (lf 3288702993) (lf 3288702993)) (node (lf 1761493) (lf 1004410480183771174) (lf 1761493) (lf 1761493)) (node (lf 16712114409) (lf 9002758786880050085908) (lf 16712114409) (lf 16712114409))) (node (node (lf 1220629) (lf 1008901984982138926) (lf 1220629) (lf 1220629)) (node (lf 106115288719513) (lf 7822347324439237607470) (lf 106115288719513) (lf 106115288719513)) (node (lf 138553499295956) (lf 1062957271447494724) (lf 138553499295956) (lf 138553499295956)) (node (lf 2023615) (lf 1044925280483147812) (lf 2023615) (lf 2023615))) (node (node (lf 10478164980977407000588) (lf 1117015863829921888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12027736546106338197510) (lf 107764958093380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986815079) (lf 6051198663690790535176) (lf 7986815079) (lf 7986815079)) (node (lf 3424565) (lf 97861903990832) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 4630585349) (lf 4630585349)) (node (lf 3825508361) (lf 9150368770466037219352) (lf 3825508361) (lf 3825508361)) (node (lf 133605361377491) (lf 1004418175557320724) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566579) (lf 8707664920497642422284) (lf 8389566579) (lf 8389566579))) (node (node (lf 79174300680324) (lf 13086588956) (lf 79174300680324) (lf 79174300680324)) (node (lf 3422855189) (lf 1135002771930857516) (lf 3422855189) (lf 3422855189)) (node (lf 1117015867253227672) (lf 107758515421232) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980599003) (lf 7305712375291212873748) (lf 16980599003) (lf 16980599003))) (node (node (lf 116558434312324) (lf 927848738104918074) (lf 116558434312324) (lf 116558434312324)) (node (lf 12550758555) (lf 9150449851752004452406) (lf 12550758555) (lf 12550758555)) (node (lf 12987084341976450596896) (lf 111057050402890) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249018081) (lf 882795692287361060) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269903) (lf 837748699420786704) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 860288693024784392) (lf 1663051) (lf 1663051)) (node (lf 1621361843598311524) (lf 6567788562548890320904) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3522881) (lf 990902974870536240) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 10939293740) (lf 1105927) (lf 1105927)) (node (lf 8633913991695749628042) (lf 9298113859841822457880) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045589) (lf 1004400584444756004) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863572) (lf 909804095912099852) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13892706439) (lf 136352529055772) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 1008911876090232876) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 882803389875388466) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599021) (lf 1098959680724140052) (lf 16980599021) (lf 16980599021))) (node (node (lf 10330320810210796666888) (lf 1116999922857476160) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564859) (lf 9298167925027583557696) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 129749620613200) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 9003056033251550101540) (lf 3490065) (lf 3490065))) (node (node (lf 4362346513) (lf 9150368766067990708240) (lf 4362346513) (lf 4362346513)) (node (lf 5436432397) (lf 1062954524547579912) (lf 5436432397) (lf 5436432397)) (node (lf 16040943787) (lf 1098953083654111240) (lf 16040943787) (lf 16040943787)) (node (lf 3375437) (lf 9002902918560800620594) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1677795335) (lf 878307490117713936) (lf 1677795335) (lf 1677795335)) (node (lf 91277957943850287122169870) (lf 123151745122332) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16443416725) (lf 1004423674189283364) (lf 16443416725) (lf 16443416725)) (node (lf 16577781975) (lf 738671705970737172) (lf 16577781975) (lf 16577781975))) (node (node (lf 87970662170760) (lf 119857706909740) (lf 87970662170760) (lf 87970662170760)) (node (lf 4362543159) (lf 1135024762163740716) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 1062972119954849848) (lf 8389402717) (lf 8389402717)) (node (lf 1007735) (lf 8707610890496253411364) (lf 1007735) (lf 1007735))) (node (node (lf 6789122479188201341064) (lf 981901280086278228) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1614019) (lf 9150566961834990714964) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1099000919389798492) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 8560199068592405823526) (lf 3473695) (lf 3473695))) (node (node (lf 1368227) (lf 8265105194513416765456) (lf 1368227) (lf 1368227)) (node (lf 7315628045) (lf 909804096918732812) (lf 7315628045) (lf 7315628045)) (node (lf 1958063) (lf 6272631652368769122316) (lf 1958063) (lf 1958063)) (node (lf 3539285) (lf 1098979471933440056) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 1098989367538090058) (lf 1138823)) (node (lf 3825524773) (lf 954846689523761176) (lf 3825524773) (lf 3825524773)) (node (lf 1728595) (lf 1004400583371014164) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 8707628891700623392780) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 878301993096364056) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 1117010363385823260) (lf 3959873587) (lf 3959873587)) (node (lf 2040023) (lf 1004418176765280294) (lf 2040023) (lf 2040023)) (node (lf 141303956185273) (lf 8707628896098669903892) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46731190542357) (lf 1135002774548742190) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565532897432) (lf 7896161322331974303790) (lf 105565532897432) (lf 105565532897432)) (node (lf 778327) (lf 1004413780866187334) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 7231925407792333471780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 1135043458626453624) (lf 270351) (lf 270351)) (node (lf 13893165191) (lf 129755190755423) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 8559955857719852957704) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 101160438923312) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 7046897713) (lf 9150404799263056248856) (lf 7046897713) (lf 7046897713)) (node (lf 8929188018558074372242) (lf 1044957719029415956) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131109) (lf 828739302619283468) (lf 8121131109) (lf 8121131109))) (node (node (lf 3154255887) (lf 102265520603164) (lf 3154255887) (lf 3154255887)) (node (lf 7852204069) (lf 954863182198259756) (lf 7852204069) (lf 7852204069)) (node (lf 104576584825608357357961242) (lf 115455096930352) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 9002812830075578630164) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 1008908582051905594) (lf 5838675991) (lf 5838675991)) (node (lf 16980123835) (lf 8265105215404137693238) (lf 16980123835) (lf 16980123835)) (node (lf 942181) (lf 1004423676739420234) (lf 942181) (lf 942181)) (node (lf 17248821441) (lf 8707745998485074772004) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826967) (lf 963849490866208784) (lf 1826967) (lf 1826967)) (node (lf 58829979607051) (lf 1004410478170505224) (lf 58829979607051) (lf 58829979607051)) (node (lf 1908965) (lf 8560036922513145774088) (lf 1908965) (lf 1908965)) (node (lf 3260741) (lf 127550328799280) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764917767) (lf 734170311808974864) (lf 4764917767) (lf 4764917767)) (node (lf 24741897609229) (lf 9298122867041077215256) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916741) (lf 882795693293994020) (lf 14295916741) (lf 14295916741)) (node (lf 2023543) (lf 9002920912068589207564) (lf 2023543) (lf 2023543))) (node (node (lf 26939175837705) (lf 107214061027372) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669479) (lf 963883575726948396) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 1004423675128807474) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224653533) (lf 9003001981259928535060) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330428900450345582600) (lf 954876381639639118) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11806208975238511067168) (lf 8265096221399022469198) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925283) (lf 990907373118521426) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 828753594659766310) (lf 3424537) (lf 3424537))) (node (node (lf 12953329817) (lf 7822284257551779889168) (lf 12953329817) (lf 12953329817)) (node (lf 7315628107) (lf 1099000913752653832) (lf 7315628107) (lf 7315628107)) (node (lf 1941613) (lf 8560117987306438590472) (lf 1941613) (lf 1941613)) (node (lf 3408207) (lf 9003001997752602951730) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9731907719) (lf 954870333050617872) (lf 9731907719) (lf 9731907719)) (node (lf 855780147877691534) (lf 864786790262095900) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470204565) (lf 1062954526426628132) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 7305649324896429572116) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 136350381572140) (lf 5570207763) (lf 5570207763)) (node (lf 8120639543) (lf 1135030259721961516) (lf 8120639543) (lf 8120639543)) (node (lf 6241820701) (lf 1004411581708681284) (lf 6241820701) (lf 6241820701)) (node (lf 115457138689183988937637950) (lf 6789167521225479897124) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107127819) (lf 1117009268907638868) (lf 6107127819) (lf 6107127819)) (node (lf 1613893) (lf 9150566962934502342742) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1099005865245966440) (lf 15906709733) (lf 15906709733)) (node (lf 3391789) (lf 9003056034351061729318) (lf 3391789) (lf 3391789))) (node (node (lf 368677) (lf 9298140877041540218896) (lf 368677) (lf 368677)) (node (lf 61028331806791) (lf 990868890211549196) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 7231862344203410636812) (lf 16040911023) (lf 16040911023)) (node (lf 3539287) (lf 8117477227315245695044) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 9003002010946742485066) (lf 1204363)) (node (lf 3288653833) (lf 1134990677302935576) (lf 3288653833) (lf 3288653833)) (node (lf 102158438020456222141603906) (lf 1004410478975811604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 882782497342357516) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 963859940656201752) (lf 13624500363) (lf 13624500363)) (node (lf 133603213598867) (lf 819750793317302316) (lf 133603213598867) (lf 133603213598867)) (node (lf 16711950549) (lf 1098983323579875366) (lf 16711950549) (lf 16711950549)) (node (lf 2056315) (lf 882786895388868628) (lf 2056315) (lf 2056315))) (node (node (lf 83418980732527781374738436) (lf 963877534855512118) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136352328261784) (lf 9298113871936450363438) (lf 136352328261784) (lf 136352328261784)) (node (lf 1827031) (lf 990900776048754758) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 9002812838871671652388) (lf 8658067521) (lf 8658067521))) (node (node (lf 778263) (lf 7822104113566684741648) (lf 778263) (lf 778263)) (node (lf 1908935) (lf 738665112055087112) (lf 1908935) (lf 1908935)) (node (lf 15638257831) (lf 738665108900970504) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 909834881834975280) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 9298023787849274884120) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995625029) (lf 1098959680724262932) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389332) (lf 7305793435686459179020) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301985295) (lf 113260637044764) (lf 5301985295) (lf 5301985295)) (node (lf 1387172460663029796) (lf 1135007169977434156) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 121510733439131) (lf 127558314950704) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 7748515297854340235284) (lf 2072701) (lf 2072701))) (node (node (lf 14429659287) (lf 1135014320964337722) (lf 14429659287) (lf 14429659287)) (node (lf 16913006778) (lf 8265069192104676802624) (lf 16913006778) (lf 16913006778)) (node (lf 106994141370981130044981282) (lf 1062972121162809418) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 8117477209723059650596) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 1134986279256424464) (lf 1318945) (lf 1318945)) (node (lf 1053962173398212802) (lf 1004413776705437704) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742763) (lf 9002776794681489833992) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 1062970465587003440) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 89619861700624) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416805) (lf 95660598984732) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330785941) (lf 909817291058266148) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147447) (lf 1098955282677628940) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907356971112272592904) (lf 105564055535660) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653869361651925142) (lf 963886874261880876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 1098983324385181746) (lf 6241869909) (lf 6241869909)) (node (lf 16980549869) (lf 747687701318516772) (lf 16980549869) (lf 16980549869))) (node (node (lf 10805780629) (lf 1008919577168183374) (lf 10805780629) (lf 10805780629)) (node (lf 12953526433) (lf 9150548944137946316878) (lf 12953526433) (lf 12953526433)) (node (lf 8929278100447367282850) (lf 1062964968028889170) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 1044926379994775590) (lf 3391773) (lf 3391773))) (node (node (lf 15101075617) (lf 9298023783451228373008) (lf 15101075617) (lf 15101075617)) (node (lf 7315529797) (lf 1004392886252634124) (lf 7315529797) (lf 7315529797)) (node (lf 16980484331) (lf 8707908112678497615880) (lf 16980484331) (lf 16980484331)) (node (lf 3178833) (lf 882806687403638840) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10268778629) (lf 981891930814890000) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959233624260750) (lf 981880382318559260) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12618104422856248672278) (lf 1098968476817285156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 8117306064141126238228) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12013707411) (lf 819750800632234030) (lf 12013707411) (lf 12013707411)) (node (lf 8120705081) (lf 9150422825756193669166) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 122608700489796) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105567) (lf 8707628904894762926116) (lf 2105567) (lf 2105567))) (node (node (lf 14698111115) (lf 1008923977362178134) (lf 14698111115) (lf 14698111115)) (node (lf 15369543813) (lf 9150593986731289870426) (lf 15369543813) (lf 15369543813)) (node (lf 16443613413) (lf 1099008066416705644) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 93463857463338) (lf 3359023) (lf 3359023))) (node (node (lf 125355399856260) (lf 783709901133414424) (lf 125355399856260) (lf 125355399856260)) (node (lf 113813078204559) (lf 1062926485121916940) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753462198504) (lf 8560027917512914272268) (lf 140753462198504) (lf 140753462198504)) (node (lf 3490139) (lf 1062957271447371844) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 9003002007648207601732) (lf 155653)) (node (lf 56628540203047) (lf 1116976278524887064) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978770998018190) (lf 738671709124853780) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17181802728) (lf 765688905688498188) (lf 17181802728) (lf 17181802728))) (node (node (lf 1812045835) (lf 1134996725959720976) (lf 1812045835) (lf 1812045835)) (node (lf 3288719377) (lf 1135012667535654940) (lf 3288719377) (lf 3288719377)) (node (lf 16577650887) (lf 1004400584578973734) (lf 16577650887) (lf 16577650887)) (node (lf 136905775456441) (lf 6567788569145960087572) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 954858789453594670) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 8265006131814288850990) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520916) (lf 1044942878508122180) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056383) (lf 891802890870849572) (lf 2056383) (lf 2056383))) (node (node (lf 85837127537679366701088780) (lf 1117012567442522202) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687883271) (lf 122606687084582) (lf 56630687883271) (lf 56630687883271)) (node (lf 15369543845) (lf 7453115184498247565320) (lf 15369543845) (lf 15369543845)) (node (lf 3277107) (lf 8117477213021594533930) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 9003056058540317540434) (lf 7158066364012550996100)) (node (lf 3825606693) (lf 7895990173451506008088) (lf 3825606693) (lf 3825606693)) (node (lf 120410953392339) (lf 81370236452884) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 1062926485121531916) (lf 2007157) (lf 2007157))) (node (node (lf 3020136461) (lf 1116999920173121560) (lf 3020136461) (lf 3020136461)) (node (lf 3825623077) (lf 963865983540641836) (lf 3825623077) (lf 3825623077)) (node (lf 2040033) (lf 1044957720505810986) (lf 2040033) (lf 2040033)) (node (lf 8255135803) (lf 1098959680723877908) (lf 8255135803) (lf 8255135803))) (node (node (lf 116558434312338) (lf 864793393975787578) (lf 116558434312338) (lf 116558434312338)) (node (lf 12550824107) (lf 9150593962542034059310) (lf 12550824107) (lf 12550824107)) (node (lf 12986944728738600452128) (lf 1062972120894373958) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050849) (lf 8707691955289546227748) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564833) (lf 954842291477118992) (lf 1564833) (lf 1564833)) (node (lf 15637979273) (lf 122604673695752) (lf 15637979273) (lf 15637979273)) (node (lf 15503777959) (lf 8707601867903835865096) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 1062957271447273520) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064422562) (lf 7896161310237346398232) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135158293) (lf 90166329212964) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 8707745985290935238668) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745222795) (lf 119859854393372) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 954868679756480556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855771) (lf 860288695843356722) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025498824900700) (lf 7748542319452104507412) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 13745439023113) (lf 981891934036115520) (lf 13745439023113) (lf 13745439023113)) (node (lf 516151) (lf 8265105220901695832128) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 127556167467088) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 1098968476817162276) (lf 3375377) (lf 3375377))) (node (node (lf 2214797329) (lf 7822203192758487072784) (lf 2214797329) (lf 2214797329)) (node (lf 5436432453) (lf 1004423672310235144) (lf 5436432453) (lf 5436432453)) (node (lf 15906726091) (lf 74772159791112) (lf 15906726091) (lf 15906726091)) (node (lf 3162443) (lf 9002839868166017318962) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 878301992559493136) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 116553870049308) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 945846088077295652) (lf 14832803989) (lf 14832803989)) (node (lf 16712130743) (lf 9003056020057410568204) (lf 16712130743) (lf 16712130743))) (node (node (lf 720655664502898824) (lf 116561319460908) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 466999) (lf 981902372551442476) (lf 466999) (lf 466999)) (node (lf 6510321749) (lf 101161445752888) (lf 6510321749) (lf 6510321749)) (node (lf 1056887) (lf 747687703466000420) (lf 1056887) (lf 1056887))) (node (node (lf 10805780617) (lf 963886879429279828) (lf 10805780617) (lf 10805780617)) (node (lf 581699) (lf 8265105231896812109908) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1062970465587028060) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 7748515307749944885286) (lf 3359007) (lf 3359007))) (node (node (lf 352291) (lf 7896161305839299887120) (lf 352291) (lf 352291)) (node (lf 7315628101) (lf 882782499154460684) (lf 7315628101) (lf 7315628101)) (node (lf 1958123) (lf 8559955859918876213260) (lf 1958123) (lf 1958123)) (node (lf 3227987) (lf 990893079265935416) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 990902974870585418) (lf 1204357)) (node (lf 1035927981061849222) (lf 837753097467297816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750412305) (lf 81370236190740) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332435) (lf 765688907835981836) (lf 8255332435) (lf 8255332435))) (node (node (lf 10403029131) (lf 107212584615960) (lf 10403029131) (lf 10403029131)) (node (lf 35737416605713) (lf 1008922871206674460) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150809) (lf 1004411579695415334) (lf 14430150809) (lf 14430150809)) (node (lf 136905641238713) (lf 6567806583544469602324) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1677893651) (lf 1008913530592428078) (lf 1677893651) (lf 1677893651)) (node (lf 136902151184567) (lf 8265069182209072152622) (lf 136902151184567) (lf 136902151184567)) (node (lf 1826911) (lf 1098986069003329604) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 1062939679261065252) (lf 1958111) (lf 1958111))) (node (node (lf 10478164982626875768844) (lf 1117015865977405536) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12027736550504384708614) (lf 122608834625599) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 6124985639985762959368) (lf 7047274567) (lf 7047274567)) (node (lf 3506485) (lf 1098976173398310960) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 7046897701) (lf 9297942723055982067736) (lf 7046897701) (lf 7046897701)) (node (lf 120410953375891) (lf 990873288258060308) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 9002812825677532119052) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9664831626) (lf 95668450738204) (lf 9664831626) (lf 9664831626)) (node (lf 7852154917) (lf 837769590141796396) (lf 7852154917) (lf 7852154917)) (node (lf 1794139) (lf 122608700391472) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 801722102901522452) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 954865386523361338) (lf 1237015) (lf 1237015)) (node (lf 16845856939) (lf 8265069186607118663734) (lf 16845856939) (lf 16845856939)) (node (lf 17248821469) (lf 122609103142986) (lf 17248821469) (lf 17248821469)) (node (lf 17249018049) (lf 7748515306650433257508) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564827) (lf 864770297587662864) (lf 1564827) (lf 1564827)) (node (lf 6107553867) (lf 828737104602660872) (lf 6107553867) (lf 6107553867)) (node (lf 16712016103) (lf 6789149491433807593480) (lf 16712016103) (lf 16712016103)) (node (lf 3547567) (lf 1062960569982206000) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 95668450910254) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 8043744270026546003992) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327135043605) (lf 860288694903832612) (lf 64327135043605) (lf 64327135043605)) (node (lf 1117027414004498644) (lf 7748542315054057996300) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892968591) (lf 138549404860444) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 1116998268757737516) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 1004411580500721714) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599005) (lf 8117513229723985657876) (lf 16980599005) (lf 16980599005))) (node (node (lf 10330428900450345598996) (lf 1135012670153392192) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564855) (lf 9298276011418640646208) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 129757338239056) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 9003074047650059616292) (lf 3326229) (lf 3326229))) (node (node (lf 6509830161) (lf 9297942718657935556624) (lf 6509830161) (lf 6509830161)) (node (lf 6241738821) (lf 1062924286098661384) (lf 6241738821) (lf 6241738821)) (node (lf 16846250187) (lf 9002812823478508863496) (lf 16846250187) (lf 16846250187)) (node (lf 3391821) (lf 9002920932959310135346) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1677860873) (lf 927831143100301328) (lf 1677860873) (lf 1677860873)) (node (lf 91277957943850287122137102) (lf 136347495268380) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206597) (lf 1044940127917113380) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 6567779561946705330196) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970662154376) (lf 119859854393388) (lf 87970662154376) (lf 87970662154376)) (node (lf 35737953558553) (lf 1008926169741606956) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321693) (lf 1098983324787834936) (lf 6510321693) (lf 6510321693)) (node (lf 1007727) (lf 9002758795676143108132) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 1008922871206674467) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 9150593983432754987092) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1062977068226936936) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 1044926379995037734) (lf 3490079) (lf 3490079))) (node (node (lf 1400995) (lf 9150548910053085855760) (lf 1400995) (lf 1400995)) (node (lf 12249124504285802479628) (lf 76972189941772) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16040943823) (lf 738667307924226060) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 9002902928456405270596) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 8117513259410799607882) (lf 1204359)) (node (lf 2617548809) (lf 981868287690637336) (lf 2617548809) (lf 2617548809)) (node (lf 50033618231379) (lf 828743701672427540) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 9002776796880513089548) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 878307490654584856) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319406406267060242) (lf 1008926169741606940) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1761433) (lf 1004423674323501094) (lf 1761433) (lf 1761433)) (node (lf 17249018041) (lf 9002776801278559600660) (lf 17249018041) (lf 17249018041))) (node (node (lf 5704458261) (lf 1135014320159031342) (lf 5704458261) (lf 5704458261)) (node (lf 136352328261814) (lf 8043735274921919152174) (lf 136352328261814) (lf 136352328261814)) (node (lf 778319) (lf 108858027147334) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 7305712384087305895972) (lf 2105473) (lf 2105473))) (node (node (lf 778273) (lf 684626311150501904) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 666607518017028104) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 9002677715489687502856) (lf 16040927463) (lf 16040927463)) (node (lf 3473719) (lf 1044936275599491120) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 7046832137) (lf 7822257240352062128152) (lf 7046832137) (lf 7046832137)) (node (lf 8929206032956583854226) (lf 1062930883168428052) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121131093) (lf 8117396131735627300876) (lf 8121131093) (lf 8121131093))) (node (node (lf 5301739535) (lf 107214866432028) (lf 5301739535) (lf 5301739535)) (node (lf 7852204053) (lf 963870381587218476) (lf 7852204053) (lf 7852204053)) (node (lf 104576584825608357357895706) (lf 122609640030256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 828743700665794580) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 1008913531397734458) (lf 5838921751) (lf 5838921751)) (node (lf 1573050) (lf 8265123229802647207990) (lf 1573050) (lf 1573050)) (node (lf 942183) (lf 1044946171204460618) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 9002893903664964468772) (lf 3162371) (lf 3162371))) (node (node (lf 1564815) (lf 981863889644126224) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 891817738707189768) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040041) (lf 8707610875103090622472) (lf 2040041) (lf 2040041)) (node (lf 3293509) (lf 129749620490288) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 878285499884830736) (lf 4765048839) (lf 4765048839)) (node (lf 59926403964965) (lf 8265123213309972791320) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443416787) (lf 1004410480049553444) (lf 16443416787) (lf 16443416787)) (node (lf 8121147507) (lf 945832893065330700) (lf 8121147507) (lf 8121147507))) (node (node (lf 44531361882121) (lf 100066497314860) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418983) (lf 1008919572671741996) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 1044940128856637490) (lf 6510321755) (lf 6510321755)) (node (lf 17249050861) (lf 9003056024455457079316) (lf 17249050861) (lf 17249050861))) (node (node (lf 10268893333) (lf 954876383787122766) (lf 10268893333) (lf 10268893333)) (node (lf 11806492703664705568800) (lf 9298113889528636407886) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990851) (lf 1004423677276291154) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 882796790993518630) (lf 3490073) (lf 3490073))) (node (node (lf 15100813465) (lf 7896071233846752313360) (lf 15100813465) (lf 15100813465)) (node (lf 6241738765) (lf 666609717040283660) (lf 6241738765) (lf 6241738765)) (node (lf 68726792478765) (lf 8560172030501967134728) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457359) (lf 9003056040948131495986) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10268778631) (lf 963859940119330832) (lf 10268778631) (lf 10268778631)) (node (lf 1071961176664260774) (lf 927837185984806940) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 1062939679261450276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643749955258445950943288) (lf 7453223277486374420500) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570453523) (lf 136352529055788) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 1135043453861691436) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 909834883244310596) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105595) (lf 7231889378995314442276) (lf 2105595) (lf 2105595))) (node (node (lf 6107389979) (lf 1135023667417153620) (lf 6107389979) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 9150593984532266614870) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443580645) (lf 1099005860212703327) (lf 16443580645) (lf 16443580645)) (node (lf 3440941) (lf 828755793683021866) (lf 3440941) (lf 3440941))) (node (node (lf 11074289796) (lf 9150593946049359642640) (lf 11074289796) (lf 11074289796)) (node (lf 100949364644900102929465358) (lf 1004423672578670604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 7453223273088327909388) (lf 16040714415) (lf 16040714415)) (node (lf 3359067) (lf 8707773037675025088580) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 1098993765584617552) (lf 1335435)) (node (lf 7046832167) (lf 6862972505321892069400) (lf 7046832167) (lf 7046832167)) (node (lf 102157552558725185994768402) (lf 891794096455729172) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 909804095509233676) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 963877532842246168) (lf 1155085) (lf 1155085)) (node (lf 837769598262853778) (lf 837765192095219756) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101239449) (lf 1099000915765919782) (lf 15101239449) (lf 15101239449)) (node (lf 8389615707) (lf 909808493555744788) (lf 8389615707) (lf 8389615707))) (node (node (lf 117108257235091) (lf 1008906383028650038) (lf 117108257235091) (lf 117108257235091)) (node (lf 1531963) (lf 8265105211006091182126) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1004423676470984774) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 7305739405685070168100) (lf 8658034785) (lf 8658034785))) (node (node (lf 86441664369572614215221262) (lf 8264825971336519286800) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630345) (lf 1004392885984198664) (lf 1630345) (lf 1630345)) (node (lf 16040911047) (lf 6567779555349635563528) (lf 16040911047) (lf 16040911047)) (node (lf 3522875) (lf 107757508788272) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 32438613270539) (lf 7822347312344609701912) (lf 32438613270539) (lf 32438613270539)) (node (lf 64327672045651) (lf 1099000914557960212) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028083) (lf 7453367388276404027404) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 113262784528412) (lf 9731956875) (lf 9731956875)) (node (lf 1387172460663029780) (lf 954865381221548076) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 138003542139083) (lf 129755190755376) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419804) (lf 8117450179329202356244) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 927848738507571264) (lf 12282159239) (lf 12282159239)) (node (lf 2064570) (lf 7896161332227578953792) (lf 2064570) (lf 2064570)) (node (lf 1892581) (lf 1098989367538212938) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 8560199067492894195748) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 6715398548333900709904) (lf 2214830105) (lf 2214830105)) (node (lf 981897982089117834) (lf 74773166686216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960491) (lf 801715503818473480) (lf 7449960491) (lf 7449960491)) (node (lf 3227975) (lf 1098999263142838320) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 107212047745040) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416781) (lf 100059182366748) (lf 59926672416781) (lf 59926672416781)) (node (lf 117112149942421) (lf 1004413778584485924) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 8117513225325939146764) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849072140) (lf 107215269134380) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651826838) (lf 981901273039798316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 1099000916571226162) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980549853) (lf 6567788577942053109796) (lf 16980549853) (lf 16980549853))) (node (node (lf 101715094446217) (lf 1008919579315667022) (lf 101715094446217) (lf 101715094446217)) (node (lf 17248559289) (lf 9298122896727891165262) (lf 17248559289) (lf 17248559289)) (node (lf 1876069) (lf 1098993765584724050) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 1062940778772693030) (lf 3440925) (lf 3440925))) (node (node (lf 1008911880453030032) (lf 7822347307946563190800) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5436383245) (lf 1004393985764278284) (lf 5436383245) (lf 5436383245)) (node (lf 16980484325) (lf 6051198665889813790732) (lf 16980484325) (lf 16980484325)) (node (lf 3211601) (lf 8117450199120411656248) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10268844169) (lf 1008895936393117712) (lf 10268844169) (lf 10268844169)) (node (lf 3288719405) (lf 1008901980485435420) (lf 3288719405) (lf 3288719405)) (node (lf 12618104422856248573974) (lf 1099000915631702052) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710125199416) (lf 8560027921910960783380) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161191059) (lf 837765199141748782) (lf 14161191059) (lf 14161191059)) (node (lf 466969) (lf 7600923345159537033262) (lf 466969) (lf 466969)) (node (lf 139103053766869) (lf 945863680263340100) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105535) (lf 9002776810074652622884) (lf 2105535) (lf 2105535))) (node (node (lf 14698373275) (lf 1117010368419266646) (lf 14698373275) (lf 14698373275)) (node (lf 1026937276495052932) (lf 9298167939321234718810) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 6051162634893771505672) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 1044928579018031146) (lf 3408175) (lf 3408175))) (node (node (lf 1368103) (lf 864774695634042904) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 1062972117002059788) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753462198504) (lf 8707601870102859120652) (lf 140753462198504) (lf 140753462198504)) (node (lf 3539291) (lf 1098986069003206724) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 9003074065242245660740) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1134990677302804504) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8781650092016033906830) (lf 1004392886789505044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 6567806579146423091212) (lf 1990771) (lf 1990771))) (node (node (lf 5033385995) (lf 1135014318145765392) (lf 5033385995) (lf 5033385995)) (node (lf 35737416622097) (lf 963883575726948380) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804116164807) (lf 860288695038050342) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130745) (lf 7231871355800711905300) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161436819) (lf 954870335063883822) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023577) (lf 9150449847353957941294) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553499295962) (lf 1044942872669577284) (lf 138553499295962) (lf 138553499295962)) (node (lf 2023663) (lf 909817289648767012) (lf 2023663) (lf 2023663))) (node (node (lf 10478164982626875818004) (lf 1135026963804553306) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12027736550504854511682) (lf 105015306608690) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9003074085041038983332) (lf 8559919828922833928200) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375413) (lf 1062942977796210730) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3449251) (lf 9003074078436385194076) (lf 1089541)) (node (lf 3288637449) (lf 8043564126041450856472) (lf 3288637449) (lf 3288637449)) (node (lf 133605092925651) (lf 122605479264276) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528306159701) (lf 1098955282677366796) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 79174300680324) (lf 1135014318682636312) (lf 79174300680324) (lf 79174300680324)) (node (lf 3825623061) (lf 1008901980485435436) (lf 3825623061) (lf 3825623061)) (node (lf 1843353) (lf 122607492284464) (lf 1843353) (lf 1843353)) (node (lf 16980599027) (lf 6789203541226405904404) (lf 16980599027) (lf 16980599027))) (node (node (lf 954846693886673028) (lf 878307492936286266) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12550824091) (lf 9298167915131978907694) (lf 12550824091) (lf 12550824091)) (node (lf 12987084341976450695200) (lf 1098987168514957382) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050817) (lf 9002839860469435924516) (lf 17249050817) (lf 17249050817))) (node (node (lf 1826977) (lf 783705503087034384) (lf 1826977) (lf 1826977)) (node (lf 1908873) (lf 860285394489851912) (lf 1908873) (lf 1908873)) (node (lf 1908841) (lf 9002749773083725561864) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 1098986069003108400) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981793255562) (lf 8265096191712208519192) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672045637) (lf 122606552743972) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040563618513108) (lf 9002893890470824935436) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892706443) (lf 123156241842204) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 963875879145439276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 1004403883919212594) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 8117477200926966628372) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 18143619751945) (lf 1008911880586788928) (lf 18143619751945) (lf 18143619751945)) (node (lf 516143) (lf 9298122889031309770816) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 127550328922192) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 8117513238520078680100) (lf 3408145) (lf 3408145))) (node (node (lf 4362346521) (lf 7895990169053459496976) (lf 4362346521) (lf 4362346521)) (node (lf 6241787979) (lf 1044909887320743944) (lf 6241787979) (lf 6241787979)) (node (lf 15906726059) (lf 1044909887320358920) (lf 15906726059) (lf 15906726059)) (node (lf 3195211) (lf 7453367409167124955186) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 837759150552727568) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349415) (lf 117653515894812) (lf 26941189349415) (lf 26941189349415)) (node (lf 16443416773) (lf 1004418176631062564) (lf 16443416773) (lf 16443416773)) (node (lf 16577880279) (lf 6125057704176870785044) (lf 16577880279) (lf 16577880279))) (node (node (lf 79724123619464) (lf 117658683621420) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825655833) (lf 1008923970718318636) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057749) (lf 1004418177973239864) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056879) (lf 8117315080136474017828) (lf 1056879) (lf 1056879))) (node (node (lf 12416458905) (lf 963886881576763476) (lf 12416458905) (lf 12416458905)) (node (lf 614467) (lf 9150548947436481200212) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1062972122370768988) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 8560172046994641551398) (lf 3408159) (lf 3408159))) (node (node (lf 417827) (lf 8043735258429244735504) (lf 417827) (lf 417827)) (node (lf 6241689613) (lf 891789698409218060) (lf 6241689613) (lf 6241689613)) (node (lf 1958119) (lf 9002677717688710758412) (lf 1958119) (lf 1958119)) (node (lf 3277139) (lf 1044936275599687736) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 1044946171204337738) (lf 1335429)) (node (lf 8486322024707295297670) (lf 864774695634173976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223377) (lf 122605479002132) (lf 6510223377) (lf 6510223377)) (node (lf 7718199347) (lf 8117333081340843999244) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 783715955561054232) (lf 11476770955) (lf 11476770955)) (node (lf 4362477585) (lf 1135023662652096540) (lf 4362477585) (lf 4362477585)) (node (lf 1843415) (lf 1004413778718703654) (lf 1843415) (lf 1843415)) (node (lf 16712114361) (lf 7453250299084138692628) (lf 16712114361) (lf 16712114361))) (node (node (lf 1946329107) (lf 1116988376039227438) (lf 1946329107) (lf 1946329107)) (node (lf 136901614297241) (lf 9150512897748741242926) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 1099000917779185732) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 1098968476816900132) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 1135030262339436640) (lf 270363) (lf 270363)) (node (lf 14430101703) (lf 120959097626716) (lf 14430101703) (lf 14430101703)) (node (lf 7047274535) (lf 666607514862911496) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 882806686598234160) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 7046733833) (lf 7084369463003828371480) (lf 7046733833) (lf 7046733833)) (node (lf 8929206034056162730178) (lf 1004423673115541524) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8389599349) (lf 7231952416195958210572) (lf 8389599349) (lf 8389599349))) (node (node (lf 9463480452) (lf 107214061027356) (lf 9463480452) (lf 9463480452)) (node (lf 7852154901) (lf 864791188308672556) (lf 7852154901) (lf 7852154901)) (node (lf 51133398278219) (lf 122608834625584) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 7748434233061047418900) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910035) (lf 954870335869190202) (lf 1677910035) (lf 1677910035)) (node (lf 16845856923) (lf 8265096208204882935862) (lf 16845856923) (lf 16845856923)) (node (lf 1153045214564941984) (lf 945866978798223434) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105569) (lf 8117450188125295378468) (lf 2105569) (lf 2105569))) (node (node (lf 1826971) (lf 927820693310373904) (lf 1826971) (lf 1826971)) (node (lf 5302214667) (lf 1004403881100640264) (lf 5302214667) (lf 5302214667)) (node (lf 1908967) (lf 7231871349203642138632) (lf 1908967) (lf 1908967)) (node (lf 3178821) (lf 115454224498736) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 117660831105059) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131661) (lf 8265105198911463276568) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308438262509879316) (lf 1004403882979688484) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135041812513980628) (lf 8117477196528920117260) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7600842263877932630150) (lf 138551552344092) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 1135012667535654956) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 909824987639660594) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 8560235087493820203028) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428896601853558792) (lf 1135014321366990912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564847) (lf 7896161339924160348238) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 134148203995216) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 765703199339659302) (lf 3375385) (lf 3375385))) (node (node (lf 6510092321) (lf 7084369458605781860368) (lf 6510092321) (lf 6510092321)) (node (lf 7315480645) (lf 1062972116733624328) (lf 7315480645) (lf 7315480645)) (node (lf 16846250155) (lf 7231952413996934955016) (lf 16846250155) (lf 16846250155)) (node (lf 3457357) (lf 1098976173398556722) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9739988966106397196292) (lf 927848735286345744) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384971431) (lf 138546786959388) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510330671253) (lf 1044925280483532836) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 6789140490831622602772) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 123156241842220) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 1117012562409111596) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057693) (lf 1099000916973879352) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007711) (lf 765702099828031524) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 1008922875703066708) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 9298167936022699835476) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1062977062656868447) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 9002956955159259398182) (lf 3522847) (lf 3522847))) (node (node (lf 1466531) (lf 9298122862643030704144) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 122604942393356) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 6567779557548658819084) (lf 16040943791) (lf 16040943791)) (node (lf 3408215) (lf 909834882237677636) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 9002956974950468698186) (lf 1335431)) (node (lf 7046750245) (lf 1008889885857513496) (lf 7046750245) (lf 7046750245)) (node (lf 63228026216531) (lf 1004403881905946644) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 801717702841729036) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 927848735823216664) (lf 11476885643) (lf 11476885643)) (node (lf 133603213631667) (lf 1135026961187029020) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711868569) (lf 1044957720237375526) (lf 16711868569) (lf 16711868569)) (node (lf 16712016057) (lf 801722100888240148) (lf 16712016057) (lf 16712016057))) (node (node (lf 1946329093) (lf 878307492667850806) (lf 1946329093) (lf 1946329093)) (node (lf 136351858475160) (lf 8265096203806836424750) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843423) (lf 122608834707526) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 801730898994544676) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 6420151563962208682000) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 1004384089891045384) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 6125057697579801018376) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 1062950674377408560) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (node (lf 7046897673) (lf 8265006119719660945432) (lf 7046897673) (lf 7046897673)) (node (lf 8929206034056095482002) (lf 1062972117538930708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389566565) (lf 8707691942095406694412) (lf 8389566565) (lf 8389566565))) (node (node (lf 5301723147) (lf 105564055535644) (lf 5301723147) (lf 5301723147)) (node (lf 7852040213) (lf 1008906378532012076) (lf 7852040213) (lf 7852040213)) (node (lf 104576584825607806998102042) (lf 120952655151152) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846119099) (lf 9002839851673342902292) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893319) (lf 1116999922454822970) (lf 10268893319) (lf 10268893319)) (node (lf 16913006778) (lf 8265105217603160948794) (lf 16913006778) (lf 16913006778)) (node (lf 843843) (lf 1044957722653294666) (lf 843843) (lf 843843)) (node (lf 3187075) (lf 9002902910864219226148) (lf 3187075) (lf 3187075))) (node (node (lf 1826959) (lf 1008885487811002384) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 1004411577682149384) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 9002758780282980319240) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 134148203872304) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 89619861569552) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 9298140881439586730008) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916693) (lf 891802892548751396) (lf 14295916693) (lf 14295916693)) (node (lf 8121147495) (lf 990868890010124300) (lf 8121147495) (lf 8121147495))) (node (node (lf 44533509398541) (lf 107214597963820) (lf 44533509398541) (lf 44533509398541)) (node (lf 7010591510958326464662) (lf 1117005965339246636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057755) (lf 1044957721042681906) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050845) (lf 9003074038853966594068) (lf 17249050845) (lf 17249050845))) (node (node (lf 10268893321) (lf 963883583041880142) (lf 10268893321) (lf 10268893321)) (node (lf 11806492703664705503264) (lf 8043744299713359953998) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1990819) (lf 1044950569250971730) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 909818389160394790) (lf 3522841) (lf 3522841))) (node (node (lf 12953329809) (lf 8265006115321614434320) (lf 12953329809) (lf 12953329809)) (node (lf 7315480589) (lf 1004384090159480844) (lf 7315480589) (lf 7315480589)) (node (lf 68726792429613) (lf 909801896888844296) (lf 68726792429613) (lf 68726792429613)) (node (lf 3490127) (lf 9003074055346641010738) (lf 3490127) (lf 3490127)))) (node (node (node (lf 84122371432581) (lf 963877532305375248) (lf 84122371432581) (lf 84122371432581)) (node (lf 1071961176664260750) (lf 954858784151683100) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 1062972118612672548) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 738671708118220820) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10134659219) (lf 138549404860460) (lf 10134659219) (lf 10134659219)) (node (lf 532537) (lf 7822257252446690033710) (lf 532537) (lf 532537)) (node (lf 8389369885) (lf 1004413780731969604) (lf 8389369885) (lf 8389369885)) (node (lf 2105591) (lf 765702101975515172) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 981902379597906006) (lf 12550627475) (lf 12550627475)) (node (lf 15369674949) (lf 9298167937122211463254) (lf 15369674949) (lf 15369674949)) (node (lf 15638241477) (lf 1099005867393450088) (lf 15638241477) (lf 15638241477)) (node (lf 3457325) (lf 882798990016774186) (lf 3457325) (lf 3457325))) (node (node (lf 15302172834) (lf 9298167898639304491024) (lf 15302172834) (lf 15302172834)) (node (lf 100949364644900102929432590) (lf 1044912086343999500) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960233) (lf 738667310071709708) (lf 16040960233) (lf 16040960233)) (node (lf 3391835) (lf 9002920942854914785348) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 1062970465587003472) (lf 1597579)) (node (lf 3825524745) (lf 7084333434206809341976) (lf 3825524745) (lf 3825524745)) (node (lf 102158438002440724053245970) (lf 1004411578487455764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 76971183046668) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957921293) (lf 981891931351760920) (lf 24740957921293) (lf 24740957921293)) (node (lf 1089973376620322978) (lf 864786790262095916) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2040021) (lf 882798991828877354) (lf 2040021) (lf 2040021)) (node (lf 8389615675) (lf 81369229557780) (lf 8389615675) (lf 8389615675))) (node (node (lf 117108257235077) (lf 1008913531129298998) (lf 117108257235077) (lf 117108257235077)) (node (lf 11584834533905444192282) (lf 8265123225404600696878) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843297) (lf 1044943972181205062) (lf 1843297) (lf 1843297)) (node (lf 8658034753) (lf 7453313358275015016484) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319067) (lf 79167790219280) (lf 1319067) (lf 1319067)) (node (lf 15637995657) (lf 1004393985495842824) (lf 15637995657) (lf 15637995657)) (node (lf 16040911015) (lf 6789140484234552836104) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 945863679390810160) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 7896134288639582126104) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132995624981) (lf 860278799299035172) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664576213) (lf 882782498147827724) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731956871) (lf 116561319460892) (lf 9731956871) (lf 9731956871)) (node (lf 1387172460662915092) (lf 1008908577555300396) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 121510733373595) (lf 129749620613168) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227619436) (lf 9002893894868871446548) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429905047) (lf 954870336271843392) (lf 14429905047) (lf 14429905047)) (node (lf 2064576) (lf 8043735284817523802176) (lf 2064576) (lf 2064576)) (node (lf 1925349) (lf 115455096930384) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 9002920925262728740900) (lf 3326211) (lf 3326211))) (node (node (lf 2214830097) (lf 6862972500923845558288) (lf 2214830097) (lf 2214830097)) (node (lf 1053955576127045770) (lf 945860934235734024) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 828737101985349640) (lf 7181262891) (lf 7181262891)) (node (lf 3260743) (lf 1062977062656868400) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 783715955024183312) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 102258474057756) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319253) (lf 105014366961700) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130803) (lf 9002956940865608237068) (lf 16712130803) (lf 16712130803))) (node (node (lf 79724190736521) (lf 113260637044780) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653868811560468630) (lf 1008922871206674476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 1004410481391730744) (lf 8389369947) (lf 8389369947)) (node (lf 16980484317) (lf 6789149506826970382372) (lf 16980484317) (lf 16980484317))) (node (node (lf 10268876937) (lf 1117005968225271886) (lf 10268876937) (lf 10268876937)) (node (lf 1153027620231119008) (lf 9150593980134220103758) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7315726437) (lf 1099000918718709842) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 1098969576328527910) (lf 3473693) (lf 3473693))) (node (node (lf 1335331) (lf 7896134284241535614992) (lf 1335331) (lf 1335331)) (node (lf 7315628113) (lf 122604942131212) (lf 7315628113) (lf 7315628113)) (node (lf 138554371817700) (lf 6272559594774731063308) (lf 138554371817700) (lf 138554371817700)) (node (lf 3244369) (lf 8707746009480191049784) (lf 3244369) (lf 3244369)))) (node (node (node (lf 684626317392527492) (lf 1008913528579162128) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 35737416622125) (lf 1116988373152940060) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134471) (lf 1004396186532397094) (lf 14430134471) (lf 14430134471)) (node (lf 16712130805) (lf 8707601874500905631764) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013723795) (lf 864786796906020910) (lf 12013723795) (lf 12013723795)) (node (lf 991289) (lf 7822284274044454305838) (lf 991289) (lf 991289)) (node (lf 139103322218709) (lf 1004418178778546244) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056439) (lf 801730896981262372) (lf 2056439) (lf 2056439))) (node (node (lf 981886983751221386) (lf 1135024766928781398) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1630279) (lf 105012756471820) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 6124949611188743929864) (lf 15906676901) (lf 15906676901)) (node (lf 3440943) (lf 1062942977795948586) (lf 3440943) (lf 3440943))) (node (node (lf 3691372583) (lf 954846689523630104) (lf 3691372583) (lf 3691372583)) (node (lf 1071978770998051014) (lf 1098955282677751820) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15973843176) (lf 9002749775282748817420) (lf 15973843176) (lf 15973843176)) (node (lf 3318163) (lf 8117513256112264724548) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1106053) (lf 3490145) (lf 909835981749305414) (lf 1106053)) (node (lf 1035927981531652258) (lf 783709901133545496) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6510223439) (lf 860278798225293332) (lf 6510223439) (lf 6510223439)) (node (lf 7852679251) (lf 6789167508031340363788) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033517067) (lf 107212584484888) (lf 5033517067) (lf 5033517067)) (node (lf 4362477613) (lf 1008919572671741980) (lf 4362477613) (lf 4362477613)) (node (lf 9076798001593970114710) (lf 1004403883113906214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018101) (lf 7748380189865518874644) (lf 17249018101) (lf 17249018101))) (node (node (lf 7748434236364146507923) (lf 963865988708352046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 9298023799943902789678) (lf 8120639513) (lf 8120639513)) (node (lf 138553297944788) (lf 1044957722250641476) (lf 138553297944788) (lf 138553297944788)) (node (lf 2023647) (lf 90165322580004) (lf 2023647) (lf 2023647))) (node (node (lf 10478164982626875817996) (lf 1135026965952036954) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027664488512300269574) (lf 105015709261880) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 8707493781512778776584) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 828760191729549360) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 1409359877) (lf 1409359877)) (node (lf 7046832165) (lf 8264925054926368129048) (lf 7046832165) (lf 7046832165)) (node (lf 133605361361107) (lf 945837291984273428) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121131123) (lf 8560090967907697573900) (lf 8121131123) (lf 8121131123))) (node (node (lf 79174300680324) (lf 10939105308) (lf 79174300680324) (lf 79174300680324)) (node (lf 7852204083) (lf 1116988373152940076) (lf 7852204083) (lf 7852204083)) (node (lf 2039961) (lf 122607894986800) (lf 2039961) (lf 2039961)) (node (lf 16980599019) (lf 7231925398996240449556) (lf 16980599019) (lf 16980599019))) (node (node (lf 116558232961156) (lf 927843788759089210) (lf 116558232961156) (lf 116558232961156)) (node (lf 16845856947) (lf 9298276001523035996206) (lf 16845856947) (lf 16845856947)) (node (lf 106390194929471084095471648) (lf 1099000917913403462) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105593) (lf 7453367401470543560740) (lf 2105593) (lf 2105593))) (node (node (lf 1269911) (lf 819734300642869264) (lf 1269911) (lf 1269911)) (node (lf 127556637982856) (lf 1004400582565707784) (lf 127556637982856) (lf 127556637982856)) (node (lf 8121032807) (lf 747672308155727880) (lf 8121032807) (lf 8121032807)) (node (lf 3506497) (lf 111056043720752) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7231862348606289805445) (lf 89619861889040) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053944578863022218) (lf 9150539907251877609496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995510293) (lf 860285396368900132) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863588) (lf 9002902897670079692812) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222791) (lf 123158389325852) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 981890277923356716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 882810542271004722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 9002920916466635718676) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 31337759285257) (lf 1008913531800387648) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581247) (lf 9150593972437638709312) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 127558314950736) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 9003001990056021557284) (lf 3457297) (lf 3457297))) (node (node (lf 6509830169) (lf 8264925050528321617936) (lf 6509830169) (lf 6509830169)) (node (lf 7315529803) (lf 1044957718224109576) (lf 7315529803) (lf 7315529803)) (node (lf 16040943819) (lf 1062924286098276360) (lf 16040943819) (lf 16040943819)) (node (lf 3244363) (lf 9002893911361545863218) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 864780748316999696) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 119852807585820) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295802005) (lf 990882084351082532) (lf 14295802005) (lf 14295802005)) (node (lf 16577880247) (lf 6272631656766815633428) (lf 16577880247) (lf 16577880247))) (node (node (lf 87970662170764) (lf 117660831105068) (lf 87970662170764) (lf 87970662170764)) (node (lf 8120639543) (lf 1117010363385823276) (lf 8120639543) (lf 8120639543)) (node (lf 53332555767837) (lf 1044957721445335096) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 8560036937906308562980) (lf 1056863) (lf 1056863))) (node (node (lf 12416393353) (lf 981901273039798307) (lf 12416393353) (lf 12416393353)) (node (lf 680003) (lf 8265123246295321624660) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1098999263142862940) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 9002893904764476096550) (lf 3440927) (lf 3440927))) (node (node (lf 1351843) (lf 8265096187314162008080) (lf 1351843) (lf 1351843)) (node (lf 7315431437) (lf 1004411577950584844) (lf 7315431437) (lf 7315431437)) (node (lf 1958095) (lf 6125057699778824273932) (lf 1958095) (lf 1958095)) (node (lf 3424597) (lf 1062950674377605176) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 1062960569982255178) (lf 1597573)) (node (lf 3288653861) (lf 927825091356885016) (lf 3288653861) (lf 3288653861)) (node (lf 1513262256791076880) (lf 860285395295158292) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16577896691) (lf 8560054939110678544396) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 878297595049787416) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1008923970718318620) (lf 1466419) (lf 1466419)) (node (lf 15101255833) (lf 122606687223846) (lf 15101255833) (lf 15101255833)) (node (lf 17249018089) (lf 8117333085738890510356) (lf 17249018089) (lf 17249018089))) (node (node (lf 1946361877) (lf 1116999921649516590) (lf 1946361877) (lf 1946361877)) (node (lf 136902151184537) (lf 9298086850338686091310) (lf 136902151184537) (lf 136902151184537)) (node (lf 778331) (lf 909835982755938374) (lf 778331) (lf 778331)) (node (lf 1827007) (lf 6789203550022498926628) (lf 1827007) (lf 1827007))) (node (node (lf 270359) (lf 1135030264486920288) (lf 270359) (lf 270359)) (node (lf 15503843527) (lf 127558314950719) (lf 15503843527) (lf 15503843527)) (node (lf 7986798663) (lf 6567707497755597504520) (lf 7986798663) (lf 7986798663)) (node (lf 3408183) (lf 909828284765110320) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 3825606665) (lf 7822239225953552613400) (lf 3825606665) (lf 3825606665)) (node (lf 8043744303020015894674) (lf 1044916484390510612) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306045013) (lf 7453313345080875483148) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9664831620) (lf 107214597963804) (lf 9664831620) (lf 9664831620)) (node (lf 3825508373) (lf 927841584031383596) (lf 3825508373) (lf 3825508373)) (node (lf 50033349713947) (lf 122609103093808) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846315707) (lf 8560090972305744085012) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 981886984287633466) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 8043744286519220420662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 990902975072010314) (lf 843877) (lf 843877)) (node (lf 2105537) (lf 8560172045895129923620) (lf 2105537) (lf 2105537))) (node (node (lf 1237135) (lf 954842291477250064) (lf 1237135) (lf 1237135)) (node (lf 50033081278475) (lf 882810539452432392) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712016101) (lf 747672310303211528) (lf 16712016101) (lf 16712016101)) (node (lf 3195205) (lf 120952453726256) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764852231) (lf 123156241842243) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416811) (lf 9150548914451132366872) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832804051) (lf 882810541331480612) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982748884) (lf 8707773006888699510796) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1187857) (lf 95668450738220) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 954876376337989676) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 97862910869554) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 9002956945263654748180) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428900450345598984) (lf 954876376337989667) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1581121) (lf 8043735292514105196622) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 134155384815696) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 801731996492890150) (lf 3408153) (lf 3408153))) (node (node (lf 10805780625) (lf 7600923328666862616592) (lf 10805780625) (lf 10805780625)) (node (lf 5033730061) (lf 1098953083654496264) (lf 5033730061) (lf 5033730061)) (node (lf 15772246187) (lf 828737103596027912) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 9002956961756329164850) (lf 3359055) (lf 3359055)))) (node (node (node (lf 84122371432583) (lf 954852740864573456) (lf 84122371432583) (lf 84122371432583)) (node (lf 131403384938639) (lf 819750793317302300) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206549) (lf 1044957720103157796) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150697582724241866934) (lf 7231862348601457147924) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 123158389325868) (lf 3422724115) (lf 3422724115)) (node (lf 3825655833) (lf 1117015860944044076) (lf 3825655833) (lf 3825655833)) (node (lf 8389369941) (lf 891820484734795844) (lf 8389369941) (lf 8389369941)) (node (lf 974943) (lf 6567806592340562624548) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 1008922877850550356) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 8265123247394833252438) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1062977070374420584) (lf 6778560549) (lf 6778560549)) (node (lf 3375405) (lf 8707908129171172032550) (lf 3375405) (lf 3375405))) (node (node (lf 1351717) (lf 8265123208911926280208) (lf 1351717) (lf 1351717)) (node (lf 44535523139655) (lf 945832893937762316) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 6789140486433576091660) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 7748542345840383574084) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 8707854105766852788298) (lf 1597575)) (node (lf 3825606695) (lf 1116976278525018136) (lf 3825606695) (lf 3825606695)) (node (lf 50033618214931) (lf 882786897200971796) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 828739301008605196) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 954870333587488792) (lf 13624369291) (lf 13624369291)) (node (lf 133602945163411) (lf 1135030259721961500) (lf 133602945163411) (lf 133602945163411)) (node (lf 1843413) (lf 1062972118746890278) (lf 1843413) (lf 1843413)) (node (lf 9445854497302812360888) (lf 828743699055116308) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5704491029) (lf 954870335600754742) (lf 5704491029) (lf 5704491029)) (node (lf 1116998273120780440) (lf 9150539919346505515054) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827035) (lf 1004418178912763974) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 8560090981101837107236) (lf 8658067553) (lf 8658067553))) (node (node (lf 778267) (lf 7084234350616960499728) (lf 778267) (lf 778267)) (node (lf 1630405) (lf 860277697908342792) (lf 1630405) (lf 1630405)) (node (lf 15638257863) (lf 6272631650169745866760) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 1098979471933243440) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 9150449835259330035736) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 1098983322371915796) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 9002839847275296391180) (lf 8389566549) (lf 8389566549))) (node (node (lf 5301723143) (lf 107215269134364) (lf 5301723143) (lf 5301723143)) (node (lf 1387139474911428628) (lf 1116992771199516716) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 121510733439179) (lf 122610311200816) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 7453367392674450538516) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282175639) (lf 1135009371618508858) (lf 12282175639) (lf 12282175639)) (node (lf 16913006778) (lf 7896134310629814681664) (lf 16913006778) (lf 16913006778)) (node (lf 843811) (lf 1062960569982378058) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 909817290051633188) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627507527822) (lf 1116971880478507024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 909832137216704520) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742795) (lf 8707628889501600137224) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 1098993765584617520) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 107212047613968) (lf 10134560903) (lf 10134560903)) (node (lf 26941055082509) (lf 9298167903037351002136) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785989) (lf 1004411579561197604) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 1062926485121794060) (lf 8121147479) (lf 8121147479))) (node (node (lf 44533509398537) (lf 102265520603180) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651925158) (lf 1135020364117164076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555816989) (lf 1062972119552196658) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527069) (lf 6272640672762163413028) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12416393367) (lf 981897981551394894) (lf 12416393367) (lf 12416393367)) (node (lf 96718788228421268019740704) (lf 8265105228598277226574) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1597603) (lf 1044957723190165586) (lf 1597603) (lf 1597603)) (node (lf 3375389) (lf 91264834207782) (lf 3375389) (lf 3375389))) (node (node (lf 15100813457) (lf 9150449830861283524624) (lf 15100813457) (lf 15100813457)) (node (lf 6241787973) (lf 738667311078342668) (lf 6241787973) (lf 6241787973)) (node (lf 8389500973) (lf 1044909887320621064) (lf 8389500973) (lf 8389500973)) (node (lf 3539279) (lf 7453367412465659838520) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9731907717) (lf 981874338628845584) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664227982) (lf 963865983540641820) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003847) (lf 1098983323445657636) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872496543863466164280) (lf 7748371182666264117268) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10403094675) (lf 138551552344108) (lf 10403094675) (lf 10403094675)) (node (lf 4362543129) (lf 8264979110216524578862) (lf 4362543129) (lf 4362543129)) (node (lf 123709890978005) (lf 107758515519556) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105583) (lf 8560054952304818077732) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 1008923975214694486) (lf 14698111123) (lf 14698111123)) (node (lf 14295801989) (lf 9298276023513268551766) (lf 14295801989) (lf 14295801989)) (node (lf 15638241445) (lf 1099008059235991647) (lf 15638241445) (lf 15638241445)) (node (lf 3506477) (lf 909820588183650346) (lf 3506477) (lf 3506477))) (node (node (lf 125355399856260) (lf 83565836730392) (lf 125355399856260) (lf 125355399856260)) (node (lf 131405532717255) (lf 1044957718492545036) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248919785) (lf 8117306059743079727116) (lf 17248919785) (lf 17248919785)) (node (lf 3473755) (lf 990899676335702084) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1099005860212703312) (lf 1335443)) (node (lf 7046897703) (lf 7600842268271616311320) (lf 7046897703) (lf 7046897703)) (node (lf 102158438020455122562727954) (lf 909808494965243924) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 990868890009862156) (lf 16309182643) (lf 16309182643))) (node (node (lf 1946296333) (lf 1008895936929988632) (lf 1946296333) (lf 1946296333)) (node (lf 1089971177395601554) (lf 927837185984806956) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1745049) (lf 93464864358442) (lf 1745049) (lf 1745049)) (node (lf 8255332443) (lf 945837291111579668) (lf 8255332443) (lf 8255332443))) (node (node (lf 83572884127876) (lf 1116999922186387510) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909018) (lf 9150566940944269787182) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010313297) (lf 1044957722384859206) (lf 70925010313297) (lf 70925010313297)) (node (lf 8657838145) (lf 828752496758816804) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319063) (lf 783705503086903312) (lf 1319063) (lf 1319063)) (node (lf 1908933) (lf 860280996443275272) (lf 1908933) (lf 1908933)) (node (lf 16577781959) (lf 738665111048454152) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 990899676335603760) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 8265069170114444247064) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135158341) (lf 1004393987374891044) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 7748515293456293724172) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745239183) (lf 117660831105052) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 1116994970222805036) (lf 1499191) (lf 1499191)) (node (lf 138003542139035) (lf 129757338239024) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020102025499227619420) (lf 9002902902068126203924) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7896026202252887867526) (lf 963877535526600768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 532543) (lf 9298113881832055013440) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 120952655151184) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 1044925280483409956) (lf 3178761) (lf 3178761))) (node (node (lf 4362346525) (lf 7084333429808762830864) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173196812426) (lf 1004418174752014344) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040960235) (lf 882780298319101960) (lf 16040960235) (lf 16040960235)) (node (lf 3293511) (lf 828760193340211250) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 13355835527) (lf 13355835527)) (node (lf 11068532859376786292748) (lf 105557411594268) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14832804037) (lf 90166329475108) (lf 14832804037) (lf 14832804037)) (node (lf 16712130791) (lf 8707854071681992327180) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520417976457) (lf 113262784528428) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 1117009263874179116) (lf 1515577) (lf 1515577)) (node (lf 6241869853) (lf 1004411580903374904) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131228) (lf 7231871364596804927524) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416393365) (lf 1117005970372755534) (lf 12416393365) (lf 12416393365)) (node (lf 1597507) (lf 9298167932724164952142) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 1044956066809110620) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 7231952430489609371686) (lf 3490077) (lf 3490077))) (node (node (lf 303139) (lf 8043708236831480463376) (lf 303139) (lf 303139)) (node (lf 6241787917) (lf 801717705861644300) (lf 6241787917) (lf 6241787917)) (node (lf 1957999) (lf 666609713886167052) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 909828285167910968) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1138699) (lf 1116982327450206224) (lf 1138699) (lf 1138699)) (node (lf 26941189365777) (lf 1135002771930857500) (lf 26941189365777) (lf 26941189365777)) (node (lf 16577650899) (lf 122606686961702) (lf 16577650899) (lf 16577650899)) (node (lf 136905775554745) (lf 9002749779680795328532) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161207443) (lf 878307492130979886) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 7896071250339426730030) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520916) (lf 990899676537126980) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056431) (lf 828752495148138532) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 1008926174237950042) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687948871) (lf 105013293342740) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547845) (lf 630578717843881992) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 6789203553321033809962) (lf 3457327) (lf 3457327))) (node (node (lf 3691307015) (lf 981868287690506264) (lf 3691307015) (lf 3691307015)) (node (lf 999912930287337614) (lf 1099000914021089292) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17181819116) (lf 747674507178983436) (lf 17181819116) (lf 17181819116)) (node (lf 3375457) (lf 9002956971651933814852) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p27236 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x79c0fa44058a361012120c1eb048109160f58244848707ac121511d86da40aa262c5170989446e1b4837a87830db41e043bb86da0eea1dcc36d0771193e0f6864e87ff146c1ff43fd8a360ff2201c51b08050b5e1a582d685b70d2c16d42dd86960b72216c36f08590cbe1a4832e841707a4105420783d2081a106c1e90419091e0f58246853707b414d429f83da0a7a217c36f085d08160f48204890f146424342d586960b5216cc34b05b10a760f6829c854307b4150424983d609221cac36b07290ef61b683bc877f0db41df443386de10ca266c5170999132628b84c8898f145c26344cb8a2e132a296c5150a5943f61b590fca1b315f484950c986de432285fc1eb217d155e2ab90d8a2331604798506783da419a82ac34b20a9180e0f4860288e3010c23851178bd2180288ac0e900ba0822889c14b2223200c3a8c8250ea109d6102820b0b3a09d23b2c7650335443e0178372a14342841b94791904a1e42886c05d036d442e2f485faa21301ec883c0bf1ecf073c07441f7840a081c003853b03ed3a167428f66a20b118c09151038af60dea880c5d90bb6156287fc179207909be388826f036d43f603285a3072943ee06380c300450dce1b08372a1f3003c2a090349ec7152400b82089d0f143438f852488630dbc2184e859d0a3a1c2258f629d0b110c21f8e84a1ef0d3405f9040a1eb110c7fe50f382da144425884130fe61fd441f88330eae1fb40c2818f08f143c638d84e721ce43be0e08f45901606143b0c7ab0ec112c60b986a3082612c2796c1cf02d13cae7a28f2b1cde10f479645298a1a14a2876c5e50bc61562875c34b026e0b52874c8031047209441150e78a1a07042738524a1cb0c1c1818892a1c700d403e509f8b06427a7b6ced12006110481044318c3e10c27b3ce891eda11047b350e1987635742208d0c9f6f3e9475184411f6d10c60828430a1bf1c8483590c70ab143764a483011145436e1b685cf0ab143662a480170415435e0ce81a702d14356022837aa1a703ec21950d1801e005c03e50cfa18e432a866c5190a2a12a2865c0590415432628b85190859431e2d0859d0e2143161b780fb08613d167a28e77087239e27a2c44708823d12835c72120d5430e1b784309c8f391c72883ef1cb13fae7f58ff507de3fea860c1e90b32081a85fc5cf0132091a85ec7150c5a1afa13bc34d04ed07e60f3858103f142ee13990b78be217b42ac435d8e620d7285ad0b5216e39041e68e5ea16f42d485b83cb1c8542e62b08372a16f0f4485ace4f1c9a0f8c71d50b387be0f6c1e48ff0a16342c46de80d31c2d42c606a80d71b013e8611982191c0136ce6d98dc7043637627a9cf5304423e82857c3490c22185419750ad87a60f3c80047b38ffa1eca0f9c03d03e542ae23490a982be048a853c5790db2191a852c6db2147118432450a18f6a1d2e3ce874aa13f011481a46b78a8a151c35b4b298b462ca284ec1170309421605f80e6a00b1c641a9469186d6146c28c83948d07075c84240eb8d061a4438840e581d606840724f3183ce01040fb45698182038a2b2c5650ada15a480245659e6215947994435820a10d2162c3430589426e2bb9034a0e30cfc838509986d6017c0658394a12f0b2459450958aee424e01e9034a123023c1dd4779907e1de2847c1a30366038a846c50d0a4e060c845c8010eb320cc3ac50898d4e1a942ac508783aa421605f80e8815f3c1c7ab82131b8502ae0558009015d08260f48208a107023c1de4b2983d22ca283dcfb3079a3e9a807c3470e560c2c1ae4ff9a01e3fe483d8feca01f403c1e783cd1cad403e80783e71c9142061a3835ca0ff0dac0ea80e900be03041ca507d82de12ca83dc3d5079a38f2200c51b0196100283cc08f077d41de3568427099141d683a8ff907ca395a83ac3e307d238f280ece55203a0f9c7fb50738f4e201e4048806a0e307341ab506f8d4605cc18f506d86921acc835c5e30e2141a628b83490d6a1c42833c61f020a0a7a832c0bf03aa0382831c59100a60e2a830c5e90bfd417e3558710a0bb1fac41f874ca0b71cd43d65059865206da82bc0df01494156336813d05b1414e2a9853f06f541462fb85f50e21413e30e86b505414136259819b0fea20cc3b2504b8262195c824c14f0cf2411e3a98809104d41162348122a087179c2ff50418bd209da81fc343025e196416386790f1a20fc40f503d8d521322094c57703e9048e094800b0245361e81e825904ae361a81ecd7b04b6368a347c6810d1e1c4281dc36d2075180e2cc82cf00c2082a2fec5fd0dee180a81dc5cf01320ef207bc0f701ea06da81cc1e703e510062f98400a05b0d3413a47e583da40b23e1c51b08011efe3fe87be8f6f20ac3e147358e6a1eda3e6c8190f9911c61b484708e731ce43f247b98b160e223c1c7390f051cde39b87b888e315fc238837a84e30d34138503782be047a81ac1e703f140ce07d8455024d40c6402874790321d1a817c5ff0ae21802594c06504150d5619f83548c9f03e414f46498c9e14fc3244a2d85ea0bf41718b2885c30b8481782ff05ce28b2817c2e116520b9451b42e185f20b8417b8a309efb3844701825d1ef9384612c825704963842785cdeb1e1609547764f4b9e963c3412d8dfca05b03e430a829ea05700fc1bd50298076049a813c1cd06a5) (q (ReplayFast.packedGroup 6 0x462a904c007002202b24f9c1c50e320bdc1a949e1a41227cc20389e0a41310342048b5c872303242f38390a40f17cc0658402a3bb04cc8ee5205811a480e2e28244a2870914048808d01cd1dbe0e6914284d308e412f876f0eea1de43d282690dca0d52900c6150c9547fe144809d1bd547f60b784db213947ee05981bd0816466481880da823b04cc32d819b0f2a0b1208dc11b023a008a3b4c76901b547c601980a480af143409880570a51419e83381770535477e2f991dea0cf419c8f8829ca3f3173412351f78d361b028fac7530f2937261558dc8a3e7027c8b851f18c3a1322827c6fd209e0b628f7c3f323db1f4c40251eb851e0b728f4c29120dd479e07c829aa3cb44848f1d0dd0d7d437e38b90dea3c30dbc1b684c6a3bf032c13b51dd8cb60b128edc401217e43ca8ecc013023d475e31b81171da144a68948180a3ab1cc429651d3899647460d487c2a2e305b434e9171030d473e3a88762a39b20ec35f51cb86821e5c39e831f02560a3c16c51c98352132a879c0cb21e51d960988764a38f0e9430051c5807e440a8e1d0dd224147060d480e8a37f1e8c1ab5139839a44e283dd07b1f3546f62c081f4a37700dc8dcc57d20690e461c88402a36f04440c151b58fea20028d9c355030e46c63af87a6a35f02cc06d51ad825e053a3b4c7470ed14446294911102a146ae70f8e190796386a8d4c7cf07e5469e3328710a34b0eac8d1c5e107e5468630c8710a33f1784134519da33a0f941e98f98a33b3e7c1e78fa8a3371cf43ff8522a33313b438b8526a32f1cb429651958b8a090a8c9c2571c1546463978600a31f206c3d0514983920a2c0509148a31b08e4190518b8a5244440a7518984e209dc2f68246a30f05b40c391858eb2200429151838ef21d0a8c0c1af02d145fe35183ab096545f635a84cca2f704cc23d5179839e03828bbc13705b145d66fa8e0b049638728b9c03b014d45261aa914901b505d63578174853302f4074417582ea0a6419747658eb21d928b8c6c110771d8441d516f818203a28b6c25d1c1545ae09b82daa2d301ec7b35167871e15628b2c0590411458e1ce80e8a1bf437c29351618b3208228afc131029d45768948148a2b715f40fa51598352038a8abc39b01d145560bd86b50995454e1c683fea2a304440c2514f864208dc816514da286452e3d388070a5145263a487a6a28f02fc816514586aa09843ba87a4a2871c7c1aa5141806e40d289fd08b030d44f60b78186a27702fc89251398e3e0d548398526a26f05b40c351359f3e0f6c70f5133806644c604780aca25f0f6470c512d830e422c293512b83ae14b2894c7590e9d449e3a987a6a24b17a481650f38be640b2135c5e104d5432e2cc90ca8ebb1d1c3ae50e58e721ec2794c3cf1e51437e36090dd90362002867c09d015637aa85dc2211e110d761a3835ca1731e9c4038e868f671ecc3b550ad8082426a846c80f0ffd015e39e87fe80ab015402b81b68e771cec3b5507d83a242023b8c77104c141d62f38402a0d7004403e503f8bce17e2813c69b0f7140762f38600a00b00dc81c484589da4482421c43f1d3121062f482728f370c843cd880a907f206c361483d83d2437a137c34d04dd20ce26d90f284eb07a413a4831869a42ea416c1e9219d20ae0e0908c8a4b1c6c292482585e640fa40ed075203912c628784b090330f548564809805242e2353c6a720d51ff687290dc86f70db41bd433f867e40123fcc72f0bfd1ee6287907c87670d8c3dc4357867e0d5a134c34504d10d961b283b28a4f1434293438586c60e121c5c36307150b1e1a182c684d70d1413542c386860b0a149c1e505251eae19f902686a70cfc1a94351867e0d4220ec36708390e1e1b1838687130d8c1c4441986ce1062210c3670841106e1b3841a8967143c25943f38a260fca3b3c7ab0ecd1ea63d587a88f371eac3cd47558f561d520cdc80903351d7e404875e8fab20243ea479d90121fe23a4c8090e911d4e4048752800b1e7400247418f3a1d0239dc7fd0e751f4e40c87d28eff20643bf477590321dd23f3c8250fcd1e2641287888fdf20943f7481b906620c23fac8330fe91f2e41987ca8f3320cc3cc478790661e1a3b8c8330ee1203e41f880e8e7b20fc39e47f3907e1fca3f5c83f0fd51f3e41f87ce8f2f20fc3cb478d907e1e3240bc81710351f7640e87dc8f8f20743e347db905a1f6a3b6c82b0ed91cce41587328fbf20ac3ef46f1908a1bc2409c8410de1204642186f0901f20f43784539902214e2406c80f0a711db640685388ed7204c29c419b8ed6066a3b4c76903351d9e3b6819a8ec71d9c0cd473d8ec6066a002c73d00091cee39d80048e671ccc0025123808611b488d431d86820c7218fc341063d0c861a08320896b143c25a44798a2211e223dc51108f50fd628983f4883f0d9c20f51218a1a1492290c50d0a41148e2868522a2070da488150ff8a2e43fa743c1cd1d0d40f628b903c86bb07641ae50cb83d2432a815c369205543561b490d4a1b707ac86d50d386de434a84bc5a3212d07ce0f381f2a0e31c7c838508583aa4212848c36d212110d630f8434a0f30db483c504f83da413a837c34120dd04a60f38128a1070db4841506386c6418a829c03f20a541de28b9076a0830d34820511f808240e2139c34d04e509e61a6827883eb) (ReplayFast.packedGroup 6 0x1b646b78a0309a127fe4ff8c31056a35d2502c5190a2e4a02501c5150a321a34254846507c6341a4ffd045140631bc6ba89ff17ee00ec08f80f9055633524ffca0318de358428a8a0514ae135c4ff8a1494af145c4ff8a12940b27fc4fb4a038e021be493d91190dbd27fe12b8cb889a313444ff8d7519ce0acc94a8c3093ff358428a89ff09a6137452b49ff9ac2145428b8a5309d22952320ca050c82294c2768a548c83135c2708a5689a3358426885150a2e28144ff8c6f0b02424c5fb817f0c8127fe4ff8ce689a3339c6b084d118de27fe1578641a08a30c2268cce70df214540d285170b02424c5fb9045186205fc50089ff09a227f43208a0305f242044fd5297a1b231ba8cfc0b9233d4a5638086f90c461b7c158927b18dd4a4e28b85150a014a469468d34a51f11c4683528d8a2e146c848927917ee0f9c6b7528b877234d2910c6a3244247a28c7d18f0d7d4a262a685dca4ff49fc5fb52878dae13fa941c5190a2e4a0a942c61321914a0e07d842ea5030dbc21a527fa2b62f641138bdc97cf2f9c87e8bdaa4fb118c93a527b8afa3cc293cc5170a3649de2e183b8a4eb145428b86dd09fd46ae38b86c2a33b46748d5527389d219d48749120a4e307441879080a4df1434272862b0a4a49b68748674940b27fc5028a00a0bf1c8482f5159833a45626c7cd8f05560ab46c44d8f9b1e0ad46cd5265a4ce1062931c6dd242149662e18bc0a4971aa426252118b8a17728d9c6690ab135c62e183bc9ad7173c1df416582ca055c0db4d438b1601341c44bbd8b162ef2681c2c9041533ae336921099b300ec669c127188f0064056423d86a608ee623867484030d241a3925883ff08f411d81e103fe080439d4cc78d1a4292661c1bf236531de01980ac98e303cc306841e98d715e43264c5d8b861772627c68d0c95311e3d48828987b1ea41ab4c3788c642a2607c6db0c91301e28384970a0930061a4834706652f260058019014d2f0636e85dc977b01341f783889767184c86143b3980e0d2c1a690c107651efe06780a68767301c5d983b28ed71efc3b54bb78a8a17725d9c1e906960d340fb43b3a4ca0ecc5d985630ac2313a5d9cd030ade31aa1d9d2650766301a5d7c131241a2e96823814a973f170c84147098af21b5c32243ed896e10b21d9c3ed076516e623486d90c910fb62dc8709188e2e946258b9f18ee0ab41f68c0088bb184c07d845d21852e961a48347054e30f463b470986920d1c3848ba505520a8c61e8c3707da33aa5d2c5b919b22e7e1a4834718791c262dc862305560ad41588cc3181e0fb61a583470e110ece1d985b9174a0fb463582ab19a50fb65cf83ed18e12e7e2dc834b069a0aac5cf4ba5989e0aac66343ed87b231721d9c3b307da0d2c1a685b9188e2e7e1028059045a2e922dcc34906960d3414e829b0a8e004c10643ed86920d2c6b8924b19a50ece1d98d031ad60f646a143b3a4de0ecc91f8bae87670ecc91f8bc887670f345d9926d076616e491f8b9e87670f345d983b30c1a0fb25d9d23f176d0fb61a5834d040a081c91f80110a8a2ef41df84b707c62f021d9c3cd06c249c40f2880d0e6e498c1a5834d040a081c91f8049002215145d98bb7077a0fb41d95271a4c60d2c1a685870b16083402c8bb2a4df019c93183a6a4db0d241a685cf01320922935c5b90ed949a6005911aa4cf1ce43de5265873e1c3437d8600a4c70d2c1a685a300ca0832930c5c320f1497e00880a6a4bb00ec89851b1a36206121c2c58b0709496e25b9078a4b31b7419c52578afe3202927c57f249d49563ca92538ea6052a928c6130c89493e235902aa49b0d241a69246a497185414e52498ae6192a923c08d048149162c5804d0715490e23e90c4a3cf03ec0924c998afe11946404c858a7e002c81a47098e120c4a640c039223530f636c83348e131bec1a58709068e491c34b4c07a3ce32041a58347180e30f415182ab190a490c64c4c07a3ce32041a58347248a326415682a7180e3214923c15f062149168f38c8106960d1c88c8c07054a3214921c68d0625490601b81f8a3cf0d241a5829d0536479c29f86150016301c81a8c99056a30f291fc34b069a0164102523d86821a74407523b83d607a4139523988260eac26c9012a34318748d042c38cb20a4417382c28d831a7436052379d663fa415a8f1ea46b027c0de8186a4671cb489551a38172468a8b3c3b522cd48c637a87050bf548be32b813108f5478e26a869b0e2e07048f19198a3df072c05991ef0a5148b632b81310e36071c0a5874d0ea61fac413847b0cf20df42d283a6a45705ec35a84c8a3cb1c5c8f24075817602f4011406f80ea01bc01151d583b24752914c4d30756101c80551af8396102c8d752278cb604cc163522589da061a911c1310cae11e2910c7991025487e1148f08a1bb4374361521ba436487c79082251f25487e119921d845a3bfa90dcdbd1ba2089c6ce5219838205bc26b913fa27e44823cdc16d0382466434e879aa42f0bcc0978659058d097612e8e1704b237ba12ec25d04b63bfa90ace3504ae3c8a909c4d509da299a908c13d090d281626a8a04a1bf1a6c86f520f838e053a906c6570ce92ace09781311565405e85a88191fe20f9c80b4103820603fc0db4a9589d213ac2698a94951b13a427584e31519482e38d918b838e))) (q (ReplayFast.packedGroup 6 0x337c87e8c86986330c42dc83810fae328c3eb838119aa30fa651c5190a3643f46518c5699ab0aac6414ca38556332a5f3c5190a362f9a618c08502be30c2637c215045a2e72618c08501f230c461ac03b023d30c6041927e985b153429f85dc8b77146428d85ba984303e481b4bf7811a09125eec0f908d240a25eac0f920512e3e3468b8e978f089c1168ba28b7302142dc84a7208916e62dc8084971f057c23490cc94ab11948e24085809e1f5c0428c048faf2cf452a87d721b230d23ebcb3d0fae2e3c60c47d793be1f5a5c7cb3d0a36295428b9091079a30825a9c5150a2e4a6a59ec7d70a2a145c28084630fad29563eb808317aa118c8548be1009e08c45ee49ff83c6157493549e5853e0cba3ebd11f0fad277617b896b8296204689383528faf1f5c04185170a362f5461a8c2d21220f4461047d7810649ec86c8bd48777114c9424083810649e404183bb0fae25ac4ee845f1021277652b881092d70eec3eb83e9185920461f38c188faf0eec04187d707ce0f8467c43bb810630d41dd8c750a2e146c1dc853d1e611f5e2338a568777020c02788110fae30d428b851b045a08ac5e68ce9006a056c1dd89678032047a3ebc7d7181a020c3eb85170a360ee429e83e907ce32dc8918caa902349e404147d7844e013a3c5c46325251bc607c811e8713160c86a40b587de0e22041c0b52526020a05ac08308c602d236fc5150a2e11bc850460b8b8a091a2ddc58d0b16164661f90fd18ad147e0e6871f21720d5a268c5150a2e11ac85040b58106308405a845f24ea0f5461a40b5879e3062041c0b5010511de1f780d313b902d605a83d307be34aa20bc74d029d0fc6929878a875b146428d858d0b16322487e8cf08717089c65543818a32146c64d90fd1a4d02d61c08d3108ce02d21c0cd31070202d41c1c04322050e061ea8d6486ff146428d858d0b16324c87e8d1a816b0f3c6804085844e3032041cc2107a630b202bc4ad18e1014628b851b2121013e4f2804f08c2358466a8d0707964a42027c04f1a0e27940288471186101460278d0713ca13440a085150a32495c2548bc70d1a051c673404f93ca4a146ab85150a2e013c21c90a11ac1013e4f28051009e00bc01886df186101464f2855b0ace35bc36c92890c99013e4f292851aae13440a085150a3212a43468ce7009e03b40788c31024a00d46378bc6809f0dcc3d6841712d6347c4f285150a3213440a084a90d1a1f7c9428d5706ce145c28d804f169e259c5b0841f016a0e043058733010601444f292851aae145c28c8b6108ee1344098851b169e071c5c7850b0ece1f5c04280570dca0eb41f9408587e2147c378408389a2145c28c8b610262071c5c786f9034a142c028876710163a1c8408b3c80a3145c28d8083010a27fc5fb404f86e61eb44b58d1f13ca4a146ab804f00a212bc948419b8d7213fa028c41700a20fbc6a3405189a2071c3ef873513ca4a146ab8367171e142c69a92951946078c05a819b083a14cc1c5837f0c160144826437f8a32135c544419b86ce10541bf404f86e61eb420b896b1a3e27949428d5706ce145c28d894f1a8e013c399807f07860eec69a404f93ca4a146ab851b0a322d3423b841509a204c44a781c706ce2e3c285804f07061db42da85910ece066c40587fb0b7612b42db8d61224235bc38b86d716a516ee3508b8f0a1634d425992950a3e328c2dd88108b23145c28d84af25150e260298591071125ae4f285150a3213440a084a90d1a339c28d90fd0736325410e8bc6882f279428a851909a20504254868d19ce4a146ab836703621c1c28b851b16ce2d8c5a8896b082e10541bf8d1f21fa0b6c1728b2c86ff145c28d838106fe1ccc3b6807f075e16d41e08d3493cb145428b8cd51a0e4a3469a83cb1ac2140466a8d07251a34d41e78bf714aa35bc6ba92a313ca30c2951ccd51a0e4a3469a83cb08c6358266acd4725462fdc1e483e119a94a8e28b851b212234d41e28d6113bf117c94949dd8a32145c28d89dd0826277a950c1c70e36448494bd0e90cf14a3e23184fe99ab335469a52878262071c38b91132241412e183904aa50714f4123469180b61a4265cc53f24d113466a38cb91a6a0f1c2684c6f84521b7a5dbc53b176d279615a929689a3134428c851713ca355c1b7843525064a1463749e59ade279493a8d6093cb4a1c6ba8cb91a6a12b421d89e4a50f35bc943928f1ac14a1e28a8517250d4a3e65c8d35095a279421e8439251e30c24f2ccb91a6a06d428a81a50a2e146c5b38b4f1a8e0fbc2058d1f22ae2792268c49f09a14a7e36b929988c24a6294ec57b22454a6e36e85049973145c28d8cb921222fda94cc5150a2e13fa94ac5170a3602642e783c0a1431b6c2814cb99972335693c8d6e99730f9c6838cb908be295a65cc3e91ac11c0636d850489a3145c26885150e021ae42824a0381e2428408c470189a2280c6b78cb914aa1c0265cd29309a131be66a8c31055a35d252bc5170a360eec1dc80090a7a446a52ad28d079a34d205bc6e50a4d02d605a80b70e65290641186789407145c28d92791a6a280c52a83ab1481280e36e84d08e03117c68346dfa23231ba320c581212513466b085150a2e190438086f909a231bc501915b0dbd280e2688c6f1ac21b642c08d6f21260fa45fb49ffa12234d2268cd6113fe) (q (ReplayFast.packedGroup 6 0x2e3c2348c7519d20a8c5ea8cd6886b19041d68477086a31d223bc64108ee11ec94f8c6888f7145c93083cb18b511de5e3822b044e329c0028145076110d61138cbe8763089c1548ca4875b17442d2870b07031be42fd41e38e3648620b8cca70466089c5d69241189903be9208ba2800b169400280830fae02145ed8c3f007603bc64d82ab0562320c6108c8681df06c43838b8f190e0b6c15187e4800b10d40f18c9b000a181407786710c96160461f82af190e0e0463740ef828611dc00281e3193610d41d68c910a32145c0778b65082a2da2077c1b10e0e1a3464382db05c6129c51740058286001464485a502e215841b987ad0fbe03bc1d68c91083e10d43da874b0a2a145c23b811909be0ec42818c9288ef078c64d84350282433434682fb190d0ec60a18005191216940b8856106e61eb43ef80ef075a324420f81e31936137c36d8c9283c7050c0028c890b4a05c42b083730f5a1f7c1d68c9101de181c20f82b5076230fc0f18c8d095a324c36e83cd192d0ec60028c89086a0ec20f1c14300d2001464485a502e215841b987ad06c6012c28b851b252a31f40f189ff0eda325c2da857d0782002481a43b18a2a145c28d84ff0762324a21ac4351926118464d8477192e0ad48ad8c3e88ef0eb46488143000a32242d281710ac20dcc3d684351926118464d860708ee0f34646447780d20d8c025929524f231f44ff8c96886b001464485170a360ec61e58c8d24f2424464b83e917b50016002845f1926323c1e28c8d00a22f6c93c83e1192d00161d68c9101de050c03485170a3610d464c8b9d191e009c52b8c8d07de00145a7855d095a325c93a8c92800b01341b1804b0a32145c28d83ef129e2d345a78d43082a1f0439b80050762203221ac3ad1922050c03483630096146c64d855f0c0e323c52b8c8d07de253c1d08b9d086a350c2da876a886b009c034804d075a3244303855f01de050c1b1804b0a2e146c4a78d43169e1f0439b8005101a01fc1d883c119190eb628c851706de10d46418477250a0eb223bc5190a2e0dbc21a8c8308a60eb61568c9a81df146428b80f101de32449408c8282e300bc01887d7187d051602c82c91a06151c14e808185921c3c0da8080828710dc0a1814502e20abc23b8cdd07020eb223bc437250a111c2208d53198e33921d6c22d17610e0628a85190d1a059c2544171828a050c0b882b51a1905c60a281430212146428b844b21c20dbc21a8170828b050c0a28381075a314c2258c7a875b10dc08485190a2e11dc22583ad21c111de21b85190a2e33f41d6c42f190a43221c0c145086e4a148de8c64828b050c220843d0886314c6868d012482331c0a2437f8b02313a0a2cbb1046a33720a1c143086e14fc864857f25260dfa0a1c437190210dc03485190a2e050c0a2902b070249a4217438187022efc22184d117a10e0621b8a57036a06941168bd918b63194071847718c105160a28381087a31941168bbe870331a41168bc286ff0dfc6b484431aa50dfe224843d1ab905161b484370a32145c21a9285028a1124106cc7b02e30aa466d414598d235a41558cd0828710dc86a410b8a32146c2c84069821601a41198bb48217146428d8cad21fa31fa034c39b195a01a4920822718ad0206191827480d30e6c0858c5719160e0403485470b4a02040858c57056a0e02040c08505560ac40408ca30592193a085c0690a764502034c5a50d2201a404081451946042c62b87d724820acc1c0410b80d202040a28ca30d22322c2d281430562020c0428bdd070101a63488c8b00b206c4383828f00d20b6410540698d22322c8b280690216315c92082ad0701042e15480698e1606d42d2902d1a2a30c494a8d23078e3442025c5a50b0e16342c5804b176a1a4403487d7010a16ec0b8808102160aac6518b8f070105c62d285870b1a162c0258bb50d2201a404281451946345c6658469070105163488cf080d316342c5804b176a161c64581430b764504920853f07020acc1568ca300d202020a1c2a9055e02046738ca28217169415182a51a0d01a638581b519160b2414f829d00260c8c816820c8097162c2c685a51a36347c1c0804b01061f5c0428be70b76057c01d82ab0de20202025c58b0b1a347c1c08b8b075a00a429785330a2a145c22582ad06e61eb43da87b10fbe1d2c40b8081140a335402580f10232107c2d386390d721384282837e809716342c58d1f07020ab40408a0519aa2e2c1d680290a5e112c1b987ad0fbe14cc085841f028a162c2c68b8b075a347c1c0844b056a16ec085804b1706050c28585890a6600a429783730f5a1f7c1568081140a335420e847b0fe21d9c29a853702e201a439940818a32146c66f404b805214bc1b987ad0b16163429a853700961ccc04081f317cd347e11691bd0b751f963f28c829a37162c2c6823519452e2e2c5858d072e2e2c6518d17070211942bf8ccb055e43542dd4ccb8b1616342d280830fae02145f385bb05462f546654d178b4a0ac41598d0697172e2c1cb858b0b1a346c1c084650d1a15fc325861519960aa468b4d1b856a345e84f85ba97171694042846721512e0e28c851b171643f45c14d078fae16ea678cc8b19cf01646814cdf999643f46414cd58a32146c64890fd1a2d2f765ee8be6976b146428d8bb521fa2e72651c5190a36) (ReplayFast.packedGroup 6 0x2e0e2f486f70e0a449c88786970946124416f849d02461424870910d222244a45c1810f09da4a1c56c5127a1c244343169111021e449c89491d5220a44b676982271cfd44a64da82831549449e0dd871509da447e8e191aaa223264c1418a06a21f26dc1418aa6a21b2674877c28314b1407e80f82271e8543864dc82831551437638d862d21b9321e03d8c86a1bb13b486e8808990b32148c450df9cfe095c6f24bc7821e2f1a86ac6dd23a92efe09787511046053c1198bbea193101c65350b9838e14a44008759021e320c5d1819501a206021a1c343244142968778526a11b1bdc382908b86161a5a757cefb049a37f26bad08b224134560b68eae8b13162468a908d1e9116462c88f431cea0ab478a4ccb9aea332a850c62d1de31c543a787531036209c35ec6bd0dd219d2703cef11bde092c7034ef184ae09347785099849a37c2846c2ad056a3c5a82fc62d15e141763198f6ca09b044c822c6331ce140de38b84e5224140c627185229f9b41740a7482b832a20aa7e4c57d0ae2375e6eb8233044e367a79ac30718413c4e26584c502ee430a6ebcf3f044a375a77cd1270a653afe40d88209a2b162473d458d8b1a3452757c1bb2252052a754c4eb225939c6749824b1cfd398e27c84ca9c4f043c0c44dfb8cb20bcc33c4de389de1b0a6e8c4e915c136ce087816d1b4b473c0a54811838a043c40881509b4304040db483f907e1e826cac14f208e19d26c7c10f1aa5036681880d89aeb07bc6c78d930552372a0c6ccab0995062e3ab87f313fd06260c4818d031505460a8818f029935be08b90f09ac306540c24d578f22193a6a9c4ed1012422c0c54271a1fa42641384d47849e3bc210bc231042e3b9a6a1c78d244d34d601d8c8e9a4701841054d1f9a3e374410d8daa9a3f08cc10c8f6099bf08bc10b8d9499a3334466f4d1b8bae2e7268bc2ad1ccd345679a8e71055a3c4a688c08f0151341e0198c8e99fb05ec1974cf180ca0822673cd9504363682672c68d06310b3e03082ce99bf3be41268dfa8f1f1e1c3c74c858186321266dcda319ab093c6cb4cd184b6093c6f44ccb9b1e369265fcf41049e3bd265cc1c5191532ce0918e7e995b044c94343f1994a044c1f84c8d835232341384cab82f60cea150c3250541329e0e38659025e1c6c29488030ea21e44411864f02960ab433a4ca5822618cc15e4ca38e2a18b433a4c9b8c0606da64bc71b038e14a264ac00724bd324e2038c2099230ab476d42cf859e082a647c08b0159323619480952311322e1a98a410f4530860e28c2099131c34385829f053a0c9407e81b6990f03047b34c85811a09c2641d1130a5131fe19882a098fb398c6f182ad1c4d31d632c867498df073461040f781ee047a627c1af01c130c674390730f55308638f914b0f552f9e0f980e497bb07548404bdb8d4642325eccae10c5a2b7a5e6c2331b652f1e0898a62977f196433c4bb5a1d214a25d6c0bf04e12e9e098918a823b144408e4ba3838e4442134c27d04d12e8638a926e973b135486f4b8f881647ba5c5c1c124492e0e27991d6905b48fc416474b85061d2a281c1c10a0505c626b817096d315848874b4f8692417a59ec0b9234927fe0b9917e83ef079c0fb45258a1a14924a7c71b1049226e3979080913311549214809838246621b0c36110111eae38f87aa8fe3042459e47e5818241d2002c00519291f060ce81a901cd1d9e140827b11b11d2e13d88588e1f00fc8984701a436088c1188da08d2312dc1df45938b261654388464f8cb20b122f5c08d011240b22ddc52723da0fd22dcc7050dfe1884876405f80be06da2d3c22f046a487a2c8c59105520ad47e645919d920aac755458d8b1a0aac1548ebe8b1b3aa415a8fc88b1316247e982b51d5d162615582a91da5161e1d98213041e2e822aed0c7041604d48864537a3420a8229ac51b018206da299c1c5029514be0f4836b0b464222281c4d72241136e44c889b0ab11346286851116e512b620984db1d9511ee14882ba88ef17ac2ac4435811a091a1ddc72b24e10ec60eb80e6875b01ac4d7438b82d606a48a7417182de04620a1c1c1030904660e0818681df1c6c9064081997210ba034c2b5055a3122015c02b00d2427c9208bb1046632aa034c02b036a06940348119028602040778c9908ca038c5e383b117b231845cd80d3134503be1c58c52810300ac0408c53044e08b40778bb0810300ac0348119000a014464c8465238a05c404083ad0776316c1e38c60877708b41548ba6875b31d41168bcc823316940428b8f02e103be64c8caa80d308ac11a8c5319322e6a015c069046208d4077806904560eec1d685610b4a2f64041802b028603c41b987b50e960ec417d81188763145428b8701086901a62d28171171e02140a1802f0ac20dcc3da874b077603c434680690632050408c8167075a429423b4069800a05c43468081214a16945c78085005e15840a183730f6a1d2c3d683bb01e20eb423d8309237a0ec4002806906c6012c0da81a50a2e146c5ec8c49188a31a411981e50c1a0f4c5cd876d18b601642da80e70782002403e447b8d1a42942d28b8f010a0c540a08167023211de5e391bd086b2f640bf8c6881031854164829f053a004c04043bb877610d41198bbf2482089c6324435877632ca1d6c5a5075a190421a80850b72)))) (q (q (ReplayFast.packedGroup 6 0x42041848207077636d25ecc63317b136d629e85b1094a2a94894911500f615e42be8ee715de417c6da521f8e3618b490f4c899912445290fc5212433200c4008823103619d437490bca25b0a0c4d74c898af615c437b883f03a2420429d815f191201ec83fc3a7092641fa644c57d0af2147441f86f703a2420418485e70bd214fc6448591162310348f74a2ba4be3daa41fd115225a2c4441f85e90bb609ec515512d962220fc50c8fc98bb6445277dc0a324313bae20884cc9d7f02441224b11962220fc2f491150bb62e0e5c1827b050e2c1a5c1caa905022b32588cebf09462e0c75f8b11107e17a437b8bdd2466331c0ea853b0b62445424b85db214209ec5798ae1024618cc0898e8904363b4a75fcb11107e179c2d891150bb63f2413d8af1080e2b5a708c4cd034e121a588c5b1162132ce12c921e962320fc6598497162132ce41f85e90bfa176c5548b110bd217f42ed857d0af2128c5938b190246044c0f886331cfd2c462f385e90bfa176c5879257164920fe775827b107e3bac2f48a1d107e17a45c18cb32466133c775853d0dee2f7466382df1c2216942fa85af0aee28a43168b112259384637b8b8317ba0b7c41f8cb30bfa17442f484a3091a125c5148a2314421c5475f483f8b6220fa588c2591df520fe775827b1966128c5c18cb3162220fc7754aff960a18ac57e483f8bfa174491984cf0bd23bc424b926b0c5620fc2468afe907f1c540e2883f1b712bfe57f83071c2149ae1438afca4d318b431b8b16962332cc25185b11621487e7c2824b1e8144b638a921f0cf52c465c18cb30bfa15f42e886f717ba48cc77585e9198e123424b8b1104f644b458b4b1185be133c13d87150c5a1b0c41a87891046483433d8b11044e329250fc407143d32ce6598eeb0bd249a4513c27b144d49a62d88cb31dd609ec2f385e924ae287a8e1c48921f936e6182833e99673bac6dc91c304f616bc2fe85790afa17a40f8849d162a044c31b8cb2a4af101c7e451c384f61c5c2d785fd0ba2179c2f492690c6e470c203849d1611470e2d78fc89b733bac6dc827b0bd2495a6dcceeb04f636e27a5d1c30d811af6411881b0d7936e677585e91aa7179c2eb81c71b722c342038d5314f93bee7a5824f17ee3bea713c0a31c4d495e59187150c5a473c53d46bd8c5a1af250ec28704f62872778c28704f62c12775ceeb1de217a493592570946494a935c4a3142d495e77584a30dee2e0c5ee8eeb2466331c77885b1222a125c2be8adf225b048c089863722593f262fe857d0bd214ec7b591651f9103865fb824501220382929cacb05022a9a893caa505022b226d8c227041e36c2775d1150af615f42d885e70bd214ec775912724163daa921c067231548fe17c82ff1419450693685209b7318b46dc4ef1a22a15ec2be85b10e2a17a429d91271de2123424b9141211a0c1c0e28ee705022a8c55081310cae18ac6ca5141970616c488a85d10af215f429d85e90af6449c778848d2466133c24b91410e2a28345628ac31dce0c1c32b862b0cea209c3a99242a2831c5437b8bdd05be18b43618835104619ec11391409d7f18ac6f18ebf24193bc62f385e91de242349058f3505022a92905c28124bd42361408a069dd7179c2f4853b0b6244542be857b224e3bac5648ac11ee3101c7b54eeb8a7617a42d891150af6449c2be85791de2179c775920b141e285c2039257093a18dc5084eeb954a2bbc846849d156a2b740fe86371dd6089c7b8520b8ba2179c38b920b080e2b5424e92690c6e2b3a905c53b0bd216c42bd91270afa3dae9298f6a9de33bc488ac5b10bf9407e8f286e924e53bc638a85e70bd2177c2bc85710afa3bc45068ac915822a7418384e9038e02e420385210b763f2480f88030ffe0df4033862b177e1f3c9058ac3155a2cf40988ac7158a108c6754f6b9e7e083c7b54db98e2a49a26dac0e51b6a2fdc1328db8a143459488a4ef18afa15c42bc85e71de2283c91f8a149de317442bc85710afa15ec5c186f717ba14ec2f4912705be1c542f38ef12482019c31690a124d313a40e3911ea14342840a8810f14d1497e54f84071549495e2be85710af2407a929c22704363b8a920c3a7091241fa778c2df1dce49043158ef12487044c0a8524195ba2b3c91fc4070c5a407a773c233043208947734db7849636da6f1c7150c56378a8dec0a3022246f2708c62b0e2a487c9064cd19c2233424e7c407139d308617b8c20a44b281c1428a0ca4432b241428aa4a43f3afc36149c19382101c4e351ef935a101c4da51d78376043c5d2cba50ce9473e051810f237938a61918242905713ac4154e059c52093c70251bd8bae13d48d2c18910761b0a8ccc71b0a51462638a923c995b2b7c55f84e71959322614f8c890032004c0664f49a226148a641c0d11e9120ae08782ff0e3620ac6414b838bd22e0c8c2d17f137f4614143827b137d46164d58281134945fe144828d05062a728a7c13d05b93d26087880909da200c40087510eb205240ca8142970716c45c185fc9cf7089473d4cad82da46140a14b83970614ec2f485b10af6449c2ed857d0af23d24144827b132a272c4e482fb0946124424e89c7138a270c2748cac9aa7043c0518d529e930a240f8827b139618b47a4914184363baa5c1c5b10bb615f42bc85d11705449e8b28cf1074d) (q (ReplayFast.packedGroup 6 0x149c3ff87cf167a468c50983a909f6495a50cc13d1432179c5078a15142e1bdc1d68bdd05be13a4203921e827b1bdc1d68bdd05be17a409e8aa715de0d142f3850d038e2b5405c8cad156e04bc5c78af3066229ac6d98abe971f04f437b83ad17ba0b7c5c78aee995b17a409e8aa70bce2b5405c8aef038e14342f283450dee0eb40ea8bdd05be1c146ab833114d62afc087816d1e8a12246568ae69e8b2afc0b68aef038e1434553834515be3d1427386e1252642843ab87970e7a0c7c09591ea9aaf04f437b83ad17ba2bbc16f8af3171f29ac3b1c717021e4a2a09ec6f7075a2f7416f85e9027a2a942f3834515a6144c05c8b8f156a04bc82f833114d22af40dd816d0522355c3b1505f8dee2f7416f8af10e2a2ad432c812f20be475c5344c89835e03a25c7c5e9027a2a942f38ad30172144c41f88ef11da43b41a285e50bc61bdc1d68bdd05be07548a190a114c22af45c78a690376043c0b68c8909122b94656c1311b49322641f88ef11da43b41d681d50bd2178c8a185e50dee42845308abd14d205b45ee81f5154a179c56980b90a260d1416f870515ba048c3198c8324021b6416e85fd0256169439e881f0ced320e73f820f1d112e3e09e883f11de23b487683ad03aa17a42f191430bca4284588ca61067504f61d6813d0dee1e1618a8bdc827b1bdc1d68bdd05be1e1409e4ad7835e039a3c2c3f50f09298637f8705052a26ce94882dc8f0b179c2038a6087eb1c6c942413d875a071c8cc88010eb21e1437b83ad17ba0b7c0ea85e50bce178c0e391990ffe1f3c38d85e9107e177c3828a5914c2290405c83f514ca0df409e8ceb22821f9e85082dc8f0b1bdc5ee82df09d63d221d6c5e9075a2c444d98ad70fce1e1211dc30513e618b411d47e78bd20eb44d9923f0bd21f9c56bd225132526ce6448aca8f0b26ac2f387851e691f9e2f48b111366179c3f349b394be0a1452c47e78e361f9a1d6c5e9221e17a489483ad19061bdc840819f033a06e438d883f0dfe177c38289b31326222444585e30bce17948768a0f08162e3c2948ad707521ffc173879714120b641479141052a1334505906f14252b5e2f38a0f081617a450380b10bca178c37b908113ee067c0ce81b90e36143441f86ff0bbe1c145c78529195a0ea43ff8a190662282c0b6831d14120b648e591410d46444a4d9c6f72102067438d883f05fe178c2f28ad7133a36d408789b324fd2b5e37b9081037206742f285e70bc60bfc0cf871b107e1bfc2ef8705195a2b5c3f3833114c229742058b8f2332329c1d487ff14b61e5c16c828f228241bc2668a6695af29b456b840b217132b638d86ff0bbe1ae494a8a6108162e3c90f83a9099e063490949b3899e135c4d94c83990632b2943c28311a13bae14188ce995b17a48884c838bd2443438d92868fcf1e1485c43ad8dee0eb484081b90fce26dc50b8adf15de29ac2f384e702222b542058523195a2004198875915e6320c0c447e78bd244a437b83ad2102067438d86ff0bbe4a6c4c98a1113ee179c08b84e70c66439c8788a0f100605bc5c787e714260ea4775844ca537048c5e382ff0bce1e14759512da25a2a821d6c5e92222443c89485e7221a0b7c3c2810f03821c6c8cc8ba310060eb44118633046619da94ac71525290c7614888030ffe1e443cb82c304ca0c7294ac1c1203d4a4e0b6909ca523069c197528d82222e92945c4ed24fd4a1e16f928497ef17245fb50e9a1d219da942c10f09d649fe0dd9121100620043a887591ac335840a5501f89da18b480f4f49838e043c0c281951e9148f691e882f8d3a20bc35f48138fea204a93ac16b09993d160e3810f1c0a139c87381951e8926ce83b89b288ef17bc23b527385e649aa938c7150c5619d2937c00f003a02b2936c6331bcb045c04f8de492d707144b546e390461b8c311920ca4d7044c3198ba491ab0dbc1b588e719d623524b5c10f12d5497e2138620a4af109c26252218c4618828c5d23f18dd45fe46c88db0ab145060f6836f0c3e1562889c4cd142523ce444888b0ab123c647888f30ab1437646e88df0ab141fe47688ef0ab13f2647088e30ab11b8e32d81330dfe1c143f787910dc5290632b8131038e14a48c5880304662902702c1c70222444c87346e388f24774208828f0c4119ee309864a8cef19ec37186769b6b216c42c85588e031c04117921a95ff2bfc5834cbf84f649aa659c281154132264db8285154d2c4691089b4937f32cc65f45218e2e14824dec69d0c561afa41fc9bd107e179c2f4917f0ce626fa4e0c71b0c66138c8a047858a3a2c42339c53b0b62445403d84930af63d9c1d380bd07290ae61488659057219cc3c281951f9119ce15c87850f0e1e5c410831f0dc219ca4decc8904f6322441f82891b6a20fc37b81d1210214fc18489c106620a742f4853d0486176c64489bb137a0a444cf80ab014638124e0c9c1191220fc2f4828904f612946da89c69f931e34327452189d214824e0cc89107e0eec2f489c11b6a2726144827b139136d62d8853b222a01ec2bd907e9383322441f827b051216c428e85e70bd214ec0f88fc906ea36d44e589c10bae43744cf4fc9877619247e4524180f603927e4c5b10a3a179c2f48509151a3f2492b8b0e9f9318b42eb8f4722b640926dac07b248132267e48c890bd214ec41f86f703a2) (ReplayFast.packedGroup 6 0x139489088011036200c3c481130c6e46ac12c82bc827b18543268559004231fa08ec11d094e04f408e84a3029a127456e414d8bd217940c7813d0dee0474251912703aa42842d985fd17ba456c77382df0616285408985e9154a2ad40fe812f023a0534248874d1a862b9209ec11d093a04742d9818f0bfa17942f385e9027a42345078a0d03aa456c8508f70827b04742d9818f0bfa17442f285e30bd220fc37b8705038e04f45ee869714260994311863b17061c5c272911e827b063c16f813d023a16cc2fe915b0bd2179c08e85b30bca081c18e83ad058e124423c42c78eaa0b1a273c4e7244d1d560e3811302961d343c68f6b0eaa1e3e0fe92268eab101c55742c79562196c0fe8ee7058e139e8fa920e88f33dc456843ad823a1244559431d8a3a28aa09ec11d0b6617942f185e9107e1bdc382813d17ba1a5c09d861504c904f62f4811d06160b7c2f38491027a04c450981c7178e052c3a78759075a0a0418e8ac109ce101c7a443ad953a296438f896a84cb09948bf418f823a17a40c784a32251063e2f49111023a1e3c0c7849d2259063e2f4818f075a047437b87050b6611e434b863b221a4384172876288f317a40c7812f038e0b7c089814b0e9a1e343f582df075a15542a9811d0bd220fc34684910eaa196c8ee881108f11e3e2f483ad230a179408e86f70e0a0c2c09d86150b661a5a23dcdaf044a3b8a09ecac505022a8a08ec13d093e0472226c1bf06a50d0e36b85dc831f2a6414189a6823b0474252813c823b04740c785e924a5099613285590ece233a132c28111a1063e08e85e9224e04740c785e905fa099418eca590502297a132c6330e36045c87388030f12208c33b82270579063e2f48a12823b17942f3813d0bd220fc37b81d121020c2410381f5031e2bbc56a8aa703a2420405c834514d60c2455b8adf05be070408b826506622afc0b68291023a124c573426595be2bcc32486370639063e09e8265107e074437b908103ea17a42f28309040e0c2416f834314d2296452d871b03fa19643198675103e1e3416182c714ba063c1988ba114d90d0e18482df0c66045c1a18331089a2a9455a8abd03fa11ec3c782c2889b18cc38d90e71ade200c0b6882318ea2aaa1a1c1170c66192418ec15f1905099656e85e91542074437b908106122ac40fe85e7159e02e441f85e50bc63f2416f8a6303822ac432c85e915420d1438d850d0dfe177c382901f15c20cc455d816d06860a44161831d023a2b6c3c6912115b2207c26784290cea419c910413d827a125c13285e9089a4234506444d827a099450b844d13652b1e38a862b247911361ae9233198e27dc5088123022e18cc22649b384ca27dc09e81d91422179c5078a170dee264c09181170c6614b460784091d91099609e84970bd20994929826515be29ac08881bb027a179c56a85e90246443c91984cf181e113431b8af3066213e455f8aed03164a4a226c1d90bd2179441f844c91df0e940724265827a125c13248e7821e1d82409c51313fe1a8c409476183761d841a94265827a099491f8bc711ce297c531871d038a18cc5d7848d14c9239e0918265247e239c09e85e9230a06ec5e39233099e13e447789b30e3a1fa24d9c5e30bce0ee45608ac70c660eac6078ec691df2b0c56d871d02de46c41a948e784ca0cf241dc4f10fd307144b58353032a1e9c3af909c8fab04440e284f3067e1d863d187a70ea21d7c6b043ad907e178c2f28db50bd24a1c1d6426584ca125c09e475593620a0c5514411830a20ec85e4265827a10445e381230bd2178c19882430bca076441f81f50eaa09948868a63214218cc641426583ea2f1c1ae82df0376099491984cf0dba17f42d2848d074a039404d81890eb61d44411814b0cee04c43198ad884cb44b4055863304c91d5660791d484cb3a4c73f875504ca3a248b282251b251d566f289a4882304f40ec85e50bd220fc0918bc70c922f64208844da14207d46414425825e19645d24411827a0cec5ec8649178e0d7416f85e90dfe1c1418a910d225a43840dd871509e62ebc47383ad052a1884208844d0fd21d843aa8d60875b17942f185e9107e36d477590ec827b04f41d68a17142a28342f38a0f080e462a1d6c13d0bd2494c09e83ad0bd220fc5c7842515922a943ea8a68896b0eac0b986a320de204425a47d591da23bc87683050e3a1f52408c411051e16e23eac5e715a6071408783530f4e1d7c3ea8811136605ac0b78aeb15c713ec83b49b3830a06041ef83d3234520460e283530f4e1d7c0878add12d620448fe81950262019c575909d03022b9421484cf0136456481e48e786de0dac67588e68f57424c81a803701c9109609e923f084a1eac79a85e70bd2482a3d5caad0bce329c2038ac0884b04f491f871b171e20fc6568d5706661eac3d187ef186217942f385e3084a324c86e483d8e1a1bfc385870521da20f40f581ed1365109637f87050c7a0a543108411084e10949118ae309ae29926abc5e90e3604f491f8cad075a2f1c0e387ab0f461e9c3a8875f029605440ca806701ca026c0c0828114b132ce2758c30995b4a1452f4b8f827a0cf209dc2d905ae04ec1044a1989122992509ccb3158504f62f4883f0dfe04f450388891116285c50a85e721da1c6c5078a19066227dc50581c102da35bc50884eb080e))) (q (q (ReplayFast.packedGroup 6 0x7340e081c713f526ce0cf8c4e934f067c644499f946a06ec540496b826225aa410c5c70779022e319811721bd02260458089036d1b8e0b3908081c317a4070413d8e1a1c2c56c8ebf20b1038609e849301c2047409e918503a2129441f86f721020c2416f89c904f60a2442f885d1042271c4e290ed0e361b8c401849f1386439c4cf4941800e0024066410182020c9414d48339b6e368a127c5c90489038609e807b190e073c08e883f0e1a1bfc38587050bd217942f1924101c2424c85080e9017a127c419905103e2336c10c8ee9049e3b5a41dc29123b920ce2fe91c510570e9c249839484b702540db413d827a096c2f4811d107e1bdc2f285e3143a07545ee882b107648cc8509143062a25044d390ed14c20cec4dd84f9091a09ec4fc8a21143628945118657022e20ca4d3c27b1119250613d888e907704742f4813d04b6287441f8a2703ea20ec1988ad9143a179c4a081d50bca1c3437f870b0e0a42844df90511ed5250613d8a1e90771bdc12d811d027a17a450e8bdd062a178c2f2811d143a07548509143023a20fc19d8a6104f622344478558905709ec514480b833a47023f3c5c7210504f608e827b02791d862f185dc896b251c203893a83170064090418183d607b44a08cfd1245053638e8305107504f612d85e9023a20fc37f85e70bc6053409e890f121a2c34876818b066229f457c81bb021e05b405181810eae1d643cb87f310021d8458b863d096a2c7c27d882a8ec306ec27889ff163e0adc59184f924650ade2038522831704f42f48a7d027a17a4593811d0146062c15b849716450ade0dd87e6831704f42f48b27023a20fc2eb85e30bba2af209ec25b029a1bdc5ee81d50bc617a408e883f027a48cc8a184cf198e0adc19889bb09f2048c3d5818b209a29d20c5c5e7023a1d845848b1315ea062c7134761823a044482242b784b6053409e92330bd2178c2f285e7023a20fc37f849703aa450c28385dd067632ac3d5832f19a245044d3414d8bce096c2f4811d029a0adc5868b050ec22c8c91989bb099e13e458b8a7d163e044405183ab03121d5c3f987b90dc20bdc41d47618bce2c342038c20856f053412d85e9056e1d8440589b3137629ea4d9c305038a1c741a987a30f12178c2f3811d14e629ec53a81d72466450c27c83b914f20eac0898ca50246092c746480b8ec20adc18285e7192629ca3b0ca71056f047441f81bb056e1c7418283530f4e1d7c40587611376242448589b321d926ee27e92329367178c2f386ff1c4e133c26f8b1d1057109c87f8a7e8ec31c7418281bb06a61e9c3af882b2466133c27c876102222c4c051913c90570c1438e883b1629202e1828cb2856f06ec2f3811d15f6028c4058b032466133c27e84f915fa2c04088816f0756060c3ab87f30f721b8437482ff0c660ada405c0a30bce2bec0dd8407105505362f4811d029a3bc23f3c5e7161a101c6c747d5833e2b5a0a6c5e91706178c41f85dd029a17a43ea8a71038a0c146dc87a310461f9c24b8a7a8fcf17a42fe85a524d219da3eac14d0bd229c418284e9186105362f4811d029a1f545c18497197e1c5450947d5837604745818b251b721e9c3af84f51c4d1f2e18287d4829b17a42f3814d161e2c1c1828c92829b1c6c0dd85e7023a20fc37f84ed2242200440587cb10361ea40a68db9160223f447f8afb21da101c2eb80a307d626cc57083a9084e49d212dc25b0bd21f9c08e8289132926ce5838aff15fa044427991a48fcf17a48c285e90fce272408e47e78fce04f408e85e9066202ac56c883f03ea435466847e7823a09ec3f34821851226ea3f3c13d0bd2047424b89c3022617a408e8aab138510462868bdb0a050fc634d84e102de104215bc10f037619d45d28827104206543af87870302095c15e413d827a096e13d811c829b13b438d81e304b647da09ec5e9027a179c585814d14f6043c08e82ff037620fc48585e50bc624242ac86ff0e0a0cc40fa8ad915ee07c40b683f10c7a028c0c0875b0eae1e243cb87f3056e12d4147925f16390fc658a81230c66399c738824f0db239f209ec5e91366179c17f8a73027a4324537413d829a17a44d985e714e60bfc41f85e50bc61c6c08e8705133e0cc40fa8ad9027a101c520848914ed04f60f881d505fe22ac0e38a75024618cc08983f11ce204ac09e87e6945728ac7334a7f877a1312515c24f1cf926ce17f83f4829b17a40a68a7b0bd2053408e8d5314fd053637b814d17ba0b7c2f4811d107e0cec4d981bb145526ce4d98b2494571c6c23c8adb252a244c48890ed021e49fc26784d714562c820a6c2ff0bd22b7c0a64ae189da35d45c54adf95be267c08e4adf83762b7c59287150c5a043c5d7848916352b7e0dd811d0e36407c14489ca829b17a408e89c30512271c0a689ca933f0a244cf49c38512270a555c649024617a408e883f03ea18cc5558e71240a437a56dcb190e36407a23cc71b08f12af62f48b27162e49a43248abc95b317241214abd8246044c76a4abb85fe49aa557c1f1057926ce38a89b29557048c3248e7f04b23b52515c4272455284e31591bc936718b48e749a7a106133212ec25d2429204621a90848eab09641258e9088f338140ca811121e10eb644982f312290c768cc8657252d0b1e267847284cb0c54840418fa1a20e9a0a6c1c70e2e) (ReplayFast.packedGroup 6 0x143c288850d16c212345b3445988b2434a024c5130a22012402d83871a41349621f8d3a987330e4222843f07b20f6c1e18d249873156c1ed83d707b20f0c61c8d251a770dcc8728c789a4b14f4685857117ea357c699925b1aa9342e6b18bf91a6e496c6ac4c798a1e14443038418987300c461c85710aee31ca61cc03118da15f41ec8d6c97fb00cc83c83f9011e12f482b81b6979f00ec590c2b5182d04d63038b890a86150428785110842106407680f1086e305c01d8023014e048409a81590a6915be7468c390a1e14445908d0b005e0f6c1eb83d907862ff46b38d771a76170c92d8d5b01e2110420d87390f620dcc2b790d918f12c861cf83a1179e35cc7468c391642356c69287bd0e723a6c21b8389045a31e2590cb210a7a15ec6bb83e107ba0f1c5fe8d6724b634ea590cea717fa00fc5904ea787c20f241ef8d771a76359c2e184570d22002488d4ea18b861a421c2c5130a220e1274fd0e51d37143c28880f10835349628883a1072e2f3c9228d249d2301341c34e8d9d1a3a4469d4e8d9d1a342c1e383c51d353a4674f8e9117f93a7e7468d0b07c20f7c74dcd77253a359a748c08f1d213a6623383829d233a34685804301593a361ed83c317fa497469d463f89f2475231dc63b0c7e11da63bc34b0cc61c42341c1c300d6412a1d8c3b10d0617ac63b4d6b813235aa744c5af0b56156273ec72d0bce14b40d08402907f20fc8174e719d5e095c1258e129cdf153c2a085dc9caf395c15a82ab1d4d398e19591f89caf39bc1568f109c2317a48208e1104e50a768d0829c9c9f393c4b986331321393e31b862d12e1326e64d904081870044061820b2081186e30d86170e2138d66b8903b018640b2702c72f1c0a445a708c0c3048d38162f4835d0a2a1cbc1a385ad0b6247542ff86dd24c609cc81680c704160b443888df38b8217726f6cebd05523f1a6f2c599041536e6308860f0e21193632384990c99303e3458c0e9b6f06f404e81869b6b1aac1974db380d6127c526465f8e4e41821aac1c905160d52135c0b904d5197632f865d0ab136c6186916a9b5f179c6d3c72d0c01368e09886570e3a0d5c3d187510fde208c2999223088619d26d0c72b17b9363e1c692069aeb0c148384d619bb60ab46f64d179a2e3bba652c01b077d324e39785e7018240bc2ff8c5d0f850ec605f83b0843f324c652822b043e3b622cfc59f0e21016691d802321f6016413b4d57841e088c7b04169826e05a25d7cbaf1f3e3eec2258ea099273e4c6498efe9aa71c648c789f29a87172c1dc4cf18dfe1bcc2fd4ce78b5a16c48444adf839a2b7a66dc5af0b564222292c4cf0a4932e616e82d7026e0c62015c02b009d32ce3938600971f33445c745658ba2159248fc71b123d32b63548e62994f168c6784ca59eb208447844c93842a3d42645cff917b32f641ec83e1078e38ea644cc8919160f641f08e2c991738c41f38fd899133f9c7ee83db1c69320e1e38fd698eb0f941eb8e30989f0e942fe42698172028c1344c4787ae0f147cc4b8f9e162c747be82511c45095612a8b8f1cae09447a04ab1956207f45504bd997b20f241ed8ff297b3390c1e18e4e97433dac5d04afd95fa2f62618c059160d30861e58e4897b737d41e18df297b3408c2208ed295fb10fc2258afd042a3b3257ec43f089639da421cafd10863eda5dac3df07ca3e6a5d7cbaf1d46111474c4baf8892111c7d24ba19e0e3ec410a8f56971f09547c24b8b9e2635c400c90c321fd2e0e0eb8568964f0444592c3ab161b104c761459d8b3a081a57ccb0d15f12c8e22b83889643114488d4b1f9b7a3e4c1108f5084ab0954129916c84ab37d412a8ef4963b3c2c1298f7c963343fc6b84b0f8e1a1c2c08190c28e77014c39d4b0d9dce36c467342f186060bc45564b0b8452369a584c0bf21412c1e2ce8208960b00ec22c91e695f32c0c6e28af91b312c0e58190bb1db12c0e11682131eb12c066e2822b1b312bf657e8fb695ff3a6c75083cb1d312bf6221844b1f392bee0058c4695f308b410a8da694e33d446de82131dfd187e7d982531ef1093e136824e8acf187c53845658ace159257bc3c707b23e6257acf7504a63c02500c5c92285267e500899e937705b4661499f9376267a575c70d0e16040c21743ad801a006c05642eb875a0baa50fcecb087e3aea0a1c16f09ae050a1d6ca1f060a0eb2421c8431d3d2b7e8a5907095b7073438f914c940326ec0e281bf14010bae17588a295af0f3c7ef4abd88be0e22077c71b176a03ba555c49b024d2a063278195063d0a6e0e5829a89cb18ac27291e4903342d480b881907d20f947f94a7f899a13fa15bcb3d23da0ada14dc09f1d51033614d80190199034671880d11b9d29f61d58e4894f7125c2834a7989e64542422c7151089033614d80130199247e38e891e94ef1dfc3c9481389b2204a539c81f19451aee0e59198863b206c35d40d981b2149a07ec71b0639033606680fc94e3041421945bb8e2e16ea537c19d0a5929063af818894530b2c1974a27801a006c0534a25a102067c16d4a238dfe1c147084a1f875a0bb4448491f8e2a2d22175c94905d6247a150c70d0e161c1416e81b701fa0a8250dc4ed1e9503f6386870b01fa3682509c453099127ee2cd839493f303041ff49c78e3a322a4e2c71d1971270e17f92949377)) (q (ReplayFast.packedGroup 6 0x199433490db0ab200340ee81ed1312213c44f890912360dec197862f0c4a209464e8cef1262080c831823f0ed515d60128049077a00241bd8d0517120db4289850b0a1a420c4ac8be3070615d21b1c4b7091a12241b1457587c2414468443838b2a19942ac43638922144c2868b51004a15bc0c981990dce2dac249838d148a33ac5968dfb05e6209c40f87530f1a052c156864e81eb172c2e185c701ea12dc1da8363091a144c286848916a10d8e1b183e1099e123424880250ade144c285819703260664373850d16ba18ac5af8a87092628fc08891b70eb61d44411814b1bf60c145958b39069619b4392871086cb1c842ff4363804a15bc6b68d59073e34242b58d2500520e945e540f5891a122428040258ade00941ec80f506c60d941e383e119e62f8c047840f19f60e0c055455b992a0e52207c47d089e12dc348854d08590e0e1ec80cf0a2614341c187e10fb6103a1c1c6070a1e144463c8421086e110c0769029182d0d961cb80f486c703d41cb802507b233fc1ee802481eb00941ec80f51952009407a804906c607961ee83e103ca446a1b1c0f5004a01242b7843707ba0f842bb81e5807e2fc207ac56f004a0f6402481e519de117c1f080f483cb00941e3856f07b2157c02485130a1a0d8c2c583850f7a1eec39a87370e721f7440a840f0b520f8406781e506ca117c07a436599f633cc5f1808f187107962af844f01ea33cc5f184b724b6159c69d85b5199218940f2880c81eb448c81583890ae900e628785110a1a03d45b04025804a00e41b240458b86156201cc0490ade00e421b8389238a0e0c64085750ab6110c22480448aeb15d45e94045807210dc024911b00120e0c8e28389008a15ba2adcb93045a300a022c7b707920ad46158c271d42307a01cc0490ade156c2bb8009007e010c01c8045072e1ebc63c87b7056a08b45c947b797ae318c63383c91d4231623d7c7e10e6e0e1460d82b518a915de88d839708be114468c8d51070a499c63c455b8ade0124289850f0a221434267855b22360e5c24b846708a212245ab8b6f240e0f7c9158b350aee31e43f08737070a306c5f282b521b231522bbc5110a1a2c6c5f79205194208e45724575856a2f5a2adc045008600fc2b7855b07be2f4a2adc2b507be2f5a1b2c025009215bc1b28d630aea156c3f08737070a2e022bac4370892446c0218c328ab701242b78c791ab2114488d803f08b30f7c5fc4365804a117c1c48bcf18e500961b283db06ca00942b7855f08b210fc6928c7900521f845e58737070a0e6c690445988b20f0c69b445987ae0ea46ac8d631a1612dc2a684591ace30ca012c56f00920f6c1eb83c30f6e00946978bc10ab6144c28685748ab7157c3ec87db0e6a1f7c3d783850ab631e41b9802f0aed156e225843f0aed00962af850b06da170c93090830bba44c40068025007a00ec6928c01026a1efc92d855a8f7f14442868d51184e13e427d844b16c51ede5f4925917e115de2a685c31a5a343c44c8c1e86cb0124684836517c60f241ef8cf324b233fa1b2c0490ade15dc2ee87210b4a144c28680ab019e103c3ec87b7222e481464e808719e644c401e803b16423142043c5130a1e021c2de83648aef144c287850d0b6a170c2e28cf3193a021c1b287c50fb615d605580cf081d04d62ee85e70e421aa438886652365012602485830ade04d42bb8c430b0615d43df857717320f1c15582b50e1e333460f846d17a92e661ee8cb48aef144c28683a117562e6406b8577081d2eae11682b517260ac423390a917551efe2bd85830f7d2f7e07c8124979f0e841168bca97030e5c69047bf98e6089c65e45758af6160c2ba8c7307c22f5a2bbc7d90e6a0e141cb8c548aeb15d41ba8379056a2f4c155812701f22f7a2bac57b044e0f8465e4135809215d409a8bf50aea15ec1f08d6c826b012401f85830aea31b42bd8d6d0a7a15bc289850f0a22143409a80a7019e103c3ec87df056a30bc1ee83c71abe34cc236925b210635546438607084203b40904135811e0f1c69940498a7a15bc289850d0092302c5c08d0907c20f1c5f18cf3011e496c841907919f612f409a87e10fb61efc682857718a22f3c20747bf8ade01246058b811a120f845f1853d078e33cc92d8cfb011e420c83c84bd026a1f843ed85130a1a16942c2840f007a1efa5c0c5711702341261ccc79014e110c61c4bcf819e023c5e780a6981701246058d050ae23424654c3dd19fd30e601d8c169817012467f83dd1a122e062be8c51044e32a2024cc3900922e025fec3d91ac52e065c083d907ae358a5c0c57d07ae156e6338227196903d624b8b6e80b7144c288850d092e2d5a024c3db181630e42b785430a8214f42ad850b1ae635dc21f8d2518f20094014802f0fc21cdc1c283d90786016c2be8c331a422e445e58d37009203d202dc5430a8214f42858b811732300c62a8c5900b603d60479083004603d45fe4d77981635cc29e8d770afa318c92d83c318b135de267853d07b20f0c6854d7397ae15f41ec8bf8981730e42b783db0786302c055855b0062349429f853d17de2fa434884b70032113c2194c0b8ab600c4692853f0a261434067840f0fb21f6c39a87af070a0dcc21b844b1ae633641138c0a9ae72fbc5e9889917c9359e225844f1a75356e25b83c31a6530e661c856e9a77) (ReplayFast.packedGroup 6 0x473491a43838c4613ca11fc4a50a1e14442518b71149e2a442788111047e13e42968c2b033a117481e423f8a222a4452786230dda065c0c986e709e62dda024c049047e1234287850d09222de211fc50d0dce06640c9850f0dde0004024848d071a08fc249843700021bbc287819303321b9c2868a530c9e19c433d8cea847f188c2bf8573074e124c033848114a507762bc8484809312340ee85e7098211fc2f381dd09820e0c1fe83b506da19a433086fd0366142c0008db9018206a421b850d09921c2424985f90ab221ec44f88c5047e289c02445f9800212162b985f887071bf42428382898306cc0d7850b0e220e3424384c107f9120617f8d9483bb124433281dd072610dc000838d07fe100c24085430aaa192a240c36d000212041008613096e11dc02286b18afe159a240c6a90002069c24086db0991199621b8001092219222b3c5670cc917be28585670bde1c4425d866597fa33fa2f7cb8907b22e42279c4f3239a29e22b3c3d707ba34220eed1530d6210dc00086230dde143c0c981990dce14341b6848d092612441c6866512fe2de452984030ace11dc2bf8573074e019c0ee8d94872717bc1c984028d630004377850f03260664373850d0c261996246849309220e345298b7919d6193e9398b32808b0db42bc80448c4b00042bc857f0c4a34dc1e18d088c4b0f1c1ec8cf28b5316cc300456f8086446a0bbc17700450e0e0d483f90999016e65285588093044404f8bd2800315bc28785110a1a016c024800116de12441c1436387fa0ffc3828025835e121a000c001004a15bc1b186250b520ff41ff86ff0c5f06a4266462586c6000431283fd0bce0d8a312c049004a15bc1cc83971a0a11146ad8d5e898f1aa4266442987fa0ffc37f91c8884f131426386ff23a10ede0bd917c86c7016c2b780490a2214342898b57092218cc5ae404980b6000402483630a26143c286848916a225b45b3896f071a080c511842908ed0d8e02d8001004a01242b785130a1e1444286897916de2d5c4bb8b6306c61bfc23b84270b5213340d483fe86c71444286805b16c612745b9849f149a144c5ab8001004a1f0c0d0836280b7128c246856f0a1e144402d8b710c6600e21c3c723070d016e24b800100b60edc3128cf307ae34ba312c3c3078a33fa1dbc001004a01241db405b891a016a1dbd02b073e2fd41e48d3280b715bc02d80010aea0e5c1db45758bce0ff21dbc0250ade0e642d48d5b1a090e1e27c8a6f1959080e1fe87c308fa0e4c0d481350999060e51183fc826b1ab4358855881eb179c3e1400181ea12340008025026a357c0c183d71a09060e09a80f5004a01240c18bf5091244720c1c001004a04d41ef8d5e826b03d400080490ade142c0c183d707ba0f7c1c3839f171234249308203011e35c493085c317120db4285850d19f610ec09a925d08e50e1e1cf8be283070e7c00080f506da01242b78cff07b20f6c6b18bf10b86498484183870912060a1c3d26100022e3407a850b1aa2080e23f84c120a1060e5c6850b0a1a10fc09ac96d026903d6000836d004a15bc28785110a1a0e1c0c18b6f12ee0edc2ba8b6301ea18941cf862f040630ac67f8d5107b603ec5f8803b0722008a317c50d0a222d8c2788a8e8c4b00940248d5f07ae0f7c682911d17e915d61c3850f0a1a14440c18b6f076a25dc000836d004a012424f849d149a2dcc1b1819d034241dc23b8559097b0e3c2014363860e1444286836300ce45bc03589e883071cb425284a3092e00048ea80250dde064c37385112256060c5b28b3b1486278c182867906c620a406b8c3c8307000489584a5094615bc288863313d62a44278818281eb112407a839f1abd0e1e00080250dde144c0c985110a1a2d5c8ea8b37070e2d642528a3d060a271a1c3c5110a1a144c2518b56840710fc1cf8cfe81eb112c2248cfe800303d401280490ade14442868575096e16a4000805b0fca16cc25e838709ee127c4f48b73149a36cc10143878a2214345b189e316ca12941c38a42897b12dc00085b30b52016c3f285110a1a12f43198b72897b133c28884a509f212f40c1862b14a20e1e0358203860e0d8a0c1c197032606642888a91149e044404f818300d6457202dc5130a2214345ab805b094613e45a68b590c562d6a000c5a90a26144468e8d5504060e84682856b087e349463c8001070d080e6aa85a91a3a144c28883a7178a080c0268c79070f499c1c345a9872e0e6c1cc8bc51a0a355401485778ad634922bac0f50ade143c288850d16de00e4251863316e112f64f6862b13d503d62b780f50a1e1434244848d09222d9c1c1c63316f10dee04b83be86c71bbc0c981990dce4122100c70507ee121a0eec2df05e6415459940f5891a12242b781dd096e03d4225843f184e124c88240f586c6012401280f503ba0db4285850d12da0f64100837b026a35b2100c20117210dee024836d01ea14344b681dd07b20d8c25b850b06f604d46ac437b83ba15bc2b58d2509260e94014802f220a2e4a1b1c049004a03d40ee84bb06da142c1de908300360f641ed8bf917ea2df41c1905083bb12340ee423f801a007c090418b8012062a101d123073e35542218c2e83bb0d8c21b84bb01ea0094024856f092612442ba8437097a12ec25b836d0dce1444286838d19d6481c83a81af090e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c443258c0500d231ea235d00503e64192214ca11144209ec0ea842903e211ac2d285fd1402456c776446b942210a40f88a2104f60cc456c8eed02523dea214c7251422288413d833103e217fc8ad85d904863bb21fdc4f513f90fde50881f114220fec3978a2f03aa0fdc51081fd084a3d3476c8a01084f456c2ff44258b3a4304300441f8146175c3b843fb876a0fde2f480bf04ee1cbc30090cb210d0ed613d8a2084b702fc5d6902d036e17c469142418482024412d43938422084c6de438d96163d421b1cfa51c4a0f6c7da433f86320b6a19bc3df07ba390a17cc2f91e523cda17cc3c907b63c9a176c70518620b6a160c5c3077d08fe0e28da2847b15442a185dc8407080c7168e31078638ba101c2031fb20f247eb420387b62b5a100c3d9040107be0f78e571bd908061b8881d07b60f5c72f4199838a07244cd40519a820664028927917e60f846b241999a6206646b283c71a8106660cc8c6921b235041e48bf283cb078439d4199833207941cf8d0083cb146c0f28517040242446984201878635020f2cbf303ca2f0c1008d010406326415a8d6884070e8c041420197e60f3c69883e724f235920f2c225196d077601d80ac8333013c1138cb6832f1c6417c833f0f461af43d0419381e2110c303841e830f061c758843f1d59061e22584411f9d060e17382910cb21a74539878d0f2e2a020bcc19f210104e61a685f10e2101168768600804b070489f40018a260004012850f008a14442468b548003011424b8179008a009400081390e461aa4296819d0992184c0c18567091a2e2a0c1c6130afe446c005848d218504e602280250002188c3768513032e064c3738511027105e602280250002188c3768513032e064c373851109ee13e409cc48d094a2d6c5428b4d09e628f2022c0250a2614342888b57092214442868513004a2d5c543804500021bbc0c981990dce2d740bc8b510306188c30a8493147e04e49464179804a144c286851109122d5a0bbc17902ed060e288850d0a262d5c24484910c9504e616f82f320aa2caa024c6d90bb9011631280010af215fc29e80252106011400085790afe08fa022cbf907b22f8a01cc7270e421912012c00100721a1c012804508ca11842b385790d9a191a022c00100721a1c01287210c8a15e42b985fc804b00e437b86f50002188c30a8613008a01243948731004a1bd4377850f03261b9c2888b4116e208f4288850f16820b7c0f282ed22ee2cba024c50d008a143c01c86f50dee00043098511004a2dba022c13900721bcc37b80010c26011491584c9033a01240d4840303261b9c288850d072e159c2e886cd071a455c5b18b75151e2cd44f484f123e504e601c80010c26011491580490e521c8c3244049800218f43978336808b00e400086cf0d0e428a012c38d004a100a01cc001030e060c3098039071a0d8a01cc001008a118400081830c2601140c380390092188c0c986e70a1a07741fb820119d604e45968a4509222dac1798425021e2a2a0eec6150a1614346dc834b07662e1459682c1198e2e1a0c1c045030e00e402480010a1a07740c1846112da0fec23b8203076a156433484c107250fee00085790ae640fa0c1c36f06da0dac0c141dd808a00e402480010a1e14342308b66808b143c01c850d008a061c024848916cd01160c38045084e11f42144045830e01140d483fb09821bf423f84c8808b061c02286ff071a100a022c50b0002061c2358393076a0db402281dd0d6215620eec039009214340ee40458a1600040c3846b072600e4024850d008a07760ee896c88d7184c26481a7035608046dc41dd830e142c21184c9034e06ac10087110906100a0c3c0390092000428785110a1a2dbc4bc897716c6061c0ee8b750c7a1aa4321847723a60ed42ac84bd0a1a144401c804916c600040ee8b750a1e2dbc0c386a90352284a22cc1350ab20ed426541dd8d720cec2868511000200e42878b6f0d72179c22c81dd030e25dc4bc915520d20ed432e8646830f000401c80490a1a14445b1850f16de13ec2f38459151e2dd423584cf12ee188c376819703261b9c35f88390ebe48d40c389e907b60f841e487e5203a3424679859700891166288850d0a1e2dbc285860f1b7241a41a383368073000401c8461091a0124288845913c61f941cc901c88b300042f381dd0a220124246850f16c22a2401c84f90a16027c24086110c26183c6dc81ab16fa1334251924f08b217ba240c5e703ba128c322445980020e0e94486448073123402480390a5a06748f0804903460684000850b0a22125c4b185e71cfa07746dc91670f8501262f3804883cb143c2888b41060a292a024c04903ca14b40d08403073218020f2c1e500021b5c821423f87c20f6c68440498092079611f8671086e19240004049809210dc287850d0a222dbc35480010db61b641c185670afe44740f284591ac50e0e7898613084d08fe11f850d009214441c18a4d094e13421c1c049047e1344286851100022a3c288850d07062d0c1a38111028210dc31186ed032e064c3738123090213cc5ba44818a2214344bb89790a1e2dbc28586a90c7631dc3888b310cfe0b94609438382220504288850d12ee25e42878b6f086e1bb4285819703261b9c1c18b750d5218ec09182f716fe304c33f8710847f012411f800088bb) (q (ReplayFast.packedGroup 6 0x222c6f386d10aad266644f88df11ee154c2a0854f0a9247ec702907e8717216c00e800f014a43e41c5462f8c5e24523aec06b1afd18be00e800f014a0da41b686dd191505c63ae8170836b1c9400e854f06da0dbc19886cb048e06d4317912493132474675897892ef0da41b68c8a90f30eac4a9485b90b6381443e485b8e5e00742a7800f10b6029443c824712ee1b7419d4977a21604a45c7487992ee200442b836f06da0edc43c8331110a1c5c281497790ae216c1b7836d076e21e40b784cf0eb2028c08c496d86da25844c39229131d245605b801d001e029c48a4949915e33ac45f4915901a39bc1f987250d920cc40dac021002e00742a785491c22091c0be820b224a06840da81af21020b4413743f386da0dbc925438b83e247fa05bc5e9113e24ec434836d06de102405b8925076e250c1d587db13120db472440b7816e251c434889f127610241c5899912990e2e1f98869113e24ec00e800f06da1a7445b80a7037a027c27a87c91c9a1d5c1d58797071647844a143f3816e251c434889f12761f344a6897707e51f36434840913310fce2678341113e24ec059851306d60db41b7869d116e05b43e487570f2e1fcc39e89ff0256250c1c584cd0dfa121c49f813112d902de434889f127610241b6836f0396278c26780b712860edc49283f3129a1c5c29388010eb222dc3e4c09f226d1bae1b5836f0cb2195c48a8ceb127d0fce1b7836d016e250c1db89250682145c4f184cf10d2072c44f893b081202cc289834d0e421aa445b871102da0fcc4a4871b0c7a236a1f9cc770cc2245449f813323350fae21f9008816f278c26788690396227c49d840901660eac37585d1016e26241f540b78f921f343e78805016e0fca375c89f12760eac4f184cf10d2072c20480b313d2149c3ff87cf0fe60fcc37587b9116d27a6389871b221616cc4a449e390d2007400780a9113e24ec204836d13c6250c26983ab131239324f1c36d06de0edc8f084c5124a22dc0d486a9224a253411b879a933321a400e800f06da0e1c45b80a71286027c53e4989813e22da4bbc1c312db129444949638946252244fc5f306d60db40658404909f0a34140885e906f16cc1d3481588863aea408c86911b609fc47f480d86d20db440c47dda35e460c8cf47d986d60dbc09781310fb11f6e00e800f01511f6648b8ceb12c91f1659491de8f87297c146899c8da30744397830921011b1e36886c70e211efe0ea900e8f6f1c6c14d44b38e5e12ca35bc61b08650cb6655832d0d6d1ebe3908bb68f430c24875463d82da13ac05180248c23070426b90a4842f184410b863c8ccb1e8410786648f4338041138de683df395c0f747718b7e170438842f3825e0bcc907476b8fde48ba312c5e90c491cee85b85590b8a40b2394c9d7050e26da377c5bf0b8a451a371d1df10421b8a376ce6306b61c4232dc65b02623f348bd46e7879a3f7a371d03b04e51b0e1ca8545078100d601a815b02491af639380448bf317142fc46b18d623b7c10d8f2e8d63089c1078f648cff19fc113820f1ed119fe79d821b1dc119ee2048b388ccb086c6fc464f818202ec1de46439bde0f6c78f463d8c223b7410d8f208c7717f407085dd0c4b1c843004611844e355a307c5eb015917ee37a87050c0117e63058243012209da2f8c5e713f503d606080f48bdf070426b85268bdb1c9c2d991168baf04dc6914597823a17ea2c0c66d229d159e7c582a91d4507be0f78f328a17499492244bb8b9612ec1df44f38976350a268c20b2182017481644c1896e10ca25ec6631b6112ce0e886e2890b14648d34483886e048c5d7448189e24a4a214c0a3198506461d586a302e627fc13087f703221f4c1f9441f87662e5c10c8c4087ef134c1d582618a4e46d425941f783ee09844cc8a11051227f404e841f148a292427680ab0a12387a0fbc42904c22664508828913fa02741fb8a470246120c240848503e607d481c853f0bb616040058c7f18fa08d4110872b1c2e37fc885830b03ed12161308999142207c414490cf13f9120e50881f104c226644fe9005090601f400880a523fd120e130899913fa284401991fe890328440f8826113320a244fe809d090207cc6bf448184c2266450882891b3111de0f88d9888530fdc2d98a46863f1ba418f441f87ee128c52343f784c202ac1fb899913fa284404e82891c390fee13f80b101b50fde130899907ee29241fd840d14890fee130899913fa284404e8e0523aa0d745108cc704fe02ac3168e2487ef1c94130899907ee28ec821840d21aa29121fbc2610812266214dc40d0535098650883f7046e44ec13043b5855a3c32130c3f7144208e4519833114920ed42eb833114920fec20f8a470c5a1c544fe86c3106e1dd40f88260883f107c5248a1107ee08dc89d8331144208e4519441f942227f435c83f7046e07540f8913b076a403c5108a2f03fa324c51d826b083e1dea130c0a30bae09821fbc1d507ee403c214446b8e5e2f72214c429148e19242148a490c5a28442358a2104f607c4786900517cd11ae2148a4907ee07548078a470c9218b450881f114920fec2358f471c0a1422214c3f703aa1c945088429201e07c4198846b08ee03842f688111dd911de0ea908108d628440f8900f024602fc1a38277205a0b4416490850bd610d4731853d0a9a) (ReplayFast.packedGroup 6 0x71c096814b12ea1c6c15e84cf224222fc401816f1046071c38d836906d611dc1d389550b4a101c1fb86e9060e19e215ec14b12ea0db423b922912a908ee40d8031893e00c20efc36b06da10120cac71b0a05052e27d83f281df0b7c3fe872517b900c6096803100420da4007836d06de047c239926f0db2322a018c031025a154c2a0854f0a9213f427d88871142227438d8efb11e500c609882ff0cae04b401883d50e3a25ac0e2871d05fe0da41b7835313ba1e8c3d381091046201c33a862308e6133c27e8e87118d00c609882ff0cae04b4010800f023e03bc0ca8031037608ea018c65705fe04c40078021023e06541a780b7003a153c122843706d20dbc0a5874d0e9e1d4c3f587590f0e209c911922f057a11cc1f986230cee00c455788a909be23aa018c58b0a82003c81a835f06d20db475d8ec51cf23a3c2b081df006216f41b987ad0eda10540f888ea857b154c2a0854f0a92133c27e907f1c4e231a0cac36906de1c6c0e38ba50296188c3a8847310061492077c12d021e125c46381c70e360d3c05b810f115a22a400e854f048a1504007903502620bfc0ca80a510ae0cc44598239014210346f482b501dd065600e800f096a22ec05680e5080e490a096c12d032a23da133c36b06de195c3ed4195825a264424f88a505fe154c2a0864704ce0f5438e819511990aee7338e8b05563a4a133c2bb003a153c1a780b7048a04b44898541001e40d44c8849f114a0bfc18a827b03e23bb42a0800f206a2294010811f06de0db41a780b7122608e449c83b7130e0dac675897d0a2207c47b184f9057a099c08788cc84cf0d141b6836f1ce6399473b84af04ce369215ec1bb11990aee00e854f069e02dc1228541001e40d40968991093e229417f872f17ba0294149ce0710b508ee24b88c6832f125c4c5412d893e0fc41ea84f70e321ff42a0800f206a154c323812d114623240cac02106d2003c1b788e7023e0b1a096c719025a065465188290f52113444341958aa615042a7854906d60dbc32b865909b633ac448412d8c5a1c641af836906de27cc0e2823b0f461e7c0cb86e90ca6195432c87510f121e5c2e985651aa6133c23981090a660af415d8195025a077c129853906421e0c14944f78e32154c2a0854f0a92222c47887f704750fc624f85530a82191c010854f06d21524007836f023e11cc434888b11e222a44e181bb021e41fc1f884f711d521a62a0800f206a00742a7834f016e09142a0800f0bba02b45c7485b9ee63bfc1288e16903712244bc481186d60dbc32b86591311200639685fe8fef195c32c88d489f30dac1b78131025e13e23edc65909f11f4e1b5836f0cae19644a4431d863a20023e8c2e30f1d101606084048f9b08941078da88ed3027c3b447c98516027466141ad835a1c42375c66305ad1086288850f084117be26784e909a626441f9898289f32484675897c843f174458e4217842e087a1eac4f907aa12d61b5836d13f10f56375894707aa25341b6836f096a17bc4a183b707e613ec49288b7099e24f40e0852310021d6424045ef8dd612d449d8947016e23fc26983ab167a1f443e787f50ffe22dc3dc86e10bdd1bae27c83d5129a0084007836b06da0dbc0da8943092e1294246893d13f2224c090893f12762c9c45b44f98dd613e2263c36d06de131a375c8690f9a251c37581cb0f92133c05b88ff0fa60adc4a147d38dd6072c267836d06de0edc49288b7013e461a3e6c3d5129a11dc3e6893a8f931f6c05b836906da20448ce46eb881613e623b893a87ab22dc1ea896307aa11dc49d87d309f221a491984f7127a0dbc1b683b7124a02dc47f85e10a2613d43758ac689f30dbc1b683d509f211dc49d87d3076e24942e884f5037a027c8b8871512c50f561b5836d0aea0f5227cc36b09f21f243f283d5928e070438b84f5016e23fc1b6836f127612d429387ff10021f3c3ac881b167a468c4a183b7124a44dc1ea86c08f9313e44a381c10e2e13d435c801d06d2003c1b6836f10d2029c20688190a4e141440083b70eb21f2449247d3928613d435c80b711fe0eac81387f70fa62cf4204886914f648ca27cc6b9003a0da4007836d0e5a322c05392330bfa17fc00e800f06da0da464580a714f61bfc1b6836f099a0e94405447786d60db42ba40b7816e11dc27c88b70d16251c0e0913b046e25341b6836f10b61e6c49283b71286346c46d485b816e13e4345889f09691a2e2f483b08aaf23340c188ae89f349bc8424477816e11dc198801d0a9e091c89d447788ee250c1f980d98dba036223bc0d90dba11dc4a3889f12760db49144477816e1c8c895889f127606d44a183ab116e0084007836d06de13f449e84a5091a224c090893f02222c320dac4f907e5036600e8369001e0db40568c8a816f02dc48a80d908ee0afc00b8549041641040d0889b0a82003c81a8e050aa6008414f885b113e22ec463840b036a221c8688315023e01ac57c868b199506d670288c70342226c16f84cf0776232490f81b5119911de06c80b7122a11dc2ab462f85a2082a2abc8870da222ba23bc14110b643440358541001e40d4454828908ed036605b89150c5e03621c5c309026e413a06cc85b0716007400780a5099e027c87c889f11be02cc47b81bd0aa615042a785491332381483f840b0e2e03640358219044a))) (q (q (ReplayFast.packedGroup 6 0xedc4b488e3117a05bc26f80a3032a1f24012827d01c221c44b783b1120906560b784df08510646018819112e60364496833107a9064601888bd032200c406c892d0d720dbc1b683b712d2137400e800f0a0e09220c8c03101b224b435c836f06da0edc27f85530a8200c435c864506de0db406c892d076e25a426e8e4f03290366018819101b222f20dfc4e907860f3418e8520832b15042a7836906da0baa06cc14b01b206442ab819509de052c31585530a8200c406c864500420da4007836f037e049c7b641bf86420dac1b78ceb032a13bc0a587150d3a06441a081bf117e14440ef880f0bbe0dac1b6852b07fa22ec2f088ad0d16180425288570b4a1a0c44341bf84ce0dac1b78ceb032a13bc0a5862b0e2a00c406c8021032e12a409b838b07aa06fc4de8979106a208c90682df209d0c860a581910fa5099e0ca84ef029618ac2a9854100620364322854f06d20db413382eba032400c1e685dd2049099e01880d90a0d077e3158715105d06fe34e81cd09c906560c880d9119906460ca869d01b200c40df85070536154c2a086450296007400781df12d20644124c24904ce0b1e91980a684cf0db4726847710f1092604f923310e106460ca814b0e2a05b4018896f0382286c57085d1013606420efc71506d20db41b7862b2032408480186bf079e11045208838832b036401881bf0a0e0a6c1a0814b04ce261c35182c7131e1c6c0ca84110ffe177c3f989ff12c2077c12442c7806225cc4c38021001e0dbc2528121114a0444256848d12f90a6e27a84f112e506fe0df801d001e0db41b782eb05361bf426684c5058e02b43e042eb86da0dbc379852b09890a6e1b6836f0536478426686ff058e007400780ad238e0392163c5530a8200c406c8645029600741b4800f06d60db40538477058e21c4442886d0c56391c7f583cf07b64042163c477013e133c0b685530a8200c406c864502960da41b68c8b0ba248d43af8839058e25cc38a86c0858f0db41b48c8b0ba20dac1b78de312c210247238e53087e38f214dc1bf033a14b400e800f0536029c0d585170aa6150401880d90c8a0da425f87111c9e03841b1429b81b215042a785dd189e202a0dfc0d9006214240cb91e10dfa1a64124836b034e0dbc2438031037e12a2124c01d001e029c0c885d102da03640a58031049225bc4c7887d09e21c54315845c849305b438d81c10536286c442419180620364284880c81b349bc0c880d90f82131a0dfc1a922d1064606c81b50322231c42b840d02961f4c01888bd05fa27020c8c191003a036400780a7098e05ac0da814b0062154c01085410c96049c9368d6f10f9064606c84c702d606d40a5803112de1edc438417386d20db41b78ff12026110476240d9849206443918031003a003c1b5836d01b214b489581a103a6029c1ff8173117a22ec42b84d9075610248054173a3aa00c426f817310e2254c04f84091ca905ce1ea84df0296154c2a0854f0a9205cc0df84db01de22520dfc71d060a1fa20b9c3d5037e052c38e817306d60dbc675848f05d60d4c3d3875f0f3a06144ff8111112904b671e812d1ca509260188969029623ac23b895706d20dac1b688c324de028c64586d90c66391a0c8c14b03222604475871b0c7a230a0c8c14b0062154c010854106d2003c1b781910e36134c1248501057b192c093905c8493238c31e88bc832300c4124814b0e3a00c44b784d90636154c2a0801d0a9e152423b895b13fe06443fd85e10f52242c83f824706aa44ec43e424992de136418d85530a8200742a7854906da02dc124890b08ee256c1d5907f0a0208e47c14191857a134c2038190857b0d040a580311022204c4b7414b857a052c4c5803106d60db4163850113061f94914895e858f0db41b783b7126a0b1c0a5898b1192070415e803112e2138c1b587e512be101c8c342c79192154c2a0854f0a92028c47842bd9102153c2a085530a9223c40a5898b081a00c44b884e30396148c402874701420fec487889f016e257c14591ae856f03843fc419786da0dbc28484c4829700c44b8848d12f61294451847712be0084007836d06de23240908111029606d45928982829700c425288a3119206ec0a5923306da0dbc4c88507076e24d40b681968477123c090419788ee257c345890f01720d14289803112e2129424688a312f61d9453c414b88ee257c4408409003a003c1b6836f032e052c80483cf014e394a0cbc47712be2204204801d06d2003c46480a7013e38f20a5c03112e2154c0108541001e10fc22084a5091a25ec2098983036a19140908ec8825b10fc72c40ef86da0dbc91c40318062065c01880ef110211dc4af840b047602dc487849f1146070c096814b130617bc15b423b806208ec23b895e847700c40778881092e262c205834f093e1ff463740ef8062125c4c582bd0476243c05b8c6f093e03bc096423b8062154c2a0854f0a9208ec47842bd80620dac1b689f9080e257a11dc27b21f207c4018849f1146008400788c9023e043c7344143821e050a018c49f0912125c11d854f0a9200c42a0855309b6071c096814b12ea213438d843706be0da41b5836d057a11dc4aa84d32452101c1d59121200e3fb43ff88bf074a118c3f987b9201a3b04350869f0ac22da42c587b2857b125c11d854f0a9200c42a0855309b6) (ReplayFast.packedGroup 6 0x376a0cac1eb03da188c0f382bb0556233c1258e94830b0654488872503a242040c2817b11f60c2447c8291036a07c446741b583da079c0f48e6b1db63bf40ad82191b3506160c2890d0c62189c0bd88fb109607b40f381e903d6042408682b5022a0ab41598d171db63c3c18488cf03fe23e20c2c1ed03ce061415a82ad021e0acc787830f111906160bd88fb03da007c0f381e9001a061409381b5061e12f447c82911cd60ac475241b5830a240c0bd88fb111a06d40dd8480830b126448484eb093224240e0817b11f605b40c284a1036b1d5c3cb875b0f2205ec47d816d003e0034446811f037e0b7c18588f9025e0a4418f82c4832b007c0068195036a223408f817b11f607b40f381e9037e0c2c47c8291021e39ac741820f1d2906fe0f681e90dd623e41728291021e3a920dac3bb032b18b4486417b8662233c0f381eb075a08f45c7401d82f600720c8c909115623ec27589ba831f19f434387108297023c8b940d98bd20bb2067c2b51e0d02de0178a02814f1c9c34a860080cf019c6238fa907863e7a033cfa71f5e0f2c7cd4025801e1abc3598e88804316cc2f38cb2803b07b40f586b5065d005e2b58372801f029c03380cf016e007439380170a92082c0128021001e0dac1b6814b0b66063c3f290f7032217f424e819507aa03645ee868d22b6049433f8ba1037e245c44b896512a6071c1f7865a832b005c2a4820b21ee0a0414388d0831f00742d98727002e1524105818f222e213a0c7c01d0a82003c1ea83bb21a2065205bc0cf00ce005c0538549041600940a5818f016e0f5406c81b510c6064443a885f10a604cc0fe84e6836b00742d98727002e15241058553004215041b4800f06d60db41b787e517ba05cc14f9035093a1a345d081251086245c48289530b1a07f41f78f5481b3036400e887d123a05cc00e872700420da4007836f17ba128c485849d0d1a07f44b781251d09063e0a580170a92082c00e836b031e1f9487b81910946077c48e890b03fa06d20efc025039a41c43d187510f22077c48c915f1121077e01285530a82153c2a481df09b61e3c44741df804a46b20dac025003a0dac1b7895b04d61df43a88791244e25e424a8661090e228409581c5029d033e067818e832b40d457c41738e4e0c3c5ee406780ce05ca053c0a7003a06d40338695032906d600e80a70d1a0074053800f0322128c2a0903506160f5401280210d2a127409281b5037e225c3ec896f038a17b438f920f120a1d4414091be837f0da41b788431d0a1ac410d8afc836b00742f68f62832f1c7c56f40a78322029c8688172814f00742f685b31ec617f405387d521b2085a0cac36906d60e9a012c025031f00741b4836b0b66129c0c7402585ea00920c8c4a70039009616f802507a905ce00e836906d620da0a5c491003904b604e82391c0503be1c9838c81b3128c00e40a78cc60b6a018c717224100966d0801d81b2052c0188553004215041b4800f06d60db41b78025025a11dc077864502e600741db8939125218ac7f583c305d6129422081211d8d0076012812d0aa6150401880ef0c8a099c0b98507003a0da4007836d2166064491983c3014e39020b9c031004a03bc13385530a821914096847701b2052c1b4836d06de06541db84ff12da064431583c3200503be096847701b200c41b6836f01de05cc0ca83b70a0106564998407125105ce077812d004a00c42a9836906da0dbc0b9819507b649bc5ec8e4b0e1210fc728419582e61c841b4836d032a3e6407085fe832b0db41b4817306de3fbc07780250062154c010800f0e123fd422181df1d6d05ce09681b501de11dc01280310aa600841b4800f06d60db41b783c3079249bc5ec8e391c7e1c241f78e4512ae110c2098de104762552077c195025a00741b4800f06da42cc0779233014e39341e18e4081df04b41b4836d2166065407783c324de3902077c3f3025a11dc077840712ae065401280310042003c1b6836f202605cc209819712a903be23b83f3032a00940188021001e26044ad831d01de05cc4bc8197892604820c8c36906da0dbc7f89013087e4062096c12d004a00c42a98541032e192c0c8419786d20db41b783eb1fd906461b69010825b009406c814b0062154c010854106d2003c1b6836f032204b41db81b50c8a24e43158ffb203611040ef8ec8825b064423b8025029600c42a98541032e19140df862b025a00740078507058d04b61b4829b025906fe4c383ab12c1065e0c880250062154c0cb926f12ee092438483ab118606fc475424988ee22ec01280310aa625dc38488df037f028c0964197a46606540128031004200741b4800f06da029c12490170db2049c190843f102906560128031099e1364278826707e6230a0c8c02500620654267819107e6099a0cac0d906da0dbc15e83b71266065c1b7836d0329065e0a580d906de0db415e83b712661c6c01280310aa615041b48645032e24e434c862b037e3fea190d003079e398215ec0310a0200940a580310aa600842a08369001e0dbc15e431d93020eac4ad42eb86da0dbc80a83c320350a6e1e78ffa825b0da41b7812c84cf0a6c27788cc84930da41b6836f20263ff41e78e5a83bf12940904195876e131c0b580d9116600946b7814a8323138c26c8980804b052c0c8871d00620dbc1b680d9125a)) (q (ReplayFast.packedGroup 6 0x7c47828ed907de07f478188610b020e52052c1ed03d204544308581032a0294439887f103e195c8c4411580b607b400a81e703d200340fe8183052221fc7a78edb077601f43e6410d90aa219c06d888310d6018c203887b094a125c251817881b721ac03180db10de125c203887a81b721ac031801f0a86006c2a8800d086e0ef488d840710f60e1c2528855144e048443b8851022213c45ec83ab0dba3b12052c1ed03d216040c8819510e6214443f865705fe328a04ecea31d2a0aac734406380b60454058812d00c6029406d809d114e22d438f9148813b072c02d810d029a09fc04e83fb0e8e20143d288090ede252c49186ab0301043602d84d702662364142913881b725644768931128a007406d897e814b0454096806300b602944768931118a027400e8331037a0fec4bf898d0e8a05bc0da87591b6d029600d800d014a016c08a812d03ce07ac0e5810d114e22c413f801d06622304465821f173904360e5805b021a053404e83fb0e861d143a387cf0eb220144048171124e24dc49791a3075213ac3548119031205ac08b84cb09f624aa0b8c01d066226120a6c8d7003a23a2086c1cb0a1a016c058834502de135c09988d711ba212419885e111ea202438b8b9d0d3616ec8f187ff04c218442db880f0c6a0432099c1cb00b602740b883fa822b04b4031805b068a2154435884710f621940e085130172178400e887702de135c42c81330662220c4048717173a1a6c2dd91e30ffe098430885d50ba6203c086c629071a0ebc08a810d0b1e0792099c1bf2272219a096c363025a018c02d885510d621ec42c81c102da08e48cf87810ef6201c3cc918d0dc214a2096c06300b604b44ac88ed118a08e40de809d233e460c1fd412d80360034052813300b607ac45c812d11b904ce18d8333001a016c00f80150266229c0a6878104d607f44698191023e222403e810f00d636320a6c749013e46ba099c05b047202843ee412b837e04ac14288d8825706fc42c406380c607ac0f3801b001a02940958255114e2164099809f1c3904ae00d800d014a04cc39681ed0aa207ac2e886c90dba0ef429691d5070e06e40ce832f0256016c0a6885510d621941348866829b016c0f580a11c1608e4493892301b624ba095c05b068a216445388d911d202c4095814c8267006c00680a50e5a016c0f381eb07d6216408e82850bfe435446c40638aaa150c32681ed03ce04cc2c8405f80c6017a04cc0990b9e091206dc0b30516072405091490756036c37291a90e85116e064802284c305bc0e0826085ef1c1437b86968227044c17b81311df20d4207dc04301f6116c09244778b36167a007c00f0d7911ce007873a88b3003c22c4135801e04d20bbc00f02ed0116007804480b3003c02c445d801e336a226c00f0cb910a60078ce6883f003c41e4415801e16e2037c00f00dd01d600780748237003c08d4411801e4402202c00f21d90fde007883087e7003c8444023801e008a1f8c00f0ab10fae1f5824b23250fae77a824d1be90f566ee82b51c250ed66b08dfc87630aac7ae4393876a3bf21c6c1ed03ce07a415a8c90871721ec0e689c685270c5c170829286df1bfc30041ad835606b21b6c20f07250dae2c3841e86d31cbc8304199839a06621b1c74b00b50d7e3b3805a86ab023473143538002308a190c00119ed0c7e0008bba863b00046a2430f800234fa185c001199d0bbe0008ce285db000464f42eb8002317a16bc00117d50b1e0008d48858b000469442bd800234f215dc0011a990ae60008d128537003c131805b21f509f61778bbe84e31c5490c413d8b9204f2133c3051389094e7738b02849306ec422423b990e19ca0ffd0f304e1077e0778ed91dfe08746cc41d38c3e3c1a099c01f001a2aac08f412b83da07a4095813311a6160416a88e505be04c41a888890f4e126c3af91fd11c104ce09781331112123c47241bf80b609f413f8866836b06fc27681b4837f230426a88c4836b13844bf419583da07a418586ea832307b40f487a080b7016c0c2c1e903d621020bdcf151e3e0a9473a417990de21443e5887e829b143c0b781bd0ed1016e467817910ba02840a683ad00b638720bcc3ad00b6233c0f381eb02f2242491982550dba08f20bcc14d00b605e447e913909d622aa0a6c3ad119e05e447e81e703d60a2c668885d047a1b7491989091156028c2758e0d049637da02dc3ad119e05e447e8287001e233c0bc88fd0aaa150c2a8854b02f60534484871f081a101c42e890101ea016c455801d014606420a6c23d0dba1c840bc88fd0a5a22ac0e9888d092e128c481814d121905ee46781e703d62e3a0bcc8cf02f223e40bd88fb036a06540bc88f9030a05ec47d8315036905e64678185111a07b40f48581120e05e416f813102f623ec00f81e703d600340f888ab023e043c7338e69049a34520bcc1ed03d20b5c16a86f502f106160f681e9030a1e8447c4185877606140bd88fb0aaa07b40f381eb121a06fc14882e71f863dfc78790a71f82094c46741b5852206d20dfc90d030a05ec47d81ed03ce07a416f8291119e07c415c8edb04363bf20dac1ed03ce0b8c0f88f0e832b07c40bd88fb03da079c0f4830b11f20a4476d8efd043616cc78b418591560614446862303da007c0f381eb001a043c08f82bb032a233c734824d075a) (ReplayFast.packedGroup 6 0x411c179405f8cc6422a002c00500bd056e0028476829b00140c74145800a0a7207bc00501ed04e600287708267001435b412b800a1b1a093c0050dd9047e002868e822f00140b2410b800a0902081c00504b503c6002813881d7001429b40db800a326a044c00501110306002861a816b00146dc40a5800a31da042c0050ab9020e002859280ff00145a7407d800a4682036c00502050156002805480d300141374053800a1a9a028c005218d013e002882c809b0014075404b800a4142021c00520d900be0028710805700140db402785be169c3808b00800b05ac385800502520e02002c04300fa014461b816f008602940158c7b180a001434a804f018219c403e8051093a009c4ef8c52804f110c095807d00a2145428b8b690f62205c0cd8638800b05bc052802b180a03c463d8443025600141b380690a2e146c01383a50742036c0278c5318c230fc02580c1005e2da40f080530f5a1ccc3b6873500fe16d405a83c118b5009e0158c0502de029463d8443000a01f40288b9b009a009c622808300da1cfc3a087350f6a005c629845f073e295c0278c61177a316a036c06d01ae3182041c02b188a2e6c0b780690086050410c8133187d00ae085816f0106010c15a8085074a0514015811f00d2127c0998c0904323032085c16f014a020c15a8085073e049c21f856d074a0534002814506e61ed43a0804d0056047c8668141022e01b406b8c0c8107042c1d2814502de020a085c16f009e089c66040058a32146c085815b21fa0e641cd800504260512085cc5702160e641cd804f04422e6a0adc16f183a0ad4693414582de2f4415a8b94824f05bc68682b51831045e612816f1a9e0ad463040db828a010a041c2251981010e015816f19da036c662807d00a2020c62682b5182a03e408b8cdd08da010c09341178056045c67481790056020c62680db198a05bc67682b5182a03e403e818300a1045e015807d00a205bc6768083189a0ad493e8c14810704a401585170a36045c0418c4d21262f840ad8ce924ee338484f83cf19b9056e015807d00a20f9c55e8cdc8107020c015816f19da145c03e80510a2a0ad49478c14810700ac0b78ced01b6331403e805102b6313415a8c15010603e45f0818388c640a20adc02b02b6337403e80510dba33a408b909302f1056e015811702de33b40ad82b5213e31320adc07d00a2448c60a411782de00ac67680db198a01f402881170dba060c6268585056a0de460a80f902b5060e03e80510dba33a429e858319ba145c28d83b9079a33820bcc3e717c1045e28b807d00a21454282410d86460cea06dc10d01b600ac156816f19d9036e0868109051e01f40288179021a01f40288cc7055a0a3c84f81f322b634345ff83e701b50436147802b00fa01440868c15022e05e66638068822f04a4042410d821a05e485681168303001c8ec417980fa014436f802b055630dc676410d80fa014436f802b0fe205e40868cec82f301f461b805082d701f45a98050822f00ac03e8051022e4412015c16b025200aa0b8c007041100ae0b5804f0fae0acc0b8802b200a08d45e8417182de1c1c16f86f90d2e06c40fd82db034a4204516416f80fa05c4028416b82d601f4028816f02e31b6c94c416f82de31ec1598c0482df0abc1588c3a82d701f43c5805082b711b4093414d829a00bc0148b94829b30640138bb082670b2418a412d851209ec4e540a58a2e14640349281014a30a2095c6070c1231945028c48822f045c602411f982a1a54042411782be3132086c2ab1899036e66b82ad1af102966ae82b518c901a60348c3b180a0aac608406980d2083203ec07d021a029406d410d879602941e28cf8814b0e7c03e810d078a0f2c67c80a500fa04341e983c5022e29545f64117814a045c74c8084822f029403e810d07a60f145f68d4f056a4364630407da4f201f2086c0db0742013c5dc8233195d036e67a83d71a5503062af856318f5029603e80a507ba0f4469540a59a720f146a5407d8a2e146c848807d07ba0fa45f6407d97f60f7c6a540638182458c2014021a412082200fc2df08d60b8200ec5831e61006e07c8c34802b03c4220841c801b007400a800d003601f41b180a501b607b400f81e7001a084c7868efd055a047c734401b86c6129400e805b01b6006c01081fd1235008600e80db003604b420681168037129400d85a5004207b40f490eb032204dc16f82dd0ca2018c433838b10fd018e0f481ed21d6007408b801b03ce289c08680d3014a0e8c0ad83db03dd006e010801b0bce00740f681e90c02464437a812b1972018a010c021003504b602d81fd10c104ae095805a824b1c8419e4121856a3a9208cc1ed03d2234c8758888822f07b40f381159f123ed41558f06821b07b40f38deb1c2a0aac7124063862628b403140db83da079c0f480da814b07b40f3810c80c707b40f38f971dfe0aac7c3401d8036179c00e87270b5100762aa8543214e0d94323401b80c6007400d80a4821b36646e48dba81b73d3c1d88ed88037154400d83bd0aaa07b400f81e70a8600342528409092e128c88d80db024a192c4ae81ef0c660f0c0f681e71d8e3f2c1548f3c81b710244a840a5881210344ac401d821a036c441805b10d61784031800103da00540f3801b0aa207a42a580a510ca00741e0885906c6)))) (q (q (ReplayFast.packedGroup 6 0x13c144827b132905168928841018e3792093c289009e0a1c4cb41038156013e01a83a501ca040c884826d0206321c5cf803500f6269c40585ad094a15c4027812706120eec070835b068e073c84a809b05e61b6436e833109ca0eb457d81b1028a00ec01f849f026609ec0c381e285e709b4081803500f6202c9028571009e049c184833b0533177457d854d0b822792136c103024e095e1dd82b6836b089410c8ee4824f040c884811b240a00d42fa857106be2bec12b411b806a16cc070824a820700d402781b5017e0a6408d8331024e32143df82f304da432c08142f3869a451c1aa804c853306d40278035067a1a54093c0e10bd602fc1a680e1062a09dc8a382d1024d09660388298836b00d42d9803504b217d42fb92050ae2013c1798347062a09341d685ad05ee0cec36481b485ef0fac0e482cd065d0bce18c804e84b3013c01a811b0ff21a54070411b809e0c6402786950069013e235804f2276046c1aa804f0dde00d42b880bf0bd217dc904848e8237013c0929060809f0d7c027807b22d202f405d818902363362027c49506be00d457d804f0bea15c49028257849a01fe199834900fd0936683880a809f28741268035212a0e94027424d97ee092e09285fe80df01bc03a8f66828f15cc05a8646809f13540278147074507261a4802f00860f520dac5d90752012a085c2f3021504fe1e18e4c827b1ad467e405f9ce20d0c1da824d1a2d00d601a85fc809f013c7c0824b1e45013e12c8d46806b00d40da8487027a1b4c36c86c9230a46ec19880ab232a04fc02f804f06cd04fe09e85d90bb618ea09ec4b501c200d42439191230900d62fe81b500ee01c403d84872376131c27386d30dba1b6436485db0bb2124424e860122360bdc09f87d5006a07540b1813d0246193c73881b704ae0f6c0e482b517b500d60da84870c0230c42f2870506be32fc188804505ba450414b803506c504fe386839b0fca037c06e9083191e00ac2658aeb082a1efc57d813e882b0d7c18882cb0829139e26384b58e4e12d2263c0e1098e1b4c30044c7898e11ac19e44c781c24644263436786ce1994113821b049a3b5a263c1b500f60c620dac5fd09ce176424381b5230a0cc412185db03ea02ac26344e7890e06d42739184890315342408138888f00141ca4257888e092c12b8e0886cf0d9c12582571c1d126624e91c5093112d625a8600836b17f407281b509da176c2ec83ad24122bec0ea916f232203a431d8075007e1262276c1b509cf1cbc8c884b5907e1d820dac487240a0cf4199835f0e42176c2ec880b04821804022863b00421c1453084a7096901fe19e8333036a17641d4807e86df1bcc1b7405f8e56017a0f1cb1514ea2c5c0f18b1289cb022405644e1816a192c29d866e89b7018410244d9874e329c57c44d788a20e2226ac83304b233521d5c6cb0755131e0f88367046635ec1268d9684c70cf402dc5e904c6016c1a685d90e42176c36484c3875200ba193c6fd064e0b6225fc2870512275225ec34d04e640b402e846e84eb01741054103869a02fc5d681d504ea040c003828e896b42bc257c3110d2d01660088058895b3c9478782ad1cd91286198903903ea002494142658e4a099224cc499074d0ede19c85090a0a113c1db449b850e0a244ec4499892227ea243c625090d125657d8c34891f098c02d834d005e09dc1d485a10415121e19e85e923211206249866e88f317a4131805b069a1c9c226802e88ef0e9c1be899f150628e45a58b4908f213ac59f91210912200c3b58b4488df0144105446d805e01441d4820a87df3c7c78d83ef1e39111e84c8ef2839307246ed441d888e05aa1fdc16b08963db20c3c1ef1e5605ac154818687d717041eac6af07e10166003805887a3121433483f0811726844e8808b13ad0f068ed90fc875f071c4cb43639e5605ac12b83af06c639120bac175065e1acc1f843b188a60dfa1d7c441089639721d5c6d5005d06d6199833d0da606d46da43a98cd6199c1f843a38eaa28aa1c9c5cb005d0e3671882571e3d06ce36481b2871717e413943878b8a0fc21c0ce3504050de671b82571e490d9e77b824d1bf10d9636e833c86c7112472043438496095c1ea4329805e0cbc03e866e86370d348168117012b0ca404a860a85e70ca4015429f8d921b4c01741b38d0a1a4c01741a3834606cc074429d8bba1a941f8412b827204ac2ee4291812e35c2147cc8f22b10a2e2d0862e850b07ec1d9807d05a604e41f840598026016213fc03f0bd2183a137c399240d09a623e90fc84c3079473a425b827e00aa12ac579068509162bd85dc848314ec2a28547001e18ea0b1c1d501cd05560aa8163005502a604480a8847303e401141d383a60e4a10fc2af05663c32106c2af1e0d05de0bb84c8826b04d426241e78dea1c142ff41e5855e0acc7a141e18e06132a0e9c2b50acd07261258ddc837f26fc0e941b7a2ea026c1f58f0704a23de20dac07d053d06b626181ac836304d4265417d8d5205f2012c349004a00ba0d2c3470e5e020a0cdc19b055e0a8c755419b9d660aa47df41959c323e6c1e48f98832341ec0c7caf71f560f0c7d14189834246020c1cc9720e635d20bcc1cf017e00aa030c06100ba00aa0b7c46f205105ae0b5816f1d9e111475c416f887210ec75e416b943e3b420b2c71b1bf6) (q (ReplayFast.packedGroup 6 0x1c8406b86c90122073c03f908f01c615a405e8107874e056c4154027804e486a048c1b700fe016c083809083130c1411f409180fe06dc1a5809101ae48cc36e8bb700b612341d381b924120e54649833c812306dc03f805b0122041e06b857b069603942fd880b134e09fc01f9209020e0b7419f81ed0e5e0754022802b052e01d2083c0d7160e00843d78600812306dc1a5807f00b6035c01a80910e5e07548b783a706de0394405825902b62e7c0c48106812306dc03f805b012102d6008839481230e9c1be80d70ba200d42fd80e5134e026c19f8ca7222e189489d899f06721c4c11b832304be0b643b987770eea0b7c3f788070f4a0d4423b8091173e363c05a84e9006106de0db81bf8e5e1e120dcc1d722b22e0c22341b7862e007c03f805b006a36f490e8f9283630bec17a82fd146d069617c8bda824b31d47f183db1c6503ae2f48c3080ff03ac06e824d00fe049407580dd049a01fc02d86010df60552092c70d02a901fe1d080eb049a016c1b780dd01be035c09286f70e1a17a42f38bf700562e7c03f81a5067a2f74165832f0675069606b803503131b74033407f81ae049407585e7173e1bdc3c28035003e0c5c03f40eba4820e8409287d50bd230c42f18705006a03ac19f82dd02c638a40c3c64f018606da075c1250dee1e141cd80ea82f3385c7c683db1f21049602d9191024a18020bacfb51d3a0ab47c440eb8fca007c14983172076080a031c167042d0096226802480b716cc06b88ef00c6016c1d29087240a202c2fb8bdd0bea15c411e8bb706760bdc14c4063867a016e47780d70bea17dc01a86d90bb21b74364805b068e075419881a500c62bec1d6908301d6040c132916900ea00fc01d81d315fd01fe7c88f8f07863e3202dc8ef00b6035c2fa824d0ae20eb457d807e80b7035c902805b21ee05c69048de481af035c2fe414583ea40e429d817081af0e643f2839f006a035c47781e71976064404790831042014c3fc833c81af035c2d688ef028a44ec010416182f242820a2c0d711de023412787f90495035e1cf88ef212a05140b083d901ad05860b0814511de425401a83d91e0105860a288ef011a43dc923809907b20f1c19180ad1f8a00ec1548eb6828b23bc84a81bf21ee026401a81908277075485040d7806a035a096c34b07e20ea403e813a824f1a0439381eb249a009408f85cd0869035e06b8fa2823716543374107874e019c1ca847d091229fa081c5d90bb60fcc26140db8d9237ca06bc03515e9030e0ca83db0786386a05aca35168e48bc5a14091806a0edc033408b85b2049c37a8705205d017e13081e505623b22027c08922e500d6048808b006a013c3688145009e00d42d680910206046c04581290bee074484083bb068e17d406b807d016a057c02f404f8122022c1a3811b006a17dc2b880c3009e449442080c70516379409c805b0bb9013e06180350b5a16cc18a804f139200d4094809101160d1c081811b0bea17dc06b80b50cce39c4025862d0d9204b206bc04f13920244081811b001a1044853827b1ce1030e048808b020600d408d85f7009e42040d09125030e16cc4e481e3060e381a048c11b006a022c2b88347020e035c04a835901b60244061860a820f035c08d85c501160d1c01a85f50bee15c4027800d1136067c0d090410b320fc403e8107024f0ea416c41078116035c01a811b0ae21714061824681af046c04580350ae24654061c3312421022e08d80350bea17dc2b8804f001a095c2d985ad0186022c8928841035206bc0638de500b60a1416c86fd065e0cd2061c2630625022e01a811b0bee095c1a685f5009e00342b885ad0b8a0fc403e809501ae041c0618e6304ae00d42d680c30b66022c1a68103023617dc1cf8159010a28b43718202820f0ea48bb40d7806a022c12b811b0bea013c06b805921c5035e08d85c5012a00d412b8571020e0adc0fd8035024e16cc136811b011649ec0848257069a040c1708de5071a42c403080d7037204bc92a9216820f00d4045839f024e046c2fb8257069a17d4027800d0ae216b41f880b50b6609b493d8109020616941c5904107d607240d084850ca20ea413382e106f20e3485889d3245a12fc24b852d13a21b74315849a81af013c14389cc8117095c08d80350bea17dc2b8804f001a05d42d68277006a16b40ba8257069a040c08d85f50bee15c4027800d012a17141f8807d0182022c8ad81b1020e035c1cf831b008e0a6a06bc34d00f2058414d80da811700d408d85f704ae0d342fa804f001a15c42d685c507e202d403e80950b6609b40ba81030b4a04a42c883a50312332c82080d70bae00ac0dc8333067a072402d8651093e022c51689c682eb00d41cf82570206046c01a85f50bee15c4027800d0b5a07c489288410352031c6f2828500b6078c1d28047053605d419c41f1806a16cc13681270b5a095c1a6811b0bea17dc2b8804f001a17141f8807d016a078c0f88317056f016c90841f1820607bc17f81f10c850a262b885dc84ef449442081a904ba031c6f2805b05ee0cd212bc04f230906c60d7860304ed046e0d88257023509ee316812c84db013c144872884bb0e940c441b184ba0da40d84247848e38442cc80c284bb00d42d983190206078c01a83a51b0e08bc12e41e3825200d20d8c0350b66013c15b9184830f) (ReplayFast.packedGroup 6 0x2242fb85f50ae2009407a80db009607741b5849f0926138408d807d185a1b74095407b804a0c4a03bc071003e441c03d8ca700e2007c92085fd01ea0e9a012c01f039e035c01285ab00ee17a4850407780e2007c0128077227602fc093917880ef00942d580d7003e073c850402581ae1c9c038801f004a009c03b910b028901de86c807681b317a42ce402581ae007c186802481af16cc03d4075a12a426c4d98074812303bc1b68225044636aa03dc07101c22be203bc9b3237201d60208f2c80e301ec00f403185fa0bd4565402180c2082200fc071003e01d407280770bd2179401080910b62007c018807100ea03944d380770bea179c007811d0bca178c382834b01d20b740ea81ed04b202241f88297004600fc8418190812301d40728071003e01dc0f985e90bca035a03bc721069618042ff85ad075a040a03ac07500e248cc1d286dd0bf901d603b900500ea17a4618800f023a037406f8033003e0d2c07b83a500e2007c1a585fd0122139416586d903a6162473482151d0101de089807080eb01c4018801f00ee1f5406c908502c6044c38285e30bca30c416e81ed00ea0a5c208911507e1044e39091c681b31c841a580d90c0217fc08985ad0aaa040a06cc31901b1044e390834b001e18042ff902f073a16b408185d911e223cc83f87e506be236446e8407030501c6089801f00e205942f480e517ee269c2f28705027607cc16e8af903da16c4588840482cb044c2f4807101ca269c2f28031003e0084074c705067d02ee2d883f080e3044c2f48c310dfe1bdc00f80e917ba075403880dd17ee0cec53082a1034e28a2038c0e90226401400f807700e217a461885e7001e04742f285e30e0a1f540b182dd017607b4011829707e216c488a8ba11ae215ec06140e9874a044c2f48c3101d20242089c0bd0226202c00f85b10b5a0cf43978bdd0ff2484411e82f7067504ae2c88067199607bc1eb81b482270e9405e40e980620c62070c5fd21b2039205ed191067900c639385b30bda17f430085e50062176c3d580bd01ca035e0108af8817b16cc2fe80310e4e1804007811d003e128c24e84910bb61eac2f385ed0f7e30c45d080d7031a101c0e38ac115a2044c5674031803e1efc19e401f8062007c07080bd0b6203a4919872d091a20041d281a30256046c083c6dd185903a600780e9006202f42d2801f037e28345568acb1592253c10c8164803f007c01881be803f02f4018801f01d2003c5068aad062e2b2c2d2800f0b6216b43d58eff020e2b240eb868b074a4284538410782ca084c4a740bd806202f407080e9001e369c8c88601159228345568acb0e261c840e38acd04fa200c1248a5e817b00c40df803101d2003c5068aad062e2b2c0f08091159a07ec59492170fca297c3ca87931582201c3bf824904d62b243458a9c806316cc39386010bce003c08e8025012217f4251915b17422be4129868d093a0e8401886dd0906041c56e4031801e047487b868d0922127425182df0bce00c455a8af1154a2b740fe86371eb900c605e818d038e2acc0a7874d0ea21e34401803115d22ae43e88aa881d3003c0d9834f01d20c5c0dc81e102e21c8441f87ab01c217fc14085a50b5a06dc1d287e501ca2e7c904820b21ee2a9c54c8a07153e1c74412820f07dd05c60dc834f01d20c5c00781b303c216c41d287ab01ca05c453841e18e421894212809083730d3c19e41b796520e6404840258e4e07a4212913b0bd2197c3779117205e009412340918bfa024410b40e989461274393800f036616cc2f68601092204742f380e883670c041748a08834b1aa4017418d880e283a074c18d154a2b9455a8ad303fa03a4913418da0e2147c3cf877909c62a845678ab104d505ce1d98173043a08445cb418785e22b2c1748ab682e70ecc5d482131895056e91f8acb0602285a083c407159d03a653b826a81cf07ec103805187660142021c5450a9a19bc02140d7959228545728add038a044a05ec4e31ba1003e06b800f012315f43d5407f9fee42cc720405b8356078202ac2f9034a37c2007c00f075a0394048800f075a15440f581d501cd003e03f809103aa1c9c5ee834700b6035c00781b30bce02f403f809103aa403c06b800f0bb21b242ed8479068e0cc412181730922039c06e824d15f60152073c3a1006a061c07340bd81d2039405e8498801f035c03f809103aa30b4649805b23220dbc007857b093a178c06b8c2d006a128c248850902b632ac083415ba4ee019a083c4c9031a193c58740e387be0f141eb8e3a80ab015412d4091867a038c04880d700fe1c9c02d86012412179c24c40e38122035c36e807f0e4e016c01a86010742179c5cf80668123490407280d70bb601fc36485d908f21c9c0488663014a30c419987d505ba0a5420f409181ae01fc36c805b0e4e17ec257407f80b601fc04880d701c62edc0728c87039e035c07a83a7105602f48ab40e38122073c03f805b01ae1c8436480e3068e45bc07289a709ca00fc08340e381ae1b24390809100fe016c071834b01ca03d4643810681eb127c8e240e381ae024403f80e30626269c74c8f2c81c7038c189807f00b60e9c39080d70d921b742ed85d90122056c07a85e7071e497493083ad1802435c81e83f10c2e00ba0adcc01020f0e9c0e78107000e0a3c00240e380b6))) (q (q (ReplayFast.packedGroup 6 0x279c2048b508453101c20689da844717c48c8421f89d2134c4f8421d9b4e12342f84217844e08cc6c44215874e329c05141038696040a05fc4eb017d042e344810a834b0d1c0d241eb83d60e1a109c00f001908461a4832882071c8408141ff83da0a120f7c0352289037e22a81fe80f300244b340738156298c0f789ae8057037c01582c0804701e403980228417015401340bf89ea082a02dc54700b602fa106c34b059a04e2064c401194e03220b3c16700a9082e26f8b7a840b08641078d9e84030d2c188418d8a560632064c3ff07fa032458341ff88fa10c20f8c15f17bd07be04f875c83d307a489a8fae83d32ed470c83d71c39069e0d3832505b906c66eb8f071f6208b46e14093812635c2062c0c508b505f620180c5058105e658c9276825b3f2c1e78e2a824b181c28540df8b860dea065d2071652032a009c20700a21aac0fd83b3040e081426d80510022004c0be40dd825a0b9417f8ab68147028c253812501be06c4051800f001a05e42ed85d901ba28b20e4c0110c1505e606d812501be05e405140df81b6037a0d8c0a302560cf20bcd23122d628b2092c12b0145042e234924881bb0ea48b540d1855e3a7205acebf0215028e06884a3024a028c068872d01ba080c30085e50bce208424680b5074d037605180d10e5a003c30085e50bce12342ad83a6814716cc0bc80d101460d742b885f50e5a07942d680dc82f30344051835d0bea003c0f28179230a477c1c040a38b66028c092c1250361028e64481250362034439685ff2086178c84180a2827703d4099c11d0bfd04961ae80d181a204942fe80d18b660342096ca0905ce285a068c0db01a204968ad802681a3036c06881b10e5e03449188a2502490376007800d05c20374420812d0b8604ea06ec00f001a17140e485f881b716c40fa807c81a3037c0f280dd1082003c068918502f103460f4857103ca036c06885a5001e0d1c025865102f200d409989b7132626d463a92a081bb07a42b881e524c603720f4cc8903cb003c05541e381260efa015c0930055078600285f0837b06f44cd41df844608bc6cf41339f1a373410c8f5e814704cc7ee8c831fb1028605180a1134500860288020836f06dc7df41dd880603248b040919e0e370c1148f9080fb077c03e809119bd034685880d11f21032e2f980ca83930ea40e440cb819609e20eac59909a106e61e08ca6836f3fa41558f1e80c301848b0412585f60bf40ea40dd81ba04947ec416ba17e1002071c81d0402038a08cc119081a273a08cc67b13a9038e19b900107c2390203dc07b01c606e41f28c2080ff01fc0b58449023106b6348854d098101b60d6806c826f06dc09b41cf839e0efa0eac2e31461074e17d82f51419069639281a4839f171c1c94151839e2eba087c10f02a1073e25b8842837f12dc21741b99c7a0f4c7f641b7843e39a41588ea2836b08c41118f3e8367083474e41af908610c400f40f1856a3a72034c0f1059e01a20c2c0a508dd03a60748f1e813b3a7415a8fb4803f007c04e4099830a02620d1c3c91e09065e1a584c2832b1f14903418d897600ba0c2d2072075060e65385a303fd05ce56e89af08162b3a0b8c54b048102de22080b682d306142394165806a165a0b1c18507ed058625b84570a7a0efc00c853f0865056e2ed85d9001e00341f8405183f6014209fc62d04e104de74b8eff056a3e5a02ac00f026e47c41d083a5001e04dc02a91910bce2084061811d806a047202ac00f026e0e9402a872702b6180202ac31907420e9462791bb001e04dc09f91910bce208402a413f801e04dc09f815b8bce17a44109185018504fe62783a50c021c845db8727001e04dc1cd813f1ae204ea0a2c28d032d04fe2fd800f072241d490381af0412461416d82e102f1015610180c30446015209dc203018600d40ad40d7951a035c54540c3818606547d383cf1c3904de004906a826b26bc1468ac2826704cc1ec86e682673f841e18fe682571cbc83e405f80be48da093c3e31f5d038e03d900b1caa0f3c7fb407b81c601ea08cc43d083a3ffa07ac0f51c4644bc70e40f581ea3e6c089c3e71f6503d61f083db1f4503860708f9081df373c1128f1e81d3089c7f240e19f2a0f647c640dd824a03741ef8e2c81bf347c58f40dd824a3f6a06bc4f109ea2db205fc0c1026901fe7b683fb21ea05aa036c06d026501ee03f90b3027d01de5db820680eb30b4022406f87a200ba012c34b0e42040c2ff401f8212074a007c01f039e01c403b807b00ea05cc007859900de05a40128d3522b100962eb81cf02c1003e038807b003e01dc03a817308d600940a0800f00fa061c15f8119039e49048b4825d134e0964044803b04720b5203ec0911dfe367410c8edc80f701dc00f807b0b32073c584916880df07a403b801f1bca001c008801300dd01ee03d834b003e04dc0e79241011201c440580770b5a08ec252916f001e01f438286ff0bc6047441082dd2282133424f839f0a02019a03ec07b003e1b441258071101601dc2d6801f039e08ec920807b0da20d2c87b916f0bee481407a807d06be0bdc081833480fb2e7c368836500cd01ee03b801f00f64254920407b80fa01c41b58077003e073c8b7800f2482269c044807b0ff20474057811d10420e7c0c7407d803e073c038916f00ee03945cf836b134e) (ReplayFast.packedGroup 6 0x37fa065c0b115f2427c7a9822107ce456c7ad40b58c260ec2058c0b11b8e371457c80b5007a06d484f83e71b7d02d681c8af8815b057c0fb40a981f205ba050c5e7240e077204cc6131131025623e8bb2803311f422781bf0032103a005c16108ae446c004800b0359023600781bc81130234056404f8356013a042c72d208501be09e851d014101b60e08182809f0674036401f9802013a009c0130bfa04ac0af872f002617fc2f181332086007c1cf8190803f007c1a3806f0026074436d812b02ae0e7c04480e2803f01bc094833100261cbc36881d1001e17fc83090430266033400f406f8b6207d411d839f00261cbc2ff812b00de057c0cd406f801e04ac09d84a509261b4408080130e5e17fc2f1904320c204ac0e88347001e055c0af8117128204cc05a81af01ae05cc0548b8e8027004c095872f029e1802009c5f50025016e2f1800f0291004e8ad84b30e5e1b440e8834715f2036402d86c900260254042405b8e5e1b4457c81d1068e016c10384db065a039a02dc6d115f20364095800f02d500ae2b885c3010600ac00785f500b60034002819700de0e941cc90d7014604d404c821080b715c42e1800f0bea003402a8005032e028c02d8d6b03a900ae2b885c30056003c2fa800d032e001402a85f501b60e6404c81d48057170c007815d02be054c0ac802b00b7020c2b8800d07e217d405180c1032e016c860922b019508161588f90840315ec62e41fda0ee11620fdc1fd1d7a0e7c0fd85fc83fb07ec76a83d91d9107ee75181fb1b2608cc1178ed3029e3ad20fdc3a51da6401473f82271d4500ce0198d1083bf0ccc19d8347053d0726344814680b71ab402d80c1052213220e3c463031507162e1825483871cb488b41bda3de10242068ad283331bf437a80510379053636b846104aa30b45db85bf0e1215e409c814c82fb05f493b418993c20c0c08c41398b820a7209acde503920752096c00f02b2054c054409b81363c647c5812d044e3f4a096cf8b074a372c04d82251e31026e84f8fc7013638ac01e90d91faa0f348988fca8137026c84f8fc707ce0f940968fd51fa215f492c4077806a04d2026c16702720d1c08e807703120c5402685c10511062603b813907761cbc1a385ad09020a2203bc139023a003c03b816b829215142e2807e80ef04e48ad807715f104e6397834722b6003c3688055029e2be416881390291053e007839f000905261228004812b025425e40c5818a454a0a2c68d240104fe007813a815f05ac0574073827e29a403984a513ed04fe28e81fb027e003c28e814503be06620a2c0730da227da09fca5b00e627dc007899d05c6051452f8149027e29aa0a4c073077627da039c149029e29ac50c830700e629a438d8189174e01ac100414f893a05260078189029e29ac4ce806b00e629a453181c7092229940a48751100640c20a4c13100e629a40e38bc70291062603981fa829f0c1c007899d00d601cc534871b178e2e8a039c14f001e267403984a314d60bfc2468a65092e298c2518a6b0312297c39881d90cae14b426781c314ce104c91187ed0fd61fd440f84b124e229741988a6c83871234532849714c6128c535818914be003c4ce81c30cae04c431f8a6d0e2a2aea0a7c00f133a01ac7028a5f0602077c0e2848d14ca04c40a787510f460d5c38e84a314d507ee1028a68827f003c0fd813f14d907ee007899d040a1aec3ff879710061e441988a5d040a04ac36882df14b620ec8f486590586299453389c103f607f43548a6314b213ec2118c8d099104fe38d899d03960814274852705fa04fa102c40d0403003c4ce41f788aa479a033c067173e07a20f0c62b21d240da0efc0350f8506f61688206837337ac6bf822d1c4106165e68184834f115c88d419b823a007a0ccca6915b6297a0b5c20508f5032e0b580ca83230ef40c84097812e0ef20c2cfbd1bb208647b7417b833605ea050c199014104f60cc813d038627520c1c1bb037904ee24e849f000a0c6439780ab027504f60cc80a11469046e1eb8fa281af3c1c08a81f1013902860e583ae800b001434a8005094e028205cc11d03d1028602a800509220e9c34980a122b62be487e81830372019465385f306560612058d15b15f102861a3820080ff449413a8272800b001436c80478af230b4323400582ce456c00285e90bea1362002c0050e42003436485db0bb2065c1898601068e01bc14f811b0c2e0c541ac80ab0dba456c0ab815f008e08c4015807a80e700d4877400582ce0012021c0b1017226b2002c33d000a01cc24983090bee010c19d4073800a0e9c8ad8af916520c2419e404380860a22002c005062a17dc144820d051215c490885c3067602ac09e8c0700f5001618c83a7000a42a40c084890445001618c872f068e0c541d381df23aa0014254866d08fa04e403f81f70156035c2ee883f014201ca002c319068e0c541d3848906b20cec2fd91910bce17c487e81a70009077e18c8347074e0784284850703b232ac0ef41e186320d1c1d38489092e14141ac8cab03c246420efc005043906d66bf82211bfd02860508e1e81230244077c1df01dd03a611581b501d108ae7d88f0704563e4211dc49f094e192211cc3a5014502fe05f8a95152e13745494231899205dc262809707220ef210fc21f13de13744fa42298452)) (q (ReplayFast.packedGroup 6 0x15ec31d4029804246140e18035032a06f2012c0190e5a17dc3908021230a00d40b88c2d011a024c2004019a30a047401a860101560e7c0438e350032080a00bd18506be047465985af0b56005c32f4021823a011c05380210632011a010c04705be00942d28035004204cc390872d00522b2c56689ab1592072c07e81e100b22b12014c035051a033401489b7039a03f40f089b100b3122c03b4047804a0e940778129004b17f4012805500b100962fe8021a30a047401a800d004218940558081029e0e7c04385ad1c6a00940c382028043011c0108059a2b6375a010cc2d176e461408e8035001a15c42fb81eb02d204e40b1807f035206840638021014a0224094801901ee06da023c3a5023a461402c91bb176e32cc023815d0b22017c19a8d030646210203ec0a3213e01f201ec03d1b12083c6c54097842e02c204ac72b023a16a2049c15b001501d6396800f001a01d42fe40898b3215c40ff4087829e0282040c45d019501a67d882351b8501460688f908093360c6ea80d51b8100fe06e810d013500f611282191cc900ce0bf8e9c80630144104402180d20082000c0011b4900b6000873c805700ac7d9811b1f7100ae0158f9b07ba3e7a015c3d9024d00a614689b4803f456c09481648033074c2538030802f04e4065400b8b860a2405e85c3001e179c2f485f51042025c04980170402002c2ee80050afa08540078005023a038c0e38136802f170c2f39083040202e2004c5c3001e00342ed86dd002e04742f384050772208404b908315c6002488d81e8802f176c007800d0b86045c22686c90dba18041cf802a801715e402440038592039a000c0010732000c15c400180060ae40168017007a00cc175831d05de0e5c190800100160af4014843906a60064007815302b2007a005c00b01320abc1a94001863a00b41cb8321002e0bac01982ef0002002c1878461007e0af423e8099086205ea01fc02906a60a8c01f407188a60252019c033072e0c82019c02d002e002c175831d00660d4c01482bd08a611f421882a9061500ce855800a805b0c7c001839b057100a62208e9f06c100662b0802906e61eb43ef803d0a1e14441138cb1083603b461a40178016190401e4003805a000c01e800b06420af400b853d0af20b1c1e682c507c6496c1874017805a0c8400b8071007a002c00c830f006603041634033801a04d200cc071007a0f2c01982c4802f002c00182bd08a6184c016832106fa00f418f83a7027a1a243dd92510f8e006416383cd058a0f8c047830f096e005c1f6401980161a2438486cd0d8a020c01581eb058a021c1764003805a0c84001843908820224040801881130d4c01fc03d00160c2c054830e8007000c3d68735007d000e28785110102106c20c80030a620dca040c7e10e6e00fe1c28147074a0c7201ec2d7007a002c1f382c7007e0f3c0e282c4807f00f41b88148807b0c84016c00b08ca326418f838905d60e7c116831c803318340798420802f11fc367811e8017006415d82d70016005c15e802d0642112c1a9803b206500b615d801905ae00b40058017057a2c8c17582b506a6006416b800b005a00fc15d8017057a04b45824017886e10fc221832106a600fc669400b80320b5c15d8017064200fc00582bd18f21f8c3e3808905da021c38782c4801700b400c82d7002e0c8401f85130a1e1444286800b08ae069c2a1803d16a22d9c5b1842b018900f600b8321005a006416b84570a26144401e848d169900f622b9053091a02048618121097203fc0eb80d8802f0aec00b82c700320b5c01e82eb079a0ad4162925d06a500f600c82d7002e00f416340c1879a44cc162403d807a0f3489882c4805b005c163830f005a0f8c190402d861e030415d802d06a603ec1c482b505d503ee1cf83a1063a143c288831f08a20e5c15e8125057100b618780c105760e7c233831d01f600b415e40fb8a2231e43f083a10e6e0c7c1cb92450571030615d84370876111422482bd06420d4c016c56f0a7e431424980fa8033005c16383e706420fa4187839f07422af418e831f045a0baa00bc2bb03ca053419082d7005a15dc15e83cf058a170c060831d002e111418784b700320ee40f1907481830a242d6872102b617d40604017805a005c15c801907ca0c3a0a6c2bb0a1e0e7c1cb831d05720e143de87391d320d4c15a819305d6135c15e414985ae0c3c1f28320802f005c82d8384828f0c7c09ec5130a223a42090cbc921850206040842c80d30a2c03440a187320e7c0508238813712b409081fb0552026a090c2ab024100ae600802a827730040e4412d980204b209acc01029904ae600818c8043300401040619802018208fcc01039d045e600829e820330041d540f79802051a071cc0102a9036e60080f68183300406040d9980214d2041cc010105014e600805280973004025402f980200ba06bcc0108d90336146800f1371008e1058023004d032e600811e816339ec6c8406381620154031900501632be405880cb019a456c1f38184819b02c457c80cd0466086484f8f64819b02c457c80cd0436427c6d640cd95f2427c6e940cb819602c457c80cd043607cc6be40cd95f207cc6c240cb81622be40f98fa081632be406580b103e63882058c0cb01622be484f8f5322b60f9c7de40cb81622be411080cb03e6) (ReplayFast.packedGroup 6 0x242fe8015000e001400c80010022000c1c480268003002c00080168017001c2f38575010e1804390800a800f004c003800f001a001400c915b003a0e641cb8bb70146019487e8b291056415400d818b01f2008a00dc00522b6006c0008136803b00640098005072e007200dc013000a006400d8465003b470c051401b800e30b463540138736001c00283970146002c0644007801e003400285db0e4217641cb80070bce0e6c05180650a5e035a003c397000a001c1cd80a2800f0e5c007826901561b74003401180320e9a004c0010035001e0bc807a800b0024003800523aa0e7c2bd8010800f0024002839f0af6001c008c6dd00e9001e0048005232e067c25284a3062e1cb424b839f0bf60dbc88b833f0062001c00e4009802a053c009800f000a15ec00480ab0002427c01086f70bce016c04686dd00c60044075801f037100862fd9191022e0cf2009c019000a189413f82010802001410080010af6427c04692110372004c0d1401f87920f7c7c182511e71004e002800104a215ec009800907923dda00ed1030009006e00d8017873e005c033802a802f003c1cf801d020e003400b85c303ca030a00ec013073e063c27980f50fce032c841854d0a7a4244047814b03ce17fc095872f0312038409f82290072054200dc39f001e021c05580f4800b003c002401982ce46ec000801900aa057409b401980aa15e4253849f0db20e0a00bc5ad017500262e185dd0da6002200ac001002700640098fb508ca005423081e921b200aa00ac01900263ed4234846508c23c1c028868d002d004e00c80151e0e004c23380f0802700547838623013a004c78382b11f22057c7cd8623022a006c70e80e5000a044a00ac6230026007400a8fb1003e3a740098015215a3ec200ec01908be0794010401980320074783809d002600740d8801d0032045400c801d004a166401481ed073e03d406185710b860fc430c861d009500a67838fb5007607c41024025802602ba00ec013003a00547d880250ba2425407a4025804a3a7493d8fb2803b009400e8e9c804b006400f80131f620e2400a401980323a7423890ab004a42ac7c8810b0c2a3e2415191191e0d00960098fb1002a03a200cc0190d1215cc1cf9249004a18547c482a51f22190460781e8803304240098fb10052005400c80e8805315fc1c4802582123c1c0d982a91f2205147c4401382ce004a00cc68d198e005e7cd8f071d3a3ebc1548f890c2a429c1f18fb28027005c74e83a5002603a200bc15d00a900567cd8dc30b4a0e9c00c8361004a1eb43ef80291d3a005431181750b4a425c03140159f363ed400a84610c82008200acfb5016a3eb42b0837f0c0a005423a8cc7016a3eb40168141016e190400b402d8d1a12a48ea8ce48053006401285a5008202b47d6815f1f36370c1b087ad0fbe0e9c09184970912118c7d786f100f206047c48c7100ae12ac7d386c307f2036c1ac800f03b500662d283a71f36006474e804122323ed421f8fad015a037c7c48fb5054e3e4200cc5a5074e3e6c22584411f6a3eb405a80711f22041400c40258b4a01a47c84021a13e07a200bc109002e331c7d7401f9f6a04a40674019854a3e22009cf91006e07e4009401780663872001c45f08a20e5c1cf837706ea000c83a85750bce06a400b817d0bf9005e1c8800f001a05dc81e81fd176e33c2001c39708a2117c1cf8017073e17f40f2846508a2119c22f800107420e7c24b849d093e0dd400f80190e42427c007800d008a018c2fd836f0416000c3104019801e00346168405011a49dc2e889e1232201bc08c891f0032087c0108e251bbe0ad40f7402181a60f4c024401fa4ee189405f80199c3e0f247d44011a406465400886ab0062018a00bc5fd06de131426481a920ea0a42009c2b31f6900061098001002e1cbc00f801300aa025408e80350662006418a807d041637940ea813b030200fa00cc01700260154397811d003201f4840819d033e0c9c01782d301160cbc2e281328033005c397811d066201342ff4001806a01cc00780ab001e005c04a80350026000400c8a171326282c50a816d0f6d006600b872f023a006409980870c01006601a800f00020064183802107ea26d2010c00100320c1c0358021002e1cbc08e8601029e17fa010c0170026015404f8d808033005c009806d00aa1cbc04a811d006a26dc55f8aef15aa0a0c03580b308162a9c00c90810342449411b879b15e61284048401982da0d0416f8019025e04c455b8ae70cda1d8c0878af30e9e06943ac814315d9000600b80131c0a00840008035222100861ae8085029e36ba000c01706ba047439784271c0a07640098035004226944d4804302da125c01a89a5068a06ec16f8055023a26bc09181110002025c01e813122c201848608199194e26c402e804f19d500860dd801706ba0b7c702872f023a00d4141806b153e2a6c059834102da0064097813115322a8c336833b00a600bc0ef81a502020ee4678839f103100660168416802f003c01a8021002e04cc39681bd002e17f41379184802f46141af801700321c843128429010500665db8017804246141af811d006a005c0818019073e08040e18401037900660028024802f005c00280290bee006200bd185023a01fc2e28017073e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27236 : (runProg 6 (evenMask 217) (s27236,get4 s27236 0) p27236).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h78 h84 h86 h88 h90 h94 h100 h102 h104 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27236 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,Z7764,(R u1 Z3 1)⟩,⟨(R u20 Z926 20),(R Z4917 u78 78),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2027 u104 104),Z6102,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u120 (R (R Z2910 u88 88) u104 104) 120),Z6929,(R u120 (R (R Z2910 u88 88) u104 104) 120),(R u120 (R (R Z2910 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4044,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1187 20),(R Z5144 u78 78),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u108 Z2219 108),Z6242,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3105 108),(R Z7054 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4338,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1411 20),Z5459,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6556,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3255 127),(R Z7205 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4696,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1783,Z5887,Z1783,Z1783⟩,⟨(R u113 Z2576 113),Z6719,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3542,Z7432,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,Z7839,(R u65 Z32 65)⟩,⟨(R u20 Z980 20),Z4959,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2109,Z6140,Z2109,Z2109⟩,⟨Z2961,(R Z6956 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u38 Z263 38),Z4108,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1286 u90 90),(R Z5320 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2284 108),Z6327,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u63 Z3138 63),(R Z7091 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z507 u78 78),Z4468,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1471 u30 30),Z5502,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2475 u44 44),Z6595,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7235,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4757 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5974 u88 88),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2635 113),Z6761,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,(R Z7528 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1070 u86 86),Z5035,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2145,(R Z6178 u88 88),Z2145,Z2145⟩,⟨Z3003,Z6997,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z335 79),(R Z4170 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,(R Z5365 u86 86),Z1343,Z1343⟩,⟨Z2338,(R Z6400 u88 88),Z2338,Z2338⟩,⟨(R Z3201 u30 30),(R Z7145 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z565,Z4534,Z565,Z565⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5738,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6640 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R Z7276 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z762 15),Z4805,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z6014,Z1923,Z1923⟩,⟨(R u113 Z2731 113),(R Z6798 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3651,Z7576,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1102 u30 30),(R (R Z5080 u78 78) u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 Z2174 108),(R Z6208 u104 104),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3050 127),Z7033,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4286 u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1395 26),(R Z5402 u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2358,Z6464,Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z7180,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z608,Z4648,Z608,Z608⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5838,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),Z6692,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,Z7340,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4881,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1940 38),Z6056,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2826 63),Z6891,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3699,Z7665,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7797 u104 104),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z4939 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z2034 38),Z6108,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2921 49),Z6936,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4058 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1194 20),(R Z5172 u78 78),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6256,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u108 Z3111 108),Z7067,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z459,Z4354,Z459,Z459⟩,⟨Z1426,Z5481,Z1426,Z1426⟩,⟨(R (R Z2400 u78 78) u102 102),Z6563,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3259 127),(R Z7212 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4714,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1788 u36 36),Z5915,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2596 49),Z6731,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3566,(R (R Z7494 u88 88) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z984 20),Z4964,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2121,Z6148,Z2121,Z2121⟩,⟨(R u26 Z2972 26),Z6969,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4128 u78 78) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u26 Z1296 26),(R Z5326 u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 Z2291 108),(R Z6363 u88 88),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3153 127),Z7098,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4484,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u94 Z1481 94),Z5606,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2479 u44 44),(R Z6603 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3296 127),(R Z7250 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4787 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z5982,Z1871,Z1871⟩,⟨(R (R Z2668 u36 36) u56 56),Z6766,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3619,(R Z7542 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,(R Z3911 u86 86),Z88,Z88⟩,⟨Z1075,Z5041,Z1075,Z1075⟩,⟨Z2155,Z6184,Z2155,Z2155⟩,⟨(R Z3014 u90 90),(R Z7009 u104 104),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4184 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R Z5369 u86 86),Z1369,Z1369⟩,⟨Z2344,Z6411,Z2344,Z2344⟩,⟨(R u94 Z3212 94),(R Z7157 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R Z587 u44 44),Z4548,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5749,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6647 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,Z7291,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z766 15),Z4811,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1928 38),Z6022,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2739 113),(R Z6805 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3671,Z7604,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4008,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1153,(R (R Z5084 u78 78) u86 86),Z1153,Z1153⟩,⟨(R u108 Z2178 108),Z6220,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3061 127),(R Z7039 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4294 u86 86),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u20 Z1399 20),(R Z5407 u86 86),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u38 Z2362 38),Z6488,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3237 63),Z7186,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z612,Z4656,Z612,Z612⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5845,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),Z6700,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3464,Z7374,Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4890,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1944 38),Z6071,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6902,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,⟨Z3715,(R Z7672 u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,(R Z7802 u104 104),(R u65 Z24 65)⟩,⟨(R u20 Z972 20),(R Z4945 u86 86),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z6944,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4072,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1236 26),(R Z5181 u78 78),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6272,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3115,Z7080,Z3115,Z3115⟩⟩,⟨⟨Z472,Z4366,Z472,Z472⟩,⟨(R (R Z1441 u84 84) u90 90),Z5488,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6572,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z7217,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4732,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1798 100),Z5947,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2610 49),Z6745,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R (R Z7505 u88 88) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z988 20),Z4989,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z2133,Z6160,Z2133,Z2133⟩,⟨(R u26 Z2980 26),(R Z6975 u104 104),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4142 u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1303 26),(R Z5345 u86 86),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2318,(R Z6379 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3164 127),Z7106,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4498,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1530 94),Z5639,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2511 49),Z6616,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3300 127),Z7255,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4793 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1891,Z5992,Z1891,Z1891⟩,⟨(R u120 (R u100 Z2685 100) 120),Z6776,(R u120 (R u100 Z2685 100) 120),(R u120 (R u100 Z2685 100) 120)⟩,⟨Z3637,(R (R Z7549 u88 88) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3974,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1082,Z5046,Z1082,Z1082⟩,⟨(R u108 Z2164 108),Z6195,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3018,Z7015,Z3018,Z3018⟩⟩,⟨⟨Z365,(R Z4256 u86 86),Z365,Z365⟩,⟨Z1376,(R Z5391 u86 86),Z1376,Z1376⟩,⟨Z2349,Z6436,Z2349,Z2349⟩,⟨Z3217,Z7169,Z3217,Z3217⟩⟩,⟨⟨(R Z591 u44 44),Z4622,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1627 u30 30),Z5819,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2536 113),Z6659,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,(R Z7308 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z790 79),Z4852,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u38 Z1932 38),Z6028,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2753,Z6826,Z2753,Z2753⟩,⟨Z3682,Z7629,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4024,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1176 u88 88),(R Z5091 u78 78),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2182,Z6226,Z2182,Z2182⟩,⟨Z3071,Z7044,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4306 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1403 20),(R Z5414 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u38 Z2366 38),Z6536,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3247 63),Z7190,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4668,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1712,Z5855,Z1712,Z1712⟩,⟨(R u113 Z2568 113),Z6706,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3528,Z7396,Z3528,Z3528⟩⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z4897,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1983,Z6087,Z1983,Z1983⟩,⟨(R u127 Z2850 127),Z6907,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3724,Z7744,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,Z7814,(R u65 Z28 65)⟩,⟨(R u20 Z976 20),(R Z4951 u86 86),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2104,Z6132,Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R Z6949 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4098,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1280,(R Z5314 u86 86),Z1280,Z1280⟩,⟨(R u108 Z2280 108),Z6290,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3124,(R Z7085 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z481,Z4448,Z481,Z481⟩,⟨(R (R Z1446 u84 84) u90 90),Z5493,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6587,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),Z7226,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4744,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5963,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2624 113),(R Z6750 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3591,(R Z7523 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,Z5011,Z1025,Z1025⟩,⟨Z2141,Z6167,Z2141,Z2141⟩,⟨Z2986,Z6992,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z320 15),(R Z4158 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z5351 u86 86),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2328,(R Z6392 u88 88),Z2328,Z2328⟩,⟨Z3177,Z7131,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z545 79),Z4512,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R (R Z1550 u78 78) u86 86) 94),Z5728,(R u94 (R (R Z1550 u78 78) u86 86) 94),(R u94 (R (R Z1550 u78 78) u86 86) 94)⟩,⟨(R u49 Z2524 49),Z6624,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,Z7268,Z3324,Z3324⟩⟩,⟨⟨Z758,(R Z4798 u86 86),Z758,Z758⟩,⟨(R Z1918 u102 102),Z6000,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2707 49),Z6792,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R Z7562 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3986 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1089,(R (R Z5073 u78 78) u86 86),Z1089,Z1089⟩,⟨Z2169,Z6203,Z2169,Z2169⟩,⟨(R u63 Z3025 63),(R Z7021 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z375,(R Z4270 u86 86),Z375,Z375⟩,⟨Z1390,(R Z5397 u86 86),Z1390,Z1390⟩,⟨(R u38 Z2353 38),Z6446,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u94 Z3221 94),(R Z7174 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u108 Z604 108),Z4634,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 Z1644 94),Z5826,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2540 113),Z6667,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,(R Z7317 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z794 79),Z4858,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1936 38),Z6036,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2781 120),Z6881,(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3689,(R Z7645 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4032,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1181,(R Z5097 u78 78),Z1181,Z1181⟩,⟨(R Z2212 u44 44),Z6231,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3096 u44 44),Z7049,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4318,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1407 26),Z5452,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2377,(R Z6544 u104 104),Z2377,Z2377⟩,⟨(R u127 Z3251 127),Z7200,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4680,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1754 100),Z5864,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2572 113),Z6712,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3536,(R (R Z7404 u88 88) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4906 u78 78),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2016,Z6095,Z2016,Z2016⟩,⟨(R u120 (R Z2906 u104 104) 120),Z6914,(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩,⟨Z3739,(R Z7752 u104 104),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z7765,(R u1 Z5 1)⟩,⟨Z935,(R Z4919 u78 78),Z935,Z935⟩,⟨(R Z2028 u104 104),Z6103,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u120 (R (R Z2911 u88 88) u104 104) 120),(R Z6932 u88 88),(R u120 (R (R Z2911 u88 88) u104 104) 120),(R u120 (R (R Z2911 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u1 Z199 1),Z4046,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u20 Z1188 20),(R Z5147 u78 78),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u108 Z2223 108),Z6244,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3106,Z7055,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z450 65),Z4342,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1412 20),Z5460,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2397 u78 78),Z6558,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u127 Z3256 127),(R Z7206 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z693,Z4704,Z693,Z693⟩,⟨Z1785,Z5890,Z1785,Z1785⟩,⟨(R u113 Z2577 113),Z6723,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3559,Z7464,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,Z7841,(R u65 Z34 65)⟩,⟨(R u20 Z981 20),Z4960,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2110,(R Z6143 u104 104),Z2110,Z2110⟩,⟨Z2965,(R Z6957 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u38 Z267 38),Z4116,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u26 Z1290 26),(R Z5321 u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6340,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3140 63),(R Z7094 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4470,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u94 Z1478 94),Z5504,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2476 u44 44),Z6596,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3293 127),Z7236,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4761 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1860 100),(R Z5976 u88 88),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2636 113),Z6762,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,(R Z7529 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1071 u86 86),Z5036,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2146,(R Z6179 u88 88),Z2146,Z2146⟩,⟨Z3008,Z6999,Z3008,Z3008⟩⟩,⟨⟨(R u79 Z340 79),(R Z4172 u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1363,(R Z5366 u86 86),Z1363,Z1363⟩,⟨Z2340,Z6402,Z2340,Z2340⟩,⟨(R Z3203 u30 30),Z7146,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z567,Z4536,Z567,Z567⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5739,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6642 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3392,(R Z7277 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z763 15),Z4806,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1925 38),Z6016,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2732 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3661,Z7577,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,(R (R Z5081 u78 78) u86 86),Z1129,Z1129⟩,⟨(R u108 Z2175 108),Z6211,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3051 127),Z7035,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4288 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 (R u20 Z1396 20) 26),(R Z5403 u86 86),(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨(R u38 Z2359 38),(R Z6467 u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3233 63),(R Z7181 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4650,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5839,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),Z6695,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,Z7356,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4883,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1941 38),Z6063,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6898,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,⟨Z3701,(R Z7669 u104 104),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R Z7799 u104 104),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z4940 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2039,(R Z6115 u88 88),Z2039,Z2039⟩,⟨(R u49 Z2929 49),(R Z6939 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4060 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1196,(R Z5174 u78 78),Z1196,Z1196⟩,⟨(R u108 Z2272 108),Z6260,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3112,Z7069,Z3112,Z3112⟩⟩,⟨⟨(R u26 Z462 26),Z4356,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1427,Z5484,Z1427,Z1427⟩,⟨Z2401,Z6567,Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R Z7213 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4716,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1789 u36 36),Z5918,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2597 49),Z6732,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3569,(R Z7500 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z985 20),Z4965,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2122,Z6155,Z2122,Z2122⟩,⟨Z2977,Z6970,Z2977,Z2977⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R Z4130 u78 78),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u26 Z1297 26),(R Z5340 u86 86),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2295,(R Z6364 u88 88),Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R Z7100 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,Z4486,Z512,Z512⟩,⟨(R u94 Z1482 94),Z5628,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u108 Z2492 108),(R Z6604 u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3297 127),Z7251,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4788 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1873 38),Z5983,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 Z2678 120),Z6767,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3620,(R Z7544 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3915,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1077,Z5042,Z1077,Z1077⟩,⟨Z2156,Z6186,Z2156,Z2156⟩,⟨(R Z3015 u90 90),Z7010,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4186 u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,(R Z5371 u86 86),Z1370,Z1370⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,⟨(R u94 Z3213 94),Z7159,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z588 u44 44),Z4550,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5752,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6648 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,Z7292,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z767 15),Z4812,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1929 38),Z6023,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2743 113),Z6817,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3672,Z7611,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4018,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1154,(R (R Z5086 u78 78) u86 86),Z1154,Z1154⟩,⟨Z2179,Z6222,Z2179,Z2179⟩,⟨(R u127 Z3062 127),Z7040,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4296 u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1400,(R Z5408 u86 86),Z1400,Z1400⟩,⟨(R u38 Z2363 38),Z6490,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3238 63),Z7187,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,Z4657,Z618,Z618⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5848,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),Z6702,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,(R Z7380 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4892,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1948 38),(R Z6075 u104 104),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z2846 127),(R Z6903 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3716,Z7740,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,Z7804,(R u65 Z25 65)⟩,⟨(R u20 Z973 20),(R Z4947 u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2084,Z6123,Z2084,Z2084⟩,⟨(R u113 Z2946 113),Z6945,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4080,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1261,(R Z5183 u78 78),Z1261,Z1261⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6280,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3116 108),Z7081,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u26 Z475 26),Z4368,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5489,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6575 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,Z7218,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z730 15),(R Z4735 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,Z5959,Z1808,Z1808⟩,⟨(R u113 Z2621 113),Z6747,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3577,(R Z7509 u88 88),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z989 20),Z4995,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2134,Z6163,Z2134,Z2134⟩,⟨(R u26 Z2981 26),Z6978,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4144 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1304 26),(R Z5346 u86 86),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2319,(R Z6380 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R Z7111 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4500,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),Z5643,(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1547 u78 78) u86 86) u90 90) 94)⟩,⟨(R u49 Z2515 49),Z6619,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,Z7256,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z754 79),(R Z4794 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,Z5994,Z1897,Z1897⟩,⟨(R u120 (R u100 Z2690 100) 120),Z6777,(R u120 (R u100 Z2690 100) 120),(R u120 (R u100 Z2690 100) 120)⟩,⟨Z3639,(R (R Z7550 u88 88) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3976,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1083,Z5047,Z1083,Z1083⟩,⟨(R u108 Z2165 108),Z6196,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3019 63),(R Z7016 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z366,(R Z4262 u86 86),Z366,Z366⟩,⟨Z1382,(R Z5393 u86 86),Z1382,Z1382⟩,⟨(R u38 Z2350 38),Z6438,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u94 Z3218 94),Z7171,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u108 Z595 108),Z4624,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1629 u30 30),Z5822,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2537 113),Z6660,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,(R Z7310 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z791 79),Z4853,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1933 38),Z6031,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2762,Z6845,Z2762,Z2762⟩,⟨Z3684,Z7631,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4026,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1177 u88 88),(R Z5094 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2187,Z6227,Z2187,Z2187⟩,⟨Z3093,Z7045,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z426 1),(R Z4308 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R Z5417 u86 86),Z1404,Z1404⟩,⟨Z2367,Z6539,Z2367,Z2367⟩,⟨(R u127 Z3248 127),Z7192,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4672,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1736 u36 36),Z5858,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2569 113),Z6707,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3530,(R Z7399 u88 88),Z3530,Z3530⟩⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4899,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2001,Z6088,Z2001,Z2001⟩,⟨(R u127 Z2852 127),Z6909,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3733,Z7746,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,(R Z7822 u104 104),(R u65 Z29 65)⟩,⟨(R u20 Z977 20),Z4954,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2105,Z6135,Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R Z6951 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,Z4100,Z247,Z247⟩,⟨(R Z1282 u90 90),(R Z5315 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2281 108),Z6292,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u63 Z3127 63),(R Z7087 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z489,Z4454,Z489,Z489⟩,⟨Z1447,Z5495,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6588,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),Z7229,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4747,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5964,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2632 113),Z6751,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3596,(R (R Z7524 u88 88) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,Z5029,Z1031,Z1031⟩,⟨Z2142,Z6168,Z2142,Z2142⟩,⟨Z2992,Z6993,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),(R Z4160 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5356 u86 86),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2329,(R Z6394 u88 88),Z2329,Z2329⟩,⟨Z3198,Z7133,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),Z4524,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),Z5732,(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1551 u78 78) u86 86) u90 90) 94)⟩,⟨(R u113 Z2525 113),Z6627,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,Z7269,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),Z4800,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1919 u102 102),(R Z6003 u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2713 49),(R Z6793 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3645,(R Z7563 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3988 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1092,(R (R Z5075 u78 78) u86 86),Z1092,Z1092⟩,⟨Z2171,Z6204,Z2171,Z2171⟩,⟨(R u63 Z3037 63),Z7023,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z377,(R Z4272 u86 86),Z377,Z377⟩,⟨Z1392,(R Z5398 u86 86),Z1392,Z1392⟩,⟨Z2355,Z6448,Z2355,Z2355⟩,⟨(R u94 Z3222 94),Z7175,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z605,Z4636,Z605,Z605⟩,⟨(R u94 Z1645 94),Z5827,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2541,Z6671,Z2541,Z2541⟩,⟨Z3454,(R Z7318 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R Z810 u78 78),Z4876,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u38 Z1937 38),Z6040,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2790 120),Z6884,(R u120 Z2790 120),(R u120 Z2790 120)⟩,⟨Z3690,Z7648,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4034,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u20 Z1183 20),(R Z5098 u78 78),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2214 u44 44),Z6232,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3097 u44 44),Z7050,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4322,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 (R u20 Z1408 20) 26),Z5456,(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨Z2380,Z6547,Z2380,Z2380⟩,⟨(R u127 Z3252 127),Z7201,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4688,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1763 u102 102),Z5865,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2573 113),Z6714,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3538,(R Z7408 u88 88),Z3538,Z3538⟩⟩,⟨⟨Z917,(R Z4910 u78 78),Z917,Z917⟩,⟨Z2019,Z6096,Z2019,Z2019⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6915,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩,⟨Z3741,(R Z7753 u104 104),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3761,Z7768,(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R Z4920 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2029,Z6104,Z2029,Z2029⟩,⟨Z2912,Z6933,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z212 1),Z4048,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1190,(R Z5166 u78 78),Z1190,Z1190⟩,⟨Z2229,Z6246,Z2229,Z2229⟩,⟨(R u108 Z3107 108),Z7058,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4344,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1413,Z5462,Z1413,Z1413⟩,⟨(R (R Z2398 u78 78) u102 102),Z6559,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3257 127),(R Z7207 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4706,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1786 u36 36),Z5903,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2593,Z6728,Z2593,Z2593⟩,⟨Z3563,(R Z7472 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z7851,Z35⟩,⟨(R u20 Z982 20),Z4961,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2112,(R Z6144 u104 104),Z2112,Z2112⟩,⟨Z2968,(R Z6958 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4120,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u26 Z1291 26),(R Z5323 u86 86),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6352 u88 88),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u127 Z3151 127),Z7095,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z509 u90 90),Z4472,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u94 Z1479 94),Z5505,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2477 u44 44),Z6599,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3294 127),Z7237,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4784 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5978,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2647,Z6763,Z2647,Z2647⟩,⟨Z3617,(R Z7530 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u86 86),Z5038,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2153,(R Z6180 u88 88),Z2153,Z2153⟩,⟨Z3012,Z7000,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z341 79),(R Z4174 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,(R Z5367 u86 86),Z1364,Z1364⟩,⟨Z2342,Z6404,Z2342,Z2342⟩,⟨Z3208,Z7148,Z3208,Z3208⟩⟩,⟨⟨Z576,Z4538,Z576,Z576⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5742,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6643 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,Z7279,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z764 15),Z4807,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1926 38),Z6019,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2733 113),(R Z6803 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3663,Z7589,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1130,(R (R Z5082 u78 78) u86 86),Z1130,Z1130⟩,⟨(R u108 Z2176 108),Z6212,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3056 127),Z7037,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4290 u86 86),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1397 26),(R Z5404 u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2360,Z6472,Z2360,Z2360⟩,⟨(R u63 Z3234 63),Z7184,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4652,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5841,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),Z6696,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,Z7359,Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4884,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1942 38),Z6067,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6900,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,⟨Z3703,(R Z7670 u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R Z7800 u104 104),(R u65 Z22 65)⟩,⟨Z969,(R Z4941 u86 86),Z969,Z969⟩,⟨(R u38 Z2045 38),(R Z6116 u88 88),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2932 49),Z6942,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4062,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1199 20),(R Z5177 u78 78),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6264,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3113 108),Z7074,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u26 Z465 26),Z4362,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1430,Z5486,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6568,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7214 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4718,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1796 100),Z5939,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2598 49),(R Z6734 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3572,(R Z7502 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z986 20),Z4980,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2130,Z6156,Z2130,Z2130⟩,⟨(R u26 Z2978 26),Z6972,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z4132 u78 78),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u26 Z1298 26),(R Z5341 u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2300,(R Z6368 u88 88),Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z7101,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4488,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1483 94),Z5634,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2504 u104 104),Z6607,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 (R u120 Z3298 120) 127),Z7253,(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4791 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1875 38),Z5984,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u120 (R u100 Z2679 100) 120),Z6769,(R u120 (R u100 Z2679 100) 120),(R u120 (R u100 Z2679 100) 120)⟩,⟨Z3632,(R (R Z7546 u88 88) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3950,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1079,Z5043,Z1079,Z1079⟩,⟨(R Z2159 u44 44),Z6188,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3016 u90 90),Z7012,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z349,(R Z4188 u78 78),Z349,Z349⟩,⟨Z1371,(R Z5372 u86 86),Z1371,Z1371⟩,⟨Z2347,Z6419,Z2347,Z2347⟩,⟨Z3214,Z7160,Z3214,Z3214⟩⟩,⟨⟨(R Z589 u44 44),Z4552,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5817,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6651 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,(R Z7293 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z768 15),Z4827,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1930 38),Z6024,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2744 113),Z6819,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3675,(R Z7617 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4020,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1168,(R (R Z5087 u78 78) u86 86),Z1168,Z1168⟩,⟨Z2180,Z6223,Z2180,Z2180⟩,⟨(R u127 Z3063 127),Z7041,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,(R Z4298 u86 86),Z406,Z406⟩,⟨Z1401,(R Z5410 u86 86),Z1401,Z1401⟩,⟨Z2364,Z6492,Z2364,Z2364⟩,⟨(R u63 Z3239 63),(R Z7188 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4658,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5849,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z6703,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,Z7387,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4893,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1977,(R Z6076 u104 104),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z6904,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3718,(R Z7741 u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,Z7807,(R u65 Z26 65)⟩,⟨(R u20 Z974 20),(R Z4948 u86 86),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2095,Z6124,Z2095,Z2095⟩,⟨(R u113 Z2947 113),(R Z6946 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4092,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1274,(R Z5186 u78 78),Z1274,Z1274⟩,⟨(R u108 Z2278 108),Z6284,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3117 108),(R Z7082 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u26 Z476 26),Z4428,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5490,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6576 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7220 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4736,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,Z5960,Z1817,Z1817⟩,⟨(R u113 Z2622 113),Z6748,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3578,(R Z7510 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z990 20),Z5008,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2135,Z6164,Z2135,Z2135⟩,⟨(R u26 Z2983 26),Z6980,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4146 u78 78),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1308 26),(R Z5348 u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2321,(R Z6387 u88 88),Z2321,Z2321⟩,⟨(R u127 Z3166 127),Z7117,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4508,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5694,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u49 Z2516 49),Z6620,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3318,Z7264,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z755 79),(R Z4795 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,Z5996,Z1911,Z1911⟩,⟨Z2700,Z6778,Z2700,Z2700⟩,⟨Z3641,(R (R Z7551 u88 88) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3978 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1086,Z5050,Z1086,Z1086⟩,⟨(R u108 Z2166 108),Z6199,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3023 63),(R Z7018 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z369,(R Z4264 u86 86),Z369,Z369⟩,⟨Z1388,(R Z5395 u86 86),Z1388,Z1388⟩,⟨Z2351,Z6440,Z2351,Z2351⟩,⟨(R u94 Z3219 94),Z7172,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u108 Z600 108),Z4628,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1630 u30 30),Z5823,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2538 113),Z6663,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3439,(R Z7312 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z792 79),Z4855,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1934 38),Z6032,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2771,(R Z6856 u104 104),Z2771,Z2771⟩,⟨Z3686,Z7632,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z178,Z4028,Z178,Z178⟩,⟨(R Z1179 u88 88),(R Z5095 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,Z6228,Z2189,Z2189⟩,⟨(R Z3094 u44 44),(R Z7046 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4310 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 (R u20 Z1405 20) 26),Z5447,(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨(R u38 Z2368 38),Z6540,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3249 127),(R Z7195 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4676,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1752 100),Z5859,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2570 113),Z6708,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3531,(R Z7401 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4900,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2002,Z6091,Z2002,Z2002⟩,⟨(R u120 Z2886 120),(R Z6910 u104 104),(R u120 Z2886 120),(R u120 Z2886 120)⟩,⟨Z3735,Z7747,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,(R Z7828 u104 104),(R u65 Z30 65)⟩,⟨(R u20 Z978 20),Z4955,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2107,Z6136,Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z261,Z4104,Z261,Z261⟩,⟨(R Z1283 u90 90),(R Z5316 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6311,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3128 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z500,Z4456,Z500,Z500⟩,⟨(R Z1468 u30 30),Z5499,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2454,Z6591,Z2454,Z2454⟩,⟨(R u63 Z3271 63),Z7230,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4752 u78 78) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1854 100),Z5968,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2633 113),Z6752,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,(R Z7525 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,Z5030,Z1032,Z1032⟩,⟨Z2143,Z6170,Z2143,Z2143⟩,⟨Z2997,(R Z6994 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z331 79),(R Z4164 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z5359 u86 86),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2330,(R Z6395 u88 88),Z2330,Z2330⟩,⟨(R Z3199 u30 30),Z7136,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4528,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),Z5733,(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1552 u78 78) u86 86) u90 90) 94)⟩,⟨(R u113 Z2526 113),(R Z6631 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,Z7271,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z760 15),Z4801,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1920 u102 102),Z6006,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6794 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3647,(R Z7564 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,(R (R Z5076 u78 78) u86 86),Z1095,Z1095⟩,⟨Z2172,(R Z6206 u104 104),Z2172,Z2172⟩,⟨(R u127 Z3045 127),Z7026,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z380,(R Z4282 u86 86),Z380,Z380⟩,⟨Z1393,(R Z5399 u86 86),Z1393,Z1393⟩,⟨(R u38 Z2356 38),Z6456,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u94 Z3223 94),Z7176,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u108 Z606 108),Z4642,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1657 u88 88),Z5833,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2542 49),Z6672,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3455,(R Z7319 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z811,Z4877,Z811,Z811⟩,⟨(R u38 Z1938 38),(R Z6048 u88 88),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6886,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3691,Z7650,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4036,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1184,(R Z5100 u78 78),Z1184,Z1184⟩,⟨(R u108 Z2217 108),Z6236,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3100 108),Z7051,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4326,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 (R u20 Z1409 20) 26),Z5457,(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨Z2386,Z6548,Z2386,Z2386⟩,⟨(R u127 Z3253 127),(R Z7202 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4692,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1765,Z5879,Z1765,Z1765⟩,⟨(R u113 Z2574 113),Z6715,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3539,(R Z7409 u88 88),Z3539,Z3539⟩⟩,⟨⟨(R u20 Z922 20),(R Z4914 u78 78),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z2024 u104 104),Z6099,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u120 (R (R Z2908 u88 88) u104 104) 120),Z6916,(R u120 (R (R Z2908 u88 88) u104 104) 120),(R u120 (R (R Z2908 u88 88) u104 104) 120)⟩,⟨Z3756,Z7755,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z7769 u104 104),(R u65 Z19 65)⟩,⟨(R Z965 u84 84),(R Z4937 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z2032 38),Z6106,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2920 49),Z6934,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4052 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u20 Z1193 20),(R Z5168 u78 78),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2241,Z6248,Z2241,Z2241⟩,⟨(R u108 Z3109 108),Z7062,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z455,Z4346,Z455,Z455⟩,⟨(R u20 Z1414 20),Z5463,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6560,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3258 127),(R (R Z7208 u88 88) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4708,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1787 u36 36),Z5907,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,Z6729,Z2594,Z2594⟩,⟨Z3564,(R Z7489 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z983 20),Z4962,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2115,Z6147,Z2115,Z2115⟩,⟨(R u26 Z2969 26),Z6968,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4126 u78 78) u86 86),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1292 26),(R Z5325 u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6356 u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3152 127),Z7097,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4482,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u94 Z1480 94),Z5508,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2478,Z6600,Z2478,Z2478⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7249,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4786 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5980,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u20 Z2656 20),(R Z6765 u88 88),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3618,(R (R Z7539 u88 88) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z87,Z3895,Z87,Z87⟩,⟨(R Z1074 u86 86),Z5040,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2154,Z6182,Z2154,Z2154⟩,⟨(R Z3013 u90 90),Z7008,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4176 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,(R Z5368 u86 86),Z1366,Z1366⟩,⟨Z2343,Z6410,Z2343,Z2343⟩,⟨Z3211,Z7151,Z3211,Z3211⟩⟩,⟨⟨Z579,Z4540,Z579,Z579⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5748,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6644 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,Z7289,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z765 15),Z4809,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1927 38),Z6020,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2738 113),(R Z6804 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3665,Z7596,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,⟨Z1141,(R (R Z5083 u78 78) u86 86),Z1141,Z1141⟩,⟨(R u108 Z2177 108),Z6219,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3057 127),Z7038,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4292 u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1398 26),(R Z5406 u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2361,Z6484,Z2361,Z2361⟩,⟨(R u63 Z3235 63),Z7185,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4653,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5843,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z6699,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,Z7361,Z3463,Z3463⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4885,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1943 38),Z6068,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6901,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,⟨Z3710,(R Z7671 u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R Z7801 u104 104),(R u65 Z23 65)⟩,⟨(R u20 Z971 20),(R Z4944 u86 86),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6118,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u113 Z2940 113),Z6943,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4064,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R Z5179 u78 78),Z1235,Z1235⟩,⟨(R u108 Z2275 108),(R Z6268 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3114 108),Z7078,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u26 Z471 26),Z4364,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1439,Z5487,Z1439,Z1439⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6571,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3262 127),Z7215,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4720,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1797 100),Z5942,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2608 49),Z6735,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3574,(R Z7504 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z987 20),Z4984,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2131,Z6159,Z2131,Z2131⟩,⟨Z2979,Z6974,Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R Z4140 u78 78),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R u26 Z1302 26),(R Z5344 u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2313,(R Z6372 u88 88),Z2313,Z2313⟩,⟨(R u127 Z3163 127),Z7104,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4494,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1499,Z5638,Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6615,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7254,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4792 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1886,Z5990,Z1886,Z1886⟩,⟨(R u120 Z2684 120),(R Z6772 u104 104),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3633,(R (R Z7548 u88 88) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3959,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1080,Z5045,Z1080,Z1080⟩,⟨(R u108 Z2163 108),Z6194,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3017 u90 90),Z7014,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z353,(R Z4254 u86 86),Z353,Z353⟩,⟨Z1375,(R Z5390 u86 86),Z1375,Z1375⟩,⟨Z2348,(R Z6423 u104 104),Z2348,Z2348⟩,⟨Z3215,Z7162,Z3215,Z3215⟩⟩,⟨⟨(R Z590 u44 44),Z4621,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1606,Z5818,Z1606,Z1606⟩,⟨(R u113 Z2535 113),(R Z6652 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3433,(R Z7307 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z789 79),Z4851,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1931 38),Z6027,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2745 113),(R Z6822 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,Z7622,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z172,Z4022,Z172,Z172⟩,⟨Z1174,(R Z5089 u78 78),Z1174,Z1174⟩,⟨Z2181,Z6224,Z2181,Z2181⟩,⟨Z3068,Z7043,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R Z4300 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1402 20),(R Z5413 u86 86),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u38 Z2365 38),Z6535,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3242 63),Z7189,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4660,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5853,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),Z6704,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3527,Z7395,Z3527,Z3527⟩⟩,⟨⟨Z864,Z4894,Z864,Z864⟩,⟨Z1978,Z6079,Z1978,Z1978⟩,⟨(R u127 Z2849 127),Z6905,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,Z7742,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,Z7813,(R u65 Z27 65)⟩,⟨(R u20 Z975 20),(R Z4950 u86 86),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2096,Z6131,Z2096,Z2096⟩,⟨(R u113 Z2952 113),(R Z6947 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4096,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1277,(R Z5189 u78 78),Z1277,Z1277⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6288,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3119,(R Z7083 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u26 Z478 26),Z4444,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1445 u84 84),Z5492,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6580,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),Z7224,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4740,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5962,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2623 113),Z6749,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3589,(R Z7511 u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z5010,Z1023,Z1023⟩,⟨Z2136,Z6166,Z2136,Z2136⟩,⟨(R u26 Z2984 26),Z6981,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4148 u78 78),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R u26 Z1309 26) u30 30),(R Z5350 u86 86),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨Z2326,(R Z6388 u88 88),Z2326,Z2326⟩,⟨Z3175,Z7129,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z544 79),Z4510,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R (R Z1549 u78 78) u90 90) 94),Z5726,(R u94 (R (R Z1549 u78 78) u90 90) 94),(R u94 (R (R Z1549 u78 78) u90 90) 94)⟩,⟨(R u49 Z2517 49),Z6623,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3320,(R Z7265 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z757 79),(R Z4797 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,Z5998,Z1912,Z1912⟩,⟨(R u49 Z2706 49),Z6791,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,(R Z7556 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3980 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1088,Z5053,Z1088,Z1088⟩,⟨Z2167,Z6200,Z2167,Z2167⟩,⟨(R u63 Z3024 63),(R Z7020 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z372,(R Z4266 u86 86),Z372,Z372⟩,⟨Z1389,(R Z5396 u86 86),Z1389,Z1389⟩,⟨Z2352,Z6444,Z2352,Z2352⟩,⟨Z3220,Z7173,Z3220,Z3220⟩⟩,⟨⟨(R u108 Z601 108),Z4632,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1631,Z5824,Z1631,Z1631⟩,⟨(R u113 Z2539 113),Z6664,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3451,(R (R Z7313 u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z793 79),Z4857,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1935 38),Z6035,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u38 Z2773 38),(R Z6866 u104 104),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3688,Z7644,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4030,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1180 u88 88),(R Z5096 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2203,Z6230,Z2203,Z2203⟩,⟨(R Z3095 u44 44),Z7047,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4312 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1406 26),Z5450,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2375,(R Z6543 u104 104),Z2375,Z2375⟩,⟨(R u127 Z3250 127),Z7199,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4678,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1753 100),Z5862,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2571 113),Z6711,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3533,(R Z7403 u88 88),Z3533,Z3533⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4905 u78 78) u86 86),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2015,Z6092,Z2015,Z2015⟩,⟨(R u120 Z2896 120),Z6913,(R u120 Z2896 120),(R u120 Z2896 120)⟩,⟨Z3738,(R Z7750 u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R Z7831 u104 104),(R u65 Z31 65)⟩,⟨(R u20 Z979 20),Z4958,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2108,Z6139,Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R Z6955 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4106,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1285 u90 90),(R Z5319 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6323 u104 104),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3136 63),(R Z7089 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4464,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1470 u30 30),Z5501,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2468,Z6592,Z2468,Z2468⟩,⟨(R u63 Z3274 63),(R Z7231 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4753 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5970,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2634 113),(R Z6757 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R Z7527 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,Z5032,Z1038,Z1038⟩,⟨Z2144,Z6172,Z2144,Z2144⟩,⟨Z3002,Z6995,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z334 79),(R Z4168 u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,(R Z5361 u86 86),Z1341,Z1341⟩,⟨Z2331,(R Z6396 u88 88),Z2331,Z2331⟩,⟨(R Z3200 u30 30),Z7144,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z562,Z4532,Z562,Z562⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5737,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6639 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R Z7275 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z761 15),Z4802,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1922 u102 102),Z6008,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2727 113),(R Z6796 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3649,(R Z7571 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1100 u30 30),(R (R Z5077 u78 78) u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u108 Z2173 108),(R Z6207 u104 104),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3049 127),Z7032,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z390,(R Z4284 u86 86),Z390,Z390⟩,⟨Z1394,(R Z5401 u86 86),Z1394,Z1394⟩,⟨(R u38 Z2357 38),Z6460,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3224,Z7178,Z3224,Z3224⟩⟩,⟨⟨(R u108 Z607 108),Z4644,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1659,Z5834,Z1659,Z1659⟩,⟨(R u49 Z2543 49),Z6691,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,Z7333,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4878,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1939 38),Z6051,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2806,(R Z6887 u88 88),Z2806,Z2806⟩,⟨Z3697,(R Z7660 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z194,Z4042,Z194,Z194⟩,⟨Z1185,(R Z5101 u78 78),Z1185,Z1185⟩,⟨(R u108 Z2218 108),(R Z6240 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3101,Z7052,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z447 65),Z4328,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1410 26),Z5458,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2395 u102 102),Z6555,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3254 127),(R Z7203 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,Z4694,Z689,Z689⟩,⟨Z1782,Z5883,Z1782,Z1782⟩,⟨(R u113 Z2575 113),(R Z6717 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3540,Z7411,Z3540,Z3540⟩⟩,⟨⟨(R u20 Z925 20),(R Z4916 u78 78),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z2025 u104 104),Z6100,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u120 (R (R Z2909 u88 88) u104 104) 120),(R Z6918 u88 88),(R u120 (R (R Z2909 u88 88) u104 104) 120),(R u120 (R (R Z2909 u88 88) u104 104) 120)⟩,⟨Z3758,Z7758,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27236 ok27236)
