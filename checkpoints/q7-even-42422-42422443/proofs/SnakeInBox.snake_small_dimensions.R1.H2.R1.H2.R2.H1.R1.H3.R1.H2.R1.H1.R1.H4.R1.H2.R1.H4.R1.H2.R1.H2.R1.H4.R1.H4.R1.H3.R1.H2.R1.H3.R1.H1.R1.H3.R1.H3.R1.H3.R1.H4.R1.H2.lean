import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s21141 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117660831318102) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 1008923970718318656) (lf 1400875) (lf 1400875)) (node (lf 51133264076883) (lf 7969741112153366380552) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846119099) (lf 9002984000946279481426) (lf 16846119099) (lf 16846119099))) (node (node (lf 5033271307) (lf 117653516222488) (lf 5033271307) (lf 5033271307)) (node (lf 64325524299797) (lf 972882532000006152) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510321755) (lf 81367887282196) (lf 6510321755) (lf 6510321755)) (lf 3277077)) (node (node (lf 85771907383428) (lf 900818886352863272) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064504349) (lf 122608834625572) (lf 33539064504349) (lf 33539064504349)) (node (lf 8929278100447367282850) (lf 1062950674377408548) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063)) (node (node (lf 990878240020267148) (lf 900818886352961588) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13490512069) (lf 115461539381308) (lf 13490512069) (lf 13490512069)) (node (lf 16577896691) (lf 9002893911361545863218) (lf 16577896691) (lf 16577896691)) (lf 102265520603176))) (node (node (node (lf 1597579) (lf 98959536488472) (lf 1597579) (lf 1597579)) (node (lf 25841409253391) (lf 8265105225299742343240) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045637) (lf 1062924286098374664) (lf 64327672045637) (lf 64327672045637)) (lf 141304224719085)) (node (node (lf 10537246859) (lf 810733698323693596) (lf 10537246859) (lf 10537246859)) (node (lf 31339772698647) (lf 882810539720867852) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820701) (lf 7231952420594004721684) (lf 6241820701) (lf 6241820701)) (lf 3490079)) (node (node (lf 31337759285257) (lf 109955995140136) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564855) (lf 1004410480183771174) (lf 1564855) (lf 1564855)) (node (lf 13208400242012120989734) (lf 990910671452045348) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342691)) (node (node (lf 1564827) (lf 1135006070466052148) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 1004423676336767044) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549875) (lf 8117450199120411656248) (lf 16980549875) (lf 16980549875)) (lf 119857706909742))) (node (node (node (lf 13221568645) (lf 927840484519739416) (lf 13221568645) (lf 13221568645)) (node (lf 133602945179827) (lf 1135024762163740756) (lf 133602945179827) (lf 133602945179827)) (node (lf 53332287348821) (lf 882782497342259212) (lf 53332287348821) (lf 53332287348821)) (lf 2105567)) (node (node (lf 1171593) (lf 8264979100320919928860) (lf 1171593) (lf 1171593)) (node (lf 9076653868811560468630) (lf 860278798225293332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 8117450179329202356244) (lf 778319) (lf 778319)) (lf 3522863)) (node (node (lf 10537361555) (lf 138546787287080) (lf 10537361555) (lf 10537361555)) (node (lf 5704851525) (lf 990896932791222314) (lf 5704851525) (lf 5704851525)) (node (lf 7449960491) (lf 8117396146029278461990) (lf 7449960491) (lf 7449960491)) (lf 3416479)) (node (node (lf 15100813469) (lf 900819988549009462) (lf 15100813469) (lf 15100813469)) (node (lf 892941) (lf 990907379560972370) (lf 892941) (lf 892941)) (node (lf 16577781975) (lf 1098986069003108412) (lf 16577781975) (lf 16577781975)) (lf 1008913531129298998))) (node (node (node (lf 13355901063) (lf 109955995140120) (lf 13355901063) (lf 13355901063)) (node (lf 31339638579221) (lf 1004384089891045384) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825607806998102042) (lf 7969876222341210996748) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 8657838145)) (node (node (lf 14161207443) (lf 981870486714220572) (lf 14161207443) (lf 14161207443)) (node (lf 33539064487979) (lf 972882532805312532) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 882796790993436708) (lf 942187) (lf 942187)) (lf 3408193)) (node (node (lf 85837127537679366701088780) (lf 7516717102) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489772093634) (lf 1004410481391730744) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484325) (lf 9003001991155533185062) (lf 16980484325) (lf 16980484325)) (lf 10939662360)) (node (node (lf 1368103) (lf 1008908578629353530) (lf 1368103) (lf 1368103)) (node (lf 7583948873) (lf 6789032397843495747592) (lf 7583948873) (lf 7583948873)) (node (lf 1777849) (lf 8707773037675025088580) (lf 1777849) (lf 1777849)) (lf 963880284506996808)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123158389456992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 123152819290176) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 51132995625029) (lf 9002812823478508863496) (lf 51132995625029) (lf 51132995625029)) (lf 70926889558077)) (node (node (lf 9597722763) (lf 1008923970718318616) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593222676) (lf 1062972116733624328) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 68725718605909) (lf 747678906030800916) (lf 68725718605909) (lf 68725718605909)) (lf 3408153)) (node (node (lf 98966516703364) (lf 98963563118632) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723839311925) (lf 122610042732580) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693605) (lf 120952453562404) (lf 7315693605) (lf 7315693605)) (lf 3391835)) (node (node (lf 270351) (lf 1135006070465888308) (lf 270351) (lf 270351)) (node (lf 14564270277) (lf 120959097602108) (lf 14564270277) (lf 14564270277)) (node (lf 16577880275) (lf 8117540267814424346674) (lf 16577880275) (lf 16577880275)) (lf 119859854393384))) (node (node (node (lf 1089541) (lf 109955994943512) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852366) (lf 981894677446475848) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400518164) (lf 8707745983091911983112) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1153060609606975724)) (node (node (lf 1155205) (lf 810733699129049116) (lf 1155205) (lf 1155205)) (node (lf 93694038668630720082395158) (lf 945860934504169484) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709890977949) (lf 8707691946493453205524) (lf 123709890977949) (lf 123709890977949)) (lf 3260709)) (node (node (lf 84626873552489231146975240) (lf 7516717096) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 96718788228421268288241696) (lf 972882534013272102) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892519) (lf 765703200144965670) (lf 1892519) (lf 1892519)) (lf 3375473)) (node (node (lf 1826967) (lf 9298140896832749518900) (lf 1826967) (lf 1826967)) (node (lf 614413) (lf 1099000917779185732) (lf 614413) (lf 614413)) (node (lf 16980549813) (lf 7969903268128231079992) (lf 16980549813) (lf 16980549813)) (lf 13087146030))) (node (node (node (lf 882786900221427845) (lf 98963563118616) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 102816619585683) (lf 138546787516500) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287348761) (lf 7969741114352389636108) (lf 53332287348761) (lf 53332287348761)) (lf 2056415)) (node (node (lf 87970460827784) (lf 85767544635420) (lf 87970460827784) (lf 87970460827784)) (node (lf 31339772813337) (lf 1004400583371014164) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827023) (lf 7969903248337021779988) (lf 1827023) (lf 1827023)) (lf 3424565)) (node (node (lf 12550627475) (lf 1008926169741606952) (lf 12550627475) (lf 12550627475)) (node (lf 1026930679425286276) (lf 122607492366386) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846266603) (lf 909818389160493094) (lf 16846266603) (lf 16846266603)) (lf 3383707)) (node (node (lf 319523) (lf 1008906379606097974) (lf 319523) (lf 319523)) (node (lf 7315628045) (lf 1099000918718709842) (lf 7315628045) (lf 7315628045)) (node (lf 16577896633) (lf 1062960569982206012) (lf 16577896633) (lf 16577896633)) (lf 102265520652346))) (node (node (node (lf 40134926082057) (lf 7516717080) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325524299827) (lf 1004393985495842824) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139083) (lf 7969903243938975268876) (lf 138003542139083) (lf 138003542139083)) (lf 3162371)) (node (node (lf 1220629) (lf 8265105201110486532124) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 1062972117538930708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 1062940778772611108) (lf 1990885) (lf 1990885)) (lf 3522881)) (node (node (lf 85837127663781805736230924) (lf 1008923970718318638) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489704943750) (lf 1004413779926663224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927727) (lf 882798990016872490) (lf 7449927727) (lf 7449927727)) (lf 810737553593761820)) (node (node (lf 30239724199943) (lf 109956800512064) (lf 30239724199943) (lf 30239724199943)) (node (lf 925793) (lf 666607514057605128) (lf 925793) (lf 925793)) (node (lf 8389615723) (lf 9002956971651933814852) (lf 8389615723) (lf 8389615723)) (lf 1135017068199903304)))) (node (node (node (node (lf 1335429) (lf 819740897712504856) (lf 1335429) (lf 1335429)) (node (lf 15772115115) (lf 8043708267617806041160) (lf 15772115115) (lf 15772115115)) (node (lf 46734814781461) (lf 8117396129536604045320) (lf 46734814781461) (lf 46734814781461)) (lf 68726792364093)) (node (node (lf 11476787339) (lf 1135030259721961496) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 1004384090159480844) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605853) (lf 8117315071340380995604) (lf 68725718605853) (lf 68725718605853)) (lf 3522841)) (node (node (lf 3691175955) (lf 1008906378532012072) (lf 3691175955) (lf 3691175955)) (node (lf 11658900736126696767540) (lf 860280998456541222) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1941733) (lf 909834881834975268) (lf 1941733) (lf 1941733)) (lf 3318163)) (node (node (lf 86441664369572614215221262) (lf 900818889037381684) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 972888033719779464) (lf 1004411581708681284) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16309182643) (lf 882806686598266936) (lf 16309182643) (lf 16309182643)) (lf 13087146024))) (node (node (node (lf 4630585349) (lf 7516520472) (lf 4630585349) (lf 4630585349)) (node (lf 32439284424723) (lf 1008919572671791182) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311441748119) (lf 8117540244724680163336) (lf 119311441748119) (lf 119311441748119)) (lf 1153060609204256988)) (node (node (lf 3154239495) (lf 810733702350274588) (lf 3154239495) (lf 3154239495)) (node (lf 101717107957911) (lf 990896930777956364) (lf 101717107957911) (lf 101717107957911)) (node (lf 123160135155868) (lf 909808493555843092) (lf 123160135155868) (lf 123160135155868)) (lf 3424553)) (node (node (lf 84628054252200188107194376) (lf 1008916274136809512) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 565315) (lf 1098983323579875366) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 801731997163995174) (lf 16577781927) (lf 16577781927)) (lf 3277173)) (node (node (lf 1318945) (lf 837769590544482358) (lf 1318945) (lf 1318945)) (node (lf 7315628107) (lf 1004418179181199434) (lf 7315628107) (lf 7315628107)) (node (lf 7986798647) (lf 9002983986652628320312) (lf 7986798647) (lf 7986798647)) (lf 107214463991860))) (node (node (node (lf 4765048839) (lf 100061195714584) (lf 4765048839) (lf 4765048839)) (node (lf 6863008549520194945170) (lf 9298167939321234718810) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287234073) (lf 7231952416195958210572) (lf 53332287234073) (lf 53332287234073)) (lf 2023615)) (node (node (lf 3422773267) (lf 1134992876326354972) (lf 3422773267) (lf 3422773267)) (node (lf 35737953542185) (lf 122605479100436) (lf 35737953542185) (lf 35737953542185)) (node (lf 106390194929471084095537184) (lf 9002956945263654748180) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3506487)) (node (node (lf 8043618171440365453450) (lf 138546787516456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834058006599) (lf 1004418177570586674) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943787) (lf 7748515307749944885286) (lf 16040943787) (lf 16040943787)) (lf 10939121688)) (node (node (lf 1400995) (lf 102262098100282) (lf 1400995) (lf 1400995)) (node (lf 1071978770998051014) (lf 1098997069152944216) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2105589) (lf 1062970465587003452) (lf 2105589) (lf 2105589)) (lf 109962102112320))) (node (node (node (lf 79791760605869319544422404) (lf 963880277192015896) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 33538930286629) (lf 105012487749640) (lf 33538930286629) (lf 33538930286629)) (node (lf 120410684874907) (lf 9002956940865608237068) (lf 120410684874907) (lf 120410684874907)) (lf 3178761)) (node (node (lf 29139004465157) (lf 1008892085954936860) (lf 29139004465157) (lf 29139004465157)) (node (lf 855786745484361882) (lf 122606686879780) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990887) (lf 97860561813540) (lf 1990887) (lf 1990887)) (lf 3260741)) (node (node (lf 88521223348365) (lf 819754093865517108) (lf 88521223348365) (lf 88521223348365)) (node (lf 40136939708425) (lf 1004421476508172344) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407344877774) (lf 9002893906963499352106) (lf 131407344877774) (lf 131407344877774)) (lf 89620667334684)) (node (node (lf 126456052375714) (lf 1135017065582231616) (lf 126456052375714) (lf 126456052375714)) (node (lf 63228026183699) (lf 7748299118475156291592) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599027) (lf 8707854102468317904964) (lf 16980599027) (lf 16980599027)) (lf 113262784806990)))) (node (node (node (node (lf 1335431) (lf 85767544340504) (lf 1335431) (lf 1335431)) (node (lf 1941675) (lf 963880277192114248) (lf 1941675) (lf 1941675)) (node (lf 51133264076821) (lf 891787497708158984) (lf 51133264076821) (lf 51133264076821)) (lf 114852675792886373586534460)) (node (node (lf 13624500363) (lf 85767544438812) (lf 13624500363) (lf 13624500363)) (node (lf 134152566751380) (lf 860280996711710732) (lf 134152566751380) (lf 134152566751380)) (node (lf 8389402717) (lf 801722101559345172) (lf 8389402717) (lf 8389402717)) (lf 3490077)) (node (node (lf 12282159239) (lf 102260219002920) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 1004403883113906214) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 1098986069003108388) (lf 15906676933) (lf 15906676933)) (lf 3490145)) (node (node (lf 1564833) (lf 927840486801653812) (lf 1564833) (lf 1564833)) (node (lf 1053962173398212802) (lf 1004418178778546244) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727329169461) (lf 1098979471933276216) (lf 68727329169461) (lf 68727329169461)) (lf 102265520603182))) (node (node (node (lf 2483200005) (lf 819754091852234776) (lf 2483200005) (lf 2483200005)) (node (lf 92487031301390908245950482) (lf 9298167932724164952142) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571222) (lf 666609714691473420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 115457138689183988937637950)) (node (node (lf 1695887) (lf 837755296893321244) (lf 1695887) (lf 1695887)) (node (lf 7010591510958326464662) (lf 1098983321835044876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138553499295900) (lf 1098959680723976212) (lf 138553499295900) (lf 138553499295900)) (lf 3260715)) (node (node (lf 3959660571) (lf 113257214492712) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 93464864194602) (lf 1630403) (lf 1630403)) (node (lf 15436906696) (lf 9002812839971183280166) (lf 15436906696) (lf 15436906696)) (lf 3449251)) (node (node (lf 4362346521) (lf 1008906378532094006) (lf 4362346521) (lf 4362346521)) (node (lf 892997) (lf 1062972121162809418) (lf 892997) (lf 892997)) (node (lf 2023639) (lf 945863679390810172) (lf 2023639) (lf 2023639)) (lf 837769597188259894))) (node (node (node (lf 13355786375) (lf 102258876825624) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 107764958093380) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123159866687688) (lf 8707691942095406694412) (lf 123159866687688) (lf 123159866687688)) (lf 8658067569)) (node (node (lf 10403094675) (lf 900805694897848348) (lf 10403094675) (lf 10403094675)) (node (lf 11511056563710617616424) (lf 909832138022010900) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1153045214564941984) (lf 8707854076080038838292) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506491)) (node (node (lf 33537319477261) (lf 1135006070465789998) (lf 33537319477261) (lf 33537319477261)) (node (lf 127007486189767) (lf 1099000916571226162) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941613) (lf 7748542329347709157414) (lf 1941613) (lf 1941613)) (lf 117658683621400)) (node (node (lf 10773348927599102173218) (lf 9298059835337991585850) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 647241) (lf 1099008064269221996) (lf 647241) (lf 647241)) (node (lf 16443449529) (lf 9002902928456405270596) (lf 16443449529) (lf 16443449529)) (lf 13087146048))) (node (node (node (lf 109960357789828) (lf 113255335444504) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864357) (lf 1004411577682149384) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029609626) (lf 8707854071681992327180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326217)) (node (node (lf 83418980840616371454885892) (lf 123151745138728) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227823600260169882) (lf 12818284580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 101159096746020) (lf 1925315) (lf 1925315)) (lf 3342663)) (node (node (lf 720662262378037388) (lf 837768492375031860) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5973286981) (lf 1099000916973879352) (lf 5973286981) (lf 5973286981)) (node (lf 7852679219) (lf 972875381952970802) (lf 7852679219) (lf 7852679219)) (lf 89620667564060)) (node (node (lf 22542605918217) (lf 119852807913536) (lf 22542605918217) (lf 22542605918217)) (node (lf 981902380672499858) (lf 972852292208590856) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315739) (lf 8117540281008563880010) (lf 16846315739) (lf 16846315739)) (lf 123158389325908))))) (node (node (node (node (node (lf 155653) (lf 119859854573658) (lf 155653) (lf 155653)) (node (lf 32438747488267) (lf 117655261069376) (lf 32438747488267) (lf 32438747488267)) (node (lf 48933972369477) (lf 8707610875103090622472) (lf 48933972369477) (lf 48933972369477)) (node (lf 9298289549712696230074) (lf 9003002015344788996178) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2885902347) (lf 123151745450008) (lf 2885902347) (lf 2885902347)) (node (lf 64324987297813) (lf 1004421473286946824) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725987057755) (lf 882786895388770324) (lf 68725987057755) (lf 68725987057755)) (lf 3293461)) (node (node (lf 98966516703378) (lf 98961684070440) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723570860085) (lf 122609103093796) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 1098979471933243428) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 990879889489035404) (lf 98961684168756) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14564270279) (lf 122609640030268) (lf 14564270279) (lf 14564270279)) (node (lf 16846332147) (lf 9002902918560800620594) (lf 16846332147) (lf 16846332147)) (lf 10939269160))) (node (node (node (lf 1335443) (lf 100059182333976) (lf 1335443) (lf 1335443)) (node (lf 61026049810471) (lf 963880278936961096) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995510293) (lf 7305793433487435923464) (lf 51132995510293) (lf 51132995510293)) (lf 141304224653533)) (node (node (lf 1155211) (lf 837755296490569756) (lf 1155211) (lf 1155211)) (node (lf 65424767508519) (lf 1004410478438940684) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718556701) (lf 7453313349478921994260) (lf 68725718556701) (lf 68725718556701)) (lf 3178789)) (node (node (lf 48929945329673) (lf 5637668904) (lf 48929945329673) (lf 48929945329673)) (node (lf 70922862567481) (lf 909832139229970470) (lf 70922862567481) (lf 70922862567481)) (node (lf 1958119) (lf 1098997064119549988) (lf 1958119) (lf 1958119)) (lf 3539303)) (node (node (lf 1826971) (lf 8265105214304626065460) (lf 1826971) (lf 1826971)) (node (lf 614469) (lf 1062957277017636932) (lf 614469) (lf 614469)) (node (lf 16443662517) (lf 8707746009480191049784) (lf 16443662517) (lf 16443662517)) (lf 123156241842222))) (node (node (node (lf 10000375941) (lf 98961684070424) (lf 10000375941) (lf 10000375941)) (node (lf 102816485367955) (lf 1008926169741606996) (lf 102816485367955) (lf 102816485367955)) (node (lf 48934106603593) (lf 909804095509135372) (lf 48934106603593) (lf 48934106603593)) (lf 2105535)) (node (node (lf 1155209) (lf 837755300114546716) (lf 1155209) (lf 1155209)) (node (lf 1515577) (lf 1004393986301149204) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 8707745989688981749780) (lf 1843423) (lf 1843423)) (lf 3162419)) (node (node (lf 10537361547) (lf 981902372551442472) (lf 10537361547) (lf 10537361547)) (node (lf 97926681115941660810297348) (lf 1098983323848310826) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8255266859) (lf 8707691956389057855526) (lf 8255266859) (lf 8255266859)) (lf 3506557)) (node (node (lf 1843361) (lf 1008906378532257846) (lf 1843361) (lf 1843361)) (node (lf 7315628101) (lf 1062964973599031378) (lf 7315628101) (lf 7315628101)) (node (lf 16577781943) (lf 972886377069330492) (lf 16577781943) (lf 16577781943)) (lf 100066497790006))) (node (node (node (lf 13356032135) (lf 5637668888) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864371) (lf 105012487553032) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 8117450174931155845132) (lf 121510733439179) (lf 121510733439179)) (lf 2105597)) (node (node (lf 12013756563) (lf 1008892084881096732) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 1004421474092253204) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 909818389160312868) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440961)) (node (node (lf 85837127663781805736280084) (lf 1008916274136809518) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7896134315035445444742) (lf 891817741928415288) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 138554371817700) (lf 801734196187250730) (lf 138554371817700) (lf 138554371817700)) (lf 13087146008)) (node (node (lf 30239724216359) (lf 9298167921729048674362) (lf 30239724216359) (lf 30239724216359)) (node (lf 7584096335) (lf 630578718649188360) (lf 7584096335) (lf 7584096335)) (node (lf 1153056760913395896) (lf 7969939303522319876164) (lf 1153056760913395896) (lf 1153056760913395896)) (lf 1008916278633300040)))) (node (node (node (node (lf 1106053) (lf 1135030262339436640) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 1135030259721961536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327672045651) (lf 828737102253850632) (lf 64327672045651) (lf 64327672045651)) (lf 70926889492541)) (node (node (lf 10403029131) (lf 117655261069336) (lf 10403029131) (lf 10403029131)) (node (lf 101716973740181) (lf 1098983321566609416) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398294557) (lf 7231871355800711905300) (lf 51133398294557) (lf 51133398294557)) (lf 3424537)) (node (node (lf 1237015) (lf 837769590141796392) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 129755190755364) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 129749620326436) (lf 7852564549) (lf 7852564549)) (lf 3440987)) (node (node (lf 221207) (lf 7600959377255090946100) (lf 221207) (lf 221207)) (node (lf 119310502109321) (lf 129755190755388) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577880243) (lf 9002983983354093436978) (lf 16577880243) (lf 16577880243)) (lf 123156241842216))) (node (node (node (lf 872488965) (lf 5637472280) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594819598) (lf 1008916275210747976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 9002893888271801679880) (lf 48934106587207) (lf 48934106587207)) (lf 1153060609606975708)) (node (node (lf 1286285) (lf 7379508363183486566428) (lf 1286285) (lf 1286285)) (node (lf 93696104730989123407855638) (lf 1004418175020449804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 9002839851673342902292) (lf 139103053766813) (lf 139103053766813)) (lf 3309861)) (node (node (lf 84628054252200188107210772) (lf 138546787123240) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806492703664705601568) (lf 1004421475300212774) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911047) (lf 7453250308979743342630) (lf 16040911047) (lf 16040911047)) (lf 3457393)) (node (node (lf 1564815) (lf 1008905280094470196) (lf 1564815) (lf 1564815)) (node (lf 6241738821) (lf 1004413780866187334) (lf 6241738821) (lf 6241738821)) (node (lf 16443547829) (lf 8707773031077955321912) (lf 16443547829) (lf 16443547829)) (lf 138549404860462))) (node (node (node (lf 1105927) (lf 1135006070465789976) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 1008923971792142422) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106505241) (lf 765688906493804556) (lf 48934106505241) (lf 48934106505241)) (lf 2056383)) (node (node (lf 1204243) (lf 981870486714056732) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 860288693830090772) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 7969939277134040809492) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 14698111123) (lf 119854284357672) (lf 14698111123) (lf 14698111123)) (node (lf 1026930679425286276) (lf 882810542271004722) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726091) (lf 972868784883204134) (lf 15906726091) (lf 15906726091)) (lf 3506559)) (node (node (lf 352291) (lf 900822184887844922) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 990910678095855704) (lf 1695823) (lf 1695823)) (node (lf 2023641) (lf 1098993765584617532) (lf 2023641) (lf 2023641)) (lf 1008908582051905594))) (node (node (node (lf 9740061028098481635332) (lf 138546787123224) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 29140480991253) (lf 1004400582565707784) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 8117477196528920117260) (lf 121510733373595) (lf 121510733373595)) (lf 3187075)) (node (node (lf 29139004497941) (lf 963856089681149980) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816351084699) (lf 1098983322371915796) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 1098969576328445988) (lf 1876163) (lf 1876163)) (lf 3547567)) (node (node (lf 86322065875085) (lf 123152819290158) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646665) (lf 945860937456959544) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 972870983906459690) (lf 7449731119) (lf 7449731119)) (lf 819744752848519196)) (node (node (lf 56628540203047) (lf 981894675969933376) (lf 56628540203047) (lf 56628540203047)) (node (lf 7584096329) (lf 6789068426640514777096) (lf 7584096329) (lf 7584096329)) (node (lf 8389615707) (lf 8117540277710028996676) (lf 8389615707) (lf 8389615707)) (lf 1008919577168183374)))) (node (node (node (node (lf 1597573) (lf 837755296490422296) (lf 1597573) (lf 1597573)) (node (lf 15771984011) (lf 8265069196502723313736) (lf 15771984011) (lf 15771984011)) (node (lf 64327135158293) (lf 8707691939896383438856) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792889672658419772)) (node (node (lf 13624270987) (lf 810733698323644444) (lf 13624270987) (lf 13624270987)) (node (lf 101167217918100) (lf 105012755988492) (lf 101167217918100) (lf 101167217918100)) (node (lf 6510321749) (lf 8707610881700160389140) (lf 6510321749) (lf 6510321749)) (lf 3277083)) (node (node (lf 5838921751) (lf 100063074762792) (lf 5838921751) (lf 5838921751)) (node (lf 11658900734477227950108) (lf 860285396503117862) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 2007269) (lf 945863679390810148) (lf 2007269) (lf 2007269)) (lf 3375457)) (node (node (lf 1319067) (lf 9298059832039456702516) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 909834889686761540) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 972878680487854136) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 138549404860456))) (node (node (node (lf 1409392645) (lf 138546786926616) (lf 1409392645) (lf 1409392645)) (node (lf 63225878470707) (lf 113257214541902) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441649815) (lf 8707836055084459556872) (lf 119311441649815) (lf 119311441649815)) (lf 1056887)) (node (node (lf 5301985295) (lf 9297969746852769595420) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 1004423672578670604) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520860) (lf 972858889278554132) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3457321)) (node (node (lf 1269787) (lf 109958679560232) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 1099000915765919782) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 7453286337776762372134) (lf 15503777959) (lf 15503777959)) (lf 3309941)) (node (node (lf 2214830105) (lf 837769591886659638) (lf 2214830105) (lf 2214830105)) (node (lf 6241738765) (lf 972888583004946506) (lf 6241738765) (lf 6241738765)) (node (lf 7986667575) (lf 8707854095871248138296) (lf 7986667575) (lf 7986667575)) (lf 1008905283517022260))) (node (node (node (lf 9597689991) (lf 1008906378532012056) (lf 9597689991) (lf 9597689991)) (node (lf 8929061901273753084066) (lf 1135030259722092640) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15101272279) (lf 7453313345080875483148) (lf 15101272279) (lf 15101272279)) (lf 1958111)) (node (node (lf 5570256915) (lf 7600959364060951412764) (lf 5570256915) (lf 5570256915)) (node (lf 35737953542169) (lf 882810540257738772) (lf 35737953542169) (lf 35737953542169)) (node (lf 141302345474265) (lf 8117540251321749930004) (lf 141302345474265) (lf 141302345474265)) (lf 3211577)) (node (node (lf 1286173) (lf 837768490630152238) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 972882534818578482) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250187) (lf 7969876236634862157862) (lf 16846250187) (lf 16846250187)) (lf 109964249595928)) (node (node (lf 1466531) (lf 1135009369000771642) (lf 1466531) (lf 1466531)) (node (lf 999912930287337614) (lf 1099000919121363032) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248985273) (lf 1098999263142838332) (lf 17248985273) (lf 17248985273)) (lf 113262784528448))) (node (node (node (lf 9740205152083657170948) (lf 1008916274136809496) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 33538930286613) (lf 122604673794056) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003407790235) (lf 8117540246923703418892) (lf 138003407790235) (lf 138003407790235)) (lf 3211529)) (node (node (lf 46732801187861) (lf 9298167905236374257692) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998078634) (lf 122607492284452) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892547) (lf 972875381952888868) (lf 1892547) (lf 1892547)) (lf 3293509)) (node (node (lf 121506840682645) (lf 9297978767246163886132) (lf 121506840682645) (lf 121506840682645)) (node (lf 5973286983) (lf 1062954527768805432) (lf 5973286983) (lf 5973286983)) (node (lf 1657395039200723052) (lf 8117540263416377835562) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 981874339434151964)) (node (node (lf 126455045701766) (lf 1008919572671742016) (lf 126455045701766) (lf 126455045701766)) (node (lf 102158438002440724053245970) (lf 9002677715489687502856) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599019) (lf 9003002007648207601732) (lf 16980599019) (lf 16980599019)) (lf 117660831105108)))) (node (node (node (node (lf 1597575) (lf 1008892084880637976) (lf 1597575) (lf 1597575)) (node (lf 15906201741) (lf 1008916274136907848) (lf 15906201741) (lf 15906201741)) (node (lf 64327403610181) (lf 909801896486076424) (lf 64327403610181) (lf 64327403610181)) (lf 139105067245805)) (node (node (lf 7453250302387237781643) (lf 1008892084880736284) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134152768102548) (lf 860285394758287372) (lf 134152768102548) (lf 134152768102548)) (node (lf 6510321693) (lf 7748434233061047418900) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 14429642887) (lf 1008908577555300392) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 105014501015590) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 972886377069330468) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 1826977) (lf 963869282075836468) (lf 1826977) (lf 1826977)) (node (lf 981897982089117834) (lf 972885284470063172) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724936101522781798452) (lf 7453367412465659838520) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 10939269166))) (node (node (node (lf 4630683653) (lf 837768490630152216) (lf 4630683653) (lf 4630683653)) (node (lf 92487031319405306755432466) (lf 1135020364117442638) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061472918) (lf 7231790286609372577804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105595)) (node (node (lf 13892706443) (lf 7379535384781250838556) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 1099000914021089292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 7305793440084505690132) (lf 794719) (lf 794719)) (lf 3309867)) (node (node (lf 6107144219) (lf 117653516222504) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 882810541734133802) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 828753594928267302) (lf 1925227) (lf 1925227)) (lf 3187075)) (node (node (lf 6509830169) (lf 100063074844726) (lf 6509830169) (lf 6509830169)) (node (lf 565261) (lf 1098989372571549770) (lf 565261) (lf 565261)) (node (lf 2023607) (lf 972885277557686332) (lf 2023607) (lf 2023607)) (lf 100066497396790))) (node (node (node (lf 11208351879) (lf 102260219002904) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 118760074371160) (lf 1482805) (lf 1482805)) (node (lf 104575551798932480008470554) (lf 1098955282677465100) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 8658067553)) (node (node (lf 12013707411) (lf 9298059818845317169180) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 1004413777510744084) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564909216) (lf 9003001981259928535060) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3277117)) (node (node (lf 33537050976269) (lf 102260219002926) (lf 33537050976269) (lf 33537050976269)) (node (lf 113812943986823) (lf 105015708975160) (lf 113812943986823) (lf 113812943986823)) (node (lf 8389533805) (lf 8707773021182350671910) (lf 8389533805) (lf 8389533805)) (lf 117660831105048)) (node (node (lf 10773348921001831055364) (lf 963872580610719802) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 794703) (lf 1099008066416705644) (lf 794703) (lf 794703)) (node (lf 2105561) (lf 7748542345840383574084) (lf 2105561) (lf 2105561)) (lf 138549404860480))) (node (node (node (lf 1138699) (lf 963883575726948376) (lf 1138699) (lf 1138699)) (node (lf 64325255864341) (lf 1004413776705437704) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956382669815962) (lf 9003074034455920082956) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457291)) (node (node (lf 99516339626131) (lf 819754091852234792) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738222026805) (lf 14965768228) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925283) (lf 882806686598234148) (lf 1925283) (lf 1925283)) (lf 3162451)) (node (node (lf 8117288054694580748428) (lf 8264979113515059462196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4899512329) (lf 107764957872188) (lf 4899512329) (lf 4899512329)) (node (lf 7986896947) (lf 990889780730888242) (lf 7986896947) (lf 7986896947)) (lf 107212853608476)) (node (node (lf 31338833174537) (lf 123151745450048) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089988771729391762) (lf 1062924286098178056) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846315707) (lf 8707836091368343273546) (lf 16846315707) (lf 16846315707)) (lf 13087146068))))) (node (node (node (node (node (lf 155655) (lf 1135026963804553306) (lf 155655) (lf 155655)) (node (lf 58827831894059) (lf 1008926169741606976) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327403610195) (lf 9002758780282980319240) (lf 64327403610195) (lf 64327403610195)) (node (lf 2072701) (lf 8707854113463434182744) (lf 2072701) (lf 2072701))) (node (node (lf 5033517067) (lf 7516880920) (lf 5033517067) (lf 5033517067)) (node (lf 93089501971846011145191444) (lf 990896930509520904) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 53332555816989) (lf 945837291111481364) (lf 53332555816989) (lf 53332555816989)) (lf 3326229)) (node (node (lf 98966046916740) (lf 963869282075574312) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570860061) (lf 122609640030244) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 111055640952868) (lf 7852630117) (lf 7852630117)) (lf 3539287)) (node (node (lf 270363) (lf 1008905279020466228) (lf 270363) (lf 270363)) (node (lf 119310502125705) (lf 118760074313788) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443662547) (lf 9002920932959310135346) (lf 16443662547) (lf 16443662547)) (lf 113262784528424))) (node (node (node (lf 1597587) (lf 102258474024984) (lf 1597587) (lf 1597587)) (node (lf 61026049810447) (lf 9298122893429356281928) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327672045589) (lf 7748515291257270468616) (lf 64327672045589) (lf 64327672045589)) (lf 139104664527069)) (node (node (lf 10537246859) (lf 6715425576528734748700) (lf 10537246859) (lf 10537246859)) (node (lf 30239992635415) (lf 909832137485139980) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369885) (lf 7748461254658811691028) (lf 8389369885) (lf 8389369885)) (lf 3195173)) (node (node (lf 48932092846101) (lf 117653516058664) (lf 48932092846101) (lf 48932092846101)) (node (lf 11806208975238779568160) (lf 945860936248999974) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 2023655) (lf 1098999263142838308) (lf 2023655) (lf 2023655)) (lf 3244397)) (node (node (lf 1237135) (lf 963869283820683316) (lf 1237135) (lf 1237135)) (node (lf 761931) (lf 1062972120760156228) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 9002893914660080746552) (lf 139104664576181) (lf 139104664576181)) (lf 123158389325870))) (node (node (node (lf 13221601413) (lf 963869282075574296) (lf 13221601413) (lf 13221601413)) (node (lf 133603213615283) (lf 123152819290196) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106603545) (lf 1062926485121433612) (lf 48934106603545) (lf 48934106603545)) (lf 2056439)) (node (node (lf 1319053) (lf 9297996768450533867548) (lf 1319053) (lf 1319053)) (node (lf 35737953558581) (lf 860280997248581652) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827035) (lf 9002893894868871446548) (lf 1827035) (lf 1827035)) (lf 3227955)) (node (node (lf 12550643867) (lf 1008923970718318632) (lf 12550643867) (lf 12550643867)) (node (lf 125357748953282) (lf 1004403883919212594) (lf 125357748953282) (lf 125357748953282)) (node (lf 7181262891) (lf 9002839861568947552294) (lf 7181262891) (lf 7181262891)) (lf 3539325)) (node (node (lf 1335331) (lf 8265105215404137693238) (lf 1335331) (lf 1335331)) (node (lf 6241689613) (lf 1062972121699680338) (lf 6241689613) (lf 6241689613)) (node (lf 16577650871) (lf 972888576092618812) (lf 16577650871) (lf 16577650871)) (lf 107214598438966))) (node (node (node (lf 7305658333200028598407) (lf 117653516058648) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538661834789) (lf 122604673597448) (lf 33538661834789) (lf 33538661834789)) (node (lf 138003542139091) (lf 8707745985290935238668) (lf 138003542139091) (lf 138003542139091)) (lf 17249050849)) (node (node (lf 14161240211) (lf 85769423847452) (lf 14161240211) (lf 14161240211)) (node (lf 67623924949035) (lf 990896931314827284) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 972868784883023908) (lf 1892581) (lf 1892581)) (lf 3473729)) (node (node (lf 85837127663781805736280076) (lf 109958679560238) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486430125394151096454) (lf 1004411580903374904) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 828755793951522858) (lf 1957999) (lf 1957999)) (lf 89620666974236)) (node (node (lf 25841275035655) (lf 1135009369001164858) (lf 25841275035655) (lf 25841275035655)) (node (lf 794697) (lf 7231754255613330292744) (lf 794697) (lf 794697)) (node (lf 2056315) (lf 8117513256112264724548) (lf 2056315) (lf 2056315)) (lf 109962102440008)))) (node (node (node (node (lf 1138821) (lf 138549404860528) (lf 1138821) (lf 1138821)) (node (lf 10994736881380117200906) (lf 138546787516480) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132995624981) (lf 7231952413996934955016) (lf 51132995624981) (lf 51132995624981)) (lf 68727329366077)) (node (node (lf 11476770955) (lf 1135024762163740696) (lf 11476770955) (lf 11476770955)) (node (lf 134702591025331) (lf 1099000913752653832) (lf 134702591025331) (lf 134702591025331)) (node (lf 8389369947) (lf 7748380189865518874644) (lf 8389369947) (lf 8389369947)) (lf 3473689)) (node (node (lf 3691192343) (lf 100059853537320) (lf 3691192343) (lf 3691192343)) (node (lf 68723570810909) (lf 129757338239012) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 134148203708452) (lf 7852564517) (lf 7852564517)) (lf 3490139)) (node (node (lf 221199) (lf 900818887158333492) (lf 221199) (lf 221199)) (node (lf 13490495625) (lf 134153237332028) (lf 13490495625) (lf 13490495625)) (node (lf 16846315731) (lf 9003001997752602951730) (lf 16846315731) (lf 16846315731)) (lf 123158389325864))) (node (node (node (lf 1409359877) (lf 117653515862040) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 9298167929425630068808) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 7969885227341442498568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153060609606910172)) (node (node (lf 10537246853) (lf 810733700471226396) (lf 10537246853) (lf 10537246853)) (node (lf 93696104730989123407757334) (lf 972882532268441612) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218653) (lf 882786895388966932) (lf 139103322218653) (lf 139103322218653)) (lf 3326245)) (node (node (lf 84628054252196339615170568) (lf 927851479636181032) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11806492703664705568800) (lf 990896932522786854) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911015) (lf 8117333095634495160358) (lf 16040911015) (lf 16040911015)) (lf 3482023)) (node (node (lf 1826959) (lf 9298167918430513791028) (lf 1826959) (lf 1826959)) (node (lf 7315480645) (lf 1004421477447696454) (lf 7315480645) (lf 7315480645)) (node (lf 1135041812513980596) (lf 9002956965054864048184) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 837768497676632116))) (node (node (node (lf 2617319431) (lf 837769590141796376) (lf 2617319431) (lf 2617319431)) (node (lf 133602945163411) (lf 9298167937122211463254) (lf 133602945163411) (lf 133602945163411)) (node (lf 53332287332377) (lf 801717703512834060) (lf 53332287332377) (lf 53332287332377)) (lf 2023663)) (node (node (lf 3422724115) (lf 1008892084880932892) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 1004403881905946644) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321753) (lf 8117513229723985657876) (lf 6510321753) (lf 6510321753)) (lf 3424567)) (node (node (lf 12550627467) (lf 123152819290152) (lf 12550627467) (lf 12550627467)) (node (lf 125357547602052) (lf 1004410480989077554) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726059) (lf 990883183661121574) (lf 15906726059) (lf 15906726059)) (lf 102265520676922)) (node (node (lf 417827) (lf 102260219052090) (lf 417827) (lf 417827)) (node (lf 5302214727) (lf 1062968272133914712) (lf 5302214727) (lf 5302214727)) (node (lf 2023609) (lf 990910671452045372) (lf 2023609) (lf 2023609)) (lf 102265521045562))) (node (node (node (lf 9740205143286557491204) (lf 927851479636181016) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64324987412517) (lf 860288693024784392) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139035) (lf 8707773006888699510796) (lf 138003542139035) (lf 138003542139035)) (lf 3285391)) (node (node (lf 46731190542357) (lf 8265123215508996046876) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 1099000914557960212) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 93462515236900) (lf 1876131) (lf 1876131)) (lf 3178821)) (node (node (lf 121506572230805) (lf 6863008549512073887796) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899528773) (lf 1004418177973239864) (lf 4899528773) (lf 4899528773)) (node (lf 16040943823) (lf 1098971775351881770) (lf 16040943823) (lf 16040943823)) (lf 837759151358033948)) (node (node (lf 88859811120682653817520134) (lf 1008916274136809536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1728595) (lf 666607515668217864) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 8707836088069808390212) (lf 8389615675) (lf 8389615675)) (lf 1008919579315667022)))) (node (node (node (node (lf 1138823) (lf 85766202163224) (lf 1138823) (lf 1138823)) (node (lf 1053944578863022218) (lf 927851481917931592) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133264076869) (lf 9002839845076273135624) (lf 51133264076869) (lf 51133264076869)) (lf 114852675792889672658288700)) (node (node (lf 11476885643) (lf 837755296490520604) (lf 11476885643) (lf 11476885643)) (node (lf 134152768102578) (lf 122604942032908) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725987057749) (lf 9002758786880050085908) (lf 68725987057749) (lf 68725987057749)) (lf 3375389)) (node (node (lf 12282159251) (lf 1135007169977434152) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 1004400584578973734) (lf 1564735) (lf 1564735)) (node (lf 1876165) (lf 972885277557686308) (lf 1876165) (lf 1876165)) (lf 3408225)) (node (node (lf 1319063) (lf 927840484922605620) (lf 1319063) (lf 1319063)) (node (lf 7181262859) (lf 1004413780731969604) (lf 7181262859) (lf 7181262859)) (node (lf 2007157) (lf 990893079265771576) (lf 2007157) (lf 2007157)) (lf 98966985670702))) (node (node (node (lf 2483134469) (lf 123151745138712) (lf 2483134469) (lf 2483134469)) (node (lf 92484965266054652776169490) (lf 963883577471844430) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 118211661586583) (lf 666609713080860684) (lf 118211661586583) (lf 118211661586583)) (lf 1007735)) (node (node (lf 1171595) (lf 6863008536317934354460) (lf 1171595) (lf 1171595)) (node (lf 101717107859607) (lf 1062954524816015372) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520860) (lf 990873288056471572) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3162411)) (node (node (lf 1946378259) (lf 113255335444520) (lf 1946378259) (lf 1946378259)) (node (lf 680003) (lf 860288695306485802) (lf 680003) (lf 680003)) (node (lf 1892553) (lf 8117369124431514189862) (lf 1892553) (lf 1892553)) (lf 3342709)) (node (node (lf 4362346525) (lf 8264979114614571089974) (lf 4362346525) (lf 4362346525)) (node (lf 7315480589) (lf 1004421477716131914) (lf 7315480589) (lf 7315480589)) (node (lf 2023667) (lf 9003002001051137835064) (lf 2023667) (lf 2023667)) (lf 98966986162228))) (node (node (node (lf 10134560903) (lf 100063074762776) (lf 10134560903) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 105013293342740) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564384969) (lf 7969822179145682452492) (lf 14564384969) (lf 14564384969)) (lf 1958079)) (node (node (lf 5570453523) (lf 900805693018800156) (lf 5570453523) (lf 5570453523)) (node (lf 31339638497305) (lf 1004410478975811604) (lf 31339638497305) (lf 31339638497305)) (node (lf 1153045214564942040) (lf 8707836061681529323540) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3277113)) (node (node (lf 33537051025429) (lf 98960341893166) (lf 33537051025429) (lf 33537051025429)) (node (lf 98531217821732469624815622) (lf 1062954527366152242) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250155) (lf 8707745999584586399782) (lf 16846250155) (lf 16846250155)) (lf 113262784528408)) (node (node (lf 29139809902597) (lf 8265042167208377647162) (lf 29139809902597) (lf 29139809902597)) (node (lf 1071978770998050958) (lf 1062972122370768988) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007257) (lf 7748524331441874059332) (lf 2007257) (lf 2007257)) (lf 123156241842240))) (node (node (node (lf 13490004103) (lf 109958679560216) (lf 13490004103) (lf 13490004103)) (node (lf 64325524332597) (lf 882810539452432392) (lf 64325524332597) (lf 64325524332597)) (node (lf 8191345281055680184474) (lf 8707836057283482812428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260681)) (node (node (lf 83417800140907063963435012) (lf 1134992876326748188) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004372998078618) (lf 105015708942372) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892515) (lf 990889780730806308) (lf 1892515) (lf 1892515)) (lf 3342661)) (node (node (lf 121506840682637) (lf 837768491032854580) (lf 121506840682637) (lf 121506840682637)) (node (lf 4899528713) (lf 1062972119954849848) (lf 4899528713) (lf 4899528713)) (node (lf 1990771) (lf 828760191998033970) (lf 1990771) (lf 1990771)) (lf 1008895937198424092)) (node (node (lf 1035927981061849222) (lf 113257214492736) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 133605361377491) (lf 882780298319003656) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599003) (lf 9003074065242245660740) (lf 16980599003) (lf 16980599003)) (lf 119857706909780)))) (node (node (node (node (lf 1204363) (lf 85769423388696) (lf 1204363) (lf 1204363)) (node (lf 1941645) (lf 109958679658568) (lf 1941645) (lf 1941645)) (node (lf 48933972254741) (lf 972852292208787464) (lf 48933972254741) (lf 48933972254741)) (lf 139105067245789)) (node (node (lf 1155085) (lf 85769423487004) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 860288693293219852) (lf 1499191) (lf 1499191)) (node (lf 68725987057693) (lf 9002812830075578630164) (lf 68725987057693) (lf 68725987057693)) (lf 3440927)) (node (node (lf 14429905047) (lf 102262098051112) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 122606687060006) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 972888576092618788) (lf 1892455) (lf 1892455)) (lf 3162467)) (node (node (lf 1269911) (lf 1008905279020630068) (lf 1269911) (lf 1269911)) (node (lf 1053955576127045770) (lf 1004421477313478724) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724904574675183108148) (lf 7748515317645549535288) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 10939433006))) (node (node (node (lf 4630814725) (lf 98960341893144) (lf 4630814725) (lf 4630814725)) (node (lf 102816619602099) (lf 1008923970718318676) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798001593970114710) (lf 9002677717688710758412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105591)) (node (node (lf 13892706439) (lf 837755298235498524) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 105013292859412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 7748515297854340235284) (lf 778331) (lf 778331)) (lf 3359023)) (node (node (lf 6107389979) (lf 123151745450024) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 945860936517435434) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 7231952430489609371686) (lf 7315742795) (lf 7315742795)) (lf 3219847)) (node (node (lf 6510092321) (lf 1135007169977516086) (lf 6510092321) (lf 6510092321)) (node (lf 893021) (lf 1099000918181838922) (lf 893021) (lf 893021)) (node (lf 16577880279) (lf 990899676335603772) (lf 16577880279) (lf 16577880279)) (lf 981884785264377910))) (node (node (node (lf 13355835527) (lf 1008908577555300376) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286643) (lf 1004379691844468744) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357961242) (lf 7453367388276404027404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067521)) (node (node (lf 14161191059) (lf 927827292662120476) (lf 14161191059) (lf 14161191059)) (node (lf 12416630964) (lf 945860935041040404) (lf 12416630964) (lf 12416630964)) (node (lf 876645) (lf 9003074038853966594068) (lf 876645) (lf 876645)) (lf 3350935)) (node (node (lf 51131384569877) (lf 5637668910) (lf 51131384569877) (lf 51131384569877)) (node (lf 118210990497927) (lf 122607895019576) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788193594314408036) (lf 9002956955159259398182) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 123156241842200)) (node (node (lf 88255274414891845003001860) (lf 1008908577555513402) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 925775) (lf 5460866824533992112136) (lf 925775) (lf 925775)) (node (lf 2105529) (lf 7969903274725300846660) (lf 2105529) (lf 2105529)) (lf 109962102210632))) (node (node (node (lf 1812045835) (lf 1008919572671741976) (lf 1812045835) (lf 1812045835)) (node (lf 33538661720085) (lf 945860934235734024) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 801722100888141844) (lf 1810525) (lf 1810525)) (lf 3293453)) (node (node (lf 99516339626117) (lf 837768490630152232) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738222026781) (lf 107764957872164) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 972878680487821348) (lf 1990851) (lf 1990851)) (lf 3391829)) (node (node (lf 990879889489084564) (lf 837768494254080052) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933166948361) (lf 122608700391484) (lf 48933166948361) (lf 48933166948361)) (node (lf 8255332403) (lf 1098976173398392882) (lf 8255332403) (lf 8255332403)) (lf 1134996726765027356)) (node (node (lf 31338833158153) (lf 7516880960) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089990970752647314) (lf 1098953083654012936) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250203) (lf 8117540285406610391122) (lf 16846250203) (lf 16846250203)) (lf 138549404860500))))) (node (node (node (node (node (lf 155659) (lf 123156241973344) (lf 155659) (lf 155659)) (node (lf 10994520702000933650442) (lf 119854284357696) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 48933972369429) (lf 765686707470549000) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727732019261) (lf 9003002018643323879512) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 80396297311661228071944203) (lf 138546787287064) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 93091568025198314593337364) (lf 1062954524547579912) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241869909) (lf 1098959680723779604) (lf 6241869909) (lf 6241869909)) (lf 3375385)) (node (node (lf 810733704834072708) (lf 1008905279020367912) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738221977629) (lf 118760074313764) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315693637) (lf 118753161871396) (lf 7315693637) (lf 7315693637)) (lf 3359067)) (node (node (lf 270359) (lf 98963563216948) (lf 270359) (lf 270359)) (node (lf 13490512009) (lf 122610042732604) (lf 13490512009) (lf 13490512009)) (node (lf 16443662515) (lf 9002956961756329164850) (lf 16443662515) (lf 16443662515)) (lf 119857706909736))) (node (node (node (lf 7158066364012550996100) (lf 4295295000) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142328850567594852390) (lf 8265123239698251857992) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135043605) (lf 7969876220142187741192) (lf 64327135043605) (lf 64327135043605)) (lf 9445872513900345131228)) (node (node (lf 10537246853) (lf 6862999529118679597084) (lf 10537246853) (lf 10537246853)) (node (lf 65424633258023) (lf 1004413776973873164) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218715) (lf 8117396136133673811988) (lf 139103322218715) (lf 139103322218715)) (lf 3227941)) (node (node (lf 48932092846089) (lf 123151745286184) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705601592) (lf 1004418176765280294) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892551) (lf 1099008059235991588) (lf 1892551) (lf 1892551)) (lf 3285391)) (node (node (lf 1564823) (lf 9298122882434240004148) (lf 1564823) (lf 1564823)) (node (lf 893003) (lf 1098986074036666436) (lf 893003) (lf 893003)) (node (lf 16980549861) (lf 7969885253729721565240) (lf 16980549861) (lf 16980549861)) (lf 10939662382))) (node (node (node (lf 13221666949) (lf 1008905279020367896) (lf 13221666949) (lf 13221666949)) (node (lf 133602810945683) (lf 1135030259721961556) (lf 133602810945683) (lf 133602810945683)) (node (lf 53332287348809) (lf 747674507984289804) (lf 53332287348809) (lf 53332287348809)) (lf 2056431)) (node (node (lf 1319049) (lf 900805692213428252) (lf 1319049) (lf 1319049)) (node (lf 31339772813353) (lf 860285395295158292) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827031) (lf 9002902902068126203924) (lf 1827031) (lf 1827031)) (lf 3277107)) (node (node (lf 14698127515) (lf 117655261069352) (lf 14698127515) (lf 14698127515)) (node (lf 109964384813188) (lf 105015306321970) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040960235) (lf 882796790993616934) (lf 16040960235) (lf 16040960235)) (lf 3359103)) (node (node (lf 303139) (lf 963870383332311094) (lf 303139) (lf 303139)) (node (lf 7315431437) (lf 1098993770618060882) (lf 7315431437) (lf 7315431437)) (node (lf 2023669) (lf 990902974870536252) (lf 2023669) (lf 2023669)) (lf 1135007172595253302))) (node (node (node (lf 1122313) (lf 123151745286168) (lf 1122313) (lf 1122313)) (node (lf 33538661834773) (lf 860278797419986952) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439131) (lf 9002893890470824935436) (lf 121510733439131) (lf 121510733439131)) (lf 2105569)) (node (node (lf 14161436819) (lf 1134992876326518812) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 1062954525352886292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 990883183660941348) (lf 1925349) (lf 1925349)) (lf 3506497)) (node (node (lf 85837127663780156267462668) (lf 123151745450030) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466154191170060422) (lf 909832140437930040) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210991) (lf 7969822195638356869162) (lf 7584210991) (lf 7584210991)) (lf 89620667023388)) (node (node (lf 56628003282983) (lf 927851479636181056) (lf 56628003282983) (lf 56628003282983)) (node (lf 925769) (lf 8707493781512778776584) (lf 925769) (lf 925769)) (node (lf 8389615731) (lf 8707809066472044118084) (lf 8389615731) (lf 8389615731)) (lf 109964249923656)))) (node (node (node (node (lf 1204357) (lf 85764591550488) (lf 1204357) (lf 1204357)) (node (lf 12550758539) (lf 927851480038883400) (lf 12550758539) (lf 12550758539)) (node (lf 64327135158341) (lf 7969822176946659196936) (lf 64327135158341) (lf 64327135158341)) (lf 68727329235005)) (node (node (lf 13624254603) (lf 123152819290136) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 860268902083624972) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241869853) (lf 7969741118750436147220) (lf 6241869853) (lf 6241869853)) (lf 3490073)) (node (node (lf 5838675991) (lf 100061195714600) (lf 5838675991) (lf 5838675991)) (node (lf 11658630518499585720348) (lf 134155384815652) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 6778560549) (lf 891820483057057828) (lf 6778560549) (lf 6778560549)) (lf 3539291)) (node (node (lf 188431) (lf 8265042163909842763828) (lf 188431) (lf 188431)) (node (lf 14564270217) (lf 134155384815676) (lf 14564270217) (lf 14564270217)) (node (lf 16846315699) (lf 9003074055346641010738) (lf 16846315699) (lf 16846315699)) (lf 10939662376))) (node (node (node (lf 2483101701) (lf 123151745089560) (lf 2483101701) (lf 2483101701)) (node (lf 32439284441139) (lf 1135017065582559304) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215052822) (lf 9002956938666584981512) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1139548161054703836)) (node (node (lf 3154239499) (lf 8264952078723155656732) (lf 3154239499) (lf 3154239499)) (node (lf 101717107957927) (lf 1004421473555382284) (lf 101717107957927) (lf 101717107957927)) (node (lf 138553499295962) (lf 891794094777925652) (lf 138553499295962) (lf 138553499295962)) (lf 3162407)) (node (node (lf 84628054252200188107210760) (lf 109956800512040) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1597507) (lf 1062954526560845862) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 8707628905994274553894) (lf 16577781959) (lf 16577781959)) (lf 3539313)) (node (node (lf 8191210140627507527822) (lf 1135006070466281524) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5033730061) (lf 1062972120894373958) (lf 5033730061) (lf 5033730061)) (node (lf 2023543) (lf 8707836081472738623544) (lf 2023543) (lf 2023543)) (lf 98966985769012))) (node (node (node (lf 4764803079) (lf 100059853537304) (lf 4764803079) (lf 4764803079)) (node (lf 133603213598867) (lf 1008926170815397978) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972287513) (lf 9002812825677532119052) (lf 48933972287513) (lf 48933972287513)) (lf 2023647)) (node (node (lf 5570207763) (lf 85769423683612) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 105013293056020) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288929) (lf 8707809040083765051412) (lf 6510288929) (lf 6510288929)) (lf 3473719)) (node (node (lf 14698373275) (lf 1135030259721961512) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 1004413779524010034) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 1062940778772791334) (lf 16040943819) (lf 16040943819)) (lf 123156241842243)) (node (node (lf 1368227) (lf 1008908577555349562) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 1062972122102333528) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577667257) (lf 1098997064119550012) (lf 16577667257) (lf 16577667257)) (lf 1135009371618508858))) (node (node (node (lf 9740205152082650513412) (lf 109956800512024) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 1004403881100640264) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 7969939272735994298380) (lf 138003407855819) (lf 138003407855819)) (lf 3293443)) (node (node (lf 46732801155093) (lf 9298140883638609985564) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001260109979) (lf 105014500835364) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 828760191729549348) (lf 1925351) (lf 1925351)) (lf 3195205)) (node (node (lf 121506572230797) (lf 819754092523339828) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166964805) (lf 972882535221231672) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911055) (lf 7969876238833885413418) (lf 16040911055) (lf 16040911055)) (lf 89620667170844)) (node (node (lf 100066766635142) (lf 109958679560256) (lf 100066766635142) (lf 100066766635142)) (node (lf 50033618231379) (lf 7231790284410349322248) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255135803) (lf 9002983993249698086980) (lf 8255135803) (lf 8255135803)) (lf 113260637323342)))) (node (node (node (node (lf 1204359) (lf 900805692213133336) (lf 1204359) (lf 1204359)) (node (lf 1400973) (lf 9298086864632337252424) (lf 1400973) (lf 1400973)) (node (lf 64327672078421) (lf 882780298319200264) (lf 64327672078421) (lf 64327672078421)) (lf 114852675792889672121417788)) (node (node (lf 13624369291) (lf 85766202261532) (lf 13624369291) (lf 13624369291)) (node (lf 1098979476296319124) (lf 860278797688422412) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555767837) (lf 9002776801278559600660) (lf 53332555767837) (lf 53332555767837)) (lf 3391773)) (node (node (lf 14429642899) (lf 102258876825640) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 860288695038050342) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 1062957271447273508) (lf 16443613413) (lf 16443613413)) (lf 3440993)) (node (node (lf 1319055) (lf 8265069185507607035956) (lf 1319055) (lf 1319055)) (node (lf 120410416439435) (lf 945863686705791044) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727329300533) (lf 1062950674377441336) (lf 68727329300533) (lf 68727329300533)) (lf 100066497314862))) (node (node (node (lf 4630618117) (lf 7516569624) (lf 4630618117) (lf 4630618117)) (node (lf 92487031319406406334308386) (lf 1008919573745631310) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798002144061571270) (lf 6789068428839538032652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007727)) (node (node (lf 1171591) (lf 8264961085922410414108) (lf 1171591) (lf 1171591)) (node (lf 135802102669479) (lf 1062972117002059788) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553297944732) (lf 1062930883168141332) (lf 138553297944732) (lf 138553297944732)) (lf 3244331)) (node (node (lf 1946378251) (lf 1008919572671741992) (lf 1946378251) (lf 1946378251)) (node (lf 1614019) (lf 105014769451050) (lf 1614019) (lf 1614019)) (node (lf 1876169) (lf 8707664934791293583398) (lf 1876169) (lf 1876169)) (lf 3252619)) (node (node (lf 6509830173) (lf 100061195796534) (lf 6509830173) (lf 6509830173)) (node (lf 761925) (lf 1004423676739420234) (lf 761925) (lf 761925)) (node (lf 2023655) (lf 909834881834975292) (lf 2023655) (lf 2023655)) (lf 1135006070465912884))) (node (node (node (lf 11208302727) (lf 1135007169977434136) (lf 11208302727) (lf 11208302727)) (node (lf 8929061900174174208146) (lf 105014769737770) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101272265) (lf 8117396131735627300876) (lf 15101272265) (lf 15101272265)) (lf 9445859000902036996286)) (node (node (lf 10134659219) (lf 8265042150715703230492) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 1004411578487455764) (lf 35737953443865) (lf 35737953443865)) (node (lf 9445746397716005191840) (lf 9002983966861419020308) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359035)) (node (node (lf 33537319477269) (lf 98961684070446) (lf 33537319477269) (lf 33537319477269)) (node (lf 118211393167559) (lf 1098983324385181746) (lf 118211393167559) (lf 118211393167559)) (node (lf 15772246187) (lf 9002893904764476096550) (lf 15772246187) (lf 15772246187)) (lf 13086916632)) (node (node (lf 10773132748219717271556) (lf 900822187572265018) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1071978770998018190) (lf 1098999268176199772) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007225) (lf 7969885260326791331908) (lf 2007225) (lf 2007225)) (lf 10939662400))) (node (node (node (lf 13490004101) (lf 1135017065582231576) (lf 13490004101) (lf 13490004101)) (node (lf 31339638464533) (lf 1004410478170505224) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675162) (lf 9002983962463372509196) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293449)) (node (node (lf 83418980840614172431630340) (lf 4295344168) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126004372998013082) (lf 122607894986788) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990891) (lf 1098976173398310948) (lf 1990891) (lf 1990891)) (lf 3162439)) (node (node (lf 121506572181645) (lf 7379535397975390371892) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964745) (lf 1098983324787834936) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852679251) (lf 9002839868166017318962) (lf 7852679251) (lf 7852679251)) (lf 1008913529384468508)) (node (node (lf 31338833174565) (lf 117653516222528) (lf 31338833174565) (lf 31338833174565)) (node (lf 1089990970954113218) (lf 891787497707962376) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980598971) (lf 7969939306820854759498) (lf 16980598971) (lf 16980598971)) (lf 123156241842260)))) (node (node (node (node (lf 1335435) (lf 1134992876326060056) (lf 1335435) (lf 1335435)) (node (lf 15839084684) (lf 1135017065582329928) (lf 15839084684) (lf 15839084684)) (node (lf 64327403610133) (lf 990866690986704904) (lf 64327403610133) (lf 64327403610133)) (lf 139105067180253)) (node (node (lf 1206980094170578948) (lf 1134992876326158364) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339772796967) (lf 105012756185100) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369941) (lf 828743699323617300) (lf 8389369941) (lf 8389369941)) (lf 3473695)) (node (node (lf 963870385950048390) (lf 1135009369000722472) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564859) (lf 882810541465698342) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 1098993765584617508) (lf 6912794663) (lf 6912794663)) (lf 3228003)) (node (node (lf 1269903) (lf 98963563380788) (lf 1269903) (lf 1269903)) (node (lf 1053962173196812426) (lf 990899682979577924) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 112434676543674628493180980) (lf 7969876246530466807864) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 117658683621422))) (node (node (node (lf 10000343173) (lf 900818886352863256) (lf 10000343173) (lf 10000343173)) (node (lf 100617462112403) (lf 117655261069396) (lf 100617462112403) (lf 100617462112403)) (node (lf 1777753) (lf 76969840771084) (lf 1777753) (lf 1777753)) (lf 2105583)) (node (node (lf 1171597) (lf 8043618171436002656284) (lf 1171597) (lf 1171597)) (node (lf 9076653869361651826838) (lf 122605478903828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 7969876226739257507860) (lf 778327) (lf 778327)) (lf 3457327)) (node (node (lf 85232590957988797898440714) (lf 7516880936) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1613893) (lf 972882534281707562) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 7969822193439333613606) (lf 7315742763) (lf 7315742763)) (lf 3391869)) (node (node (lf 1319069) (lf 8265042165009354391606) (lf 1319069) (lf 1319069)) (node (lf 761869) (lf 972892981051457618) (lf 761869) (lf 761869)) (node (lf 16577880247) (lf 1062957271447273532) (lf 16577880247) (lf 16577880247)) (lf 1008906383028650038))) (node (node (node (lf 11208417415) (lf 1135009369000722456) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579237) (lf 860268901815189512) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357895706) (lf 7748515293456293724172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8657969217)) (node (node (lf 12013723795) (lf 963856087936303132) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 1004418175557320724) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 91263491948580) (lf 942181) (lf 942181)) (lf 3375425)) (node (node (lf 85835946946058649289785356) (lf 123151745286190) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393151111) (lf 882810542673657912) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484331) (lf 8117540261217354580006) (lf 16980484331) (lf 16980484331)) (lf 123158389325848)) (node (node (lf 10773348927598900822020) (lf 1135009369000935482) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6510207049) (lf 630578717038575624) (lf 6510207049) (lf 6510207049)) (node (lf 17248755897) (lf 8117477227315245695044) (lf 17248755897) (lf 17248755897)) (lf 109964249694280))) (node (node (node (lf 2885787659) (lf 113257214492696) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299813) (lf 1004418174752014344) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555817045) (lf 828743699055018004) (lf 53332555817045) (lf 53332555817045)) (lf 3195157)) (node (node (lf 810733704834072708) (lf 98960341893160) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723839311931) (lf 122608700391460) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 990893079265738788) (lf 1990819) (lf 1990819)) (lf 3539285)) (node (node (lf 990879889489084556) (lf 9297996781644673400884) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5973286921) (lf 122608834625596) (lf 5973286921) (lf 5973286921)) (node (lf 7718199347) (lf 7969876243231931924530) (lf 7718199347) (lf 7718199347)) (lf 100066497314856)) (node (node (lf 1333096278779019272) (lf 138546787287104) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8929206034056095482002) (lf 747672308961034248) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846250171) (lf 8707836095766389784658) (lf 16846250171) (lf 16846250171)) (lf 1008923977362178134))))))
set_option maxRecDepth 524288 in
private def p21141 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b5a365c7490d9504fe393813e8db71c9c39846d58e4e1b6a369c7270da91a8639e86d28d271cec34944bf8e7612fa34fc73b0df518e63a586388d3b1d1c31c45218e461482271c71f09c51a4e38e84e28cf71c8427141918d420642337c69f032119a634e8190827f1a4c09f40878cf6021a004c66f001112fe33480088633011c37b42e786320b9a174c31905d1118625e846088bb12f422e442d897e10b2217c4bf085d134625d84d09d5f0cdc7574ea7837a3a9a750c31f1d410d2e19b834a9d1b073c7464be9866e2fa2743c31f1d0d3a3e19e8e8e9ca319847284e798a8a39e2733c33b1ccd39ae2c88e6a9caf0cec72b41df8a12077a72dc33b1cb50d56199835482130cdc08446318a2a18c270bc4ab1c2d3ae619d8be8868b0cdc1a243a186760e821cdc33b07350e6619d83989c23074c70843d389920f4a1e8c4c907a10f5e26483d685770c8415d42bf86420afa160c32105810fde19e83f685f30c7c17c42f3863e0bca178c31f05e107d60e781f483e3073c0f84e1383a2384a128c1d304a109560e9825487ff0cf41ff43f9867a0fe20f7c1cf03dd0d9e19c8366887b131c21e443b898e10ea21cc4c708710ae619082b8857b0c8415e425983a60962129c1d304a5095e0e98256842b074410a436986720da21b2c33906c90d8619c836086c70ce41b1439d86760e721cfc33b073d0ff619e83fc886f131c21b44d78986135a23dc4c508f511de262847688eb131423a4479898a11e2705c33b1c15135626184d489b3130c26c4ead86723ab2745c33d1d1538b62638e2c8307074c0c14e37864238da15ac1cf05691b1e02386c69d6f04ac38b868b8e721a2a0f9c53303e51ac639c86b08d9b1ce43664eb5828a05e2759c59d06861bcc3994d5d819a3a52645cc8b1ab93ac634187329d5f14641a64ead80c614cc1b44eab83a617dc2f8825886870cc41a14ea989e6006c72e4ea7897619842684e638cc2113424b80ed1d3e398c7524ccb9996101420f841b1979354617e8ea69997332c209840f197d332e66584271bc5204616b82cb102132362fa84ab0c550fee19e83fa9917322c64684271aa1322e209840f19153a9e24b8e909d4b06d417e813902c53a8e2098de48d371bac34d4e91837a3a42750c5f705e50d2e020834a991f323c6a5815b18913a7e25d81b7092e134274ec0ab03013a6e0da8919127a0bf47484e99998a37bc2038de89d2f336c6f984111c053a56198803b01ee39dc1a143fb8b220fea749c143014a05e26aecc951aba10446ab4dcb9972372c2088dc087f7039c1fd4e91897619842688e5306550bd618f82f49d1f03741fe4e8d80ae07d2745c4c5098e0fda298c5310a5a195a11cc1cd04713a2619e80dd07f53a1e2fb82f49d0b0cf41fd46778e2219da3c2c7850eaa0b5c3e94e838cc6398473885010a8e18a2740c03f00f139fe0e7852903e10bde18f82f69cfb0c7c2fb82f69cf7072c03f820c9bbf0efc1dd83a91bbd39e60e5808504191bce38886f29c57033c01c8283082638bc71580f68d071c443414e778dea1a1636e86849c2b14cc70a4e758a2214a473043d5898602e41ea4e738cba0ca2738ce610cc6195a69ec5cd0bba195a361c73b0d8533ee05c80c899c333ec0fe81fb19c133ee69e81f919f539be737850d0a1237d2737cd170a0a3462736c5010b42158a735c0e707fd0aae18d82aa8ddf19cc3774e51862e39420f9c1cf00c607ca734c4410892221a733c08f07351af63a486bc9ccb06640d580c89cc71c5434bc7410d2d39862f985f10a01397e2a785709cbb073c0f94e5b811e0e7270ac1cf1c2939662b381e30455395e047839e9cab12ac3174e538dce1c6638d87189ca306f4196418f8636078c2b3822b031e0ab20c1c59101ce09520c0c1810326060a727c26f084e033407c43558a3e01441aa4e4d812a13d427984ef042a05240134e4b83f239260ed8e4780de391635286738e7a19ca721c5151b3e1444720c3b91b5d38fe1e08c549c7b0eec6cf41d9838e07620efc1c7006a077a39bc1c704fe077a392c7370e4938ee13f8e398c1a167a71bc5c5023a0af271ac1c703bd38ce0bb81009c63104c06780f89c5f143414181de9c5b171408e84389c571aa4340c7270d010d262e385d10cad0426022834882070424007810289b7130c26d4e298b96176c32b4e258676389215ac529056a017c0fa4e2781b203fa712c55701320e72318c33707120d2a06cc0d901ae06ba1a3c337068d18be317863b0c61383e0e9828f1c1d388e26483d48def0cdc1a6466b8cd61bda70fc0db02091b1e19b8e1e8d6b1cec35a466d8cda1b1a710c3370695387e28d834c9c3b036c08346af8e761aba362c6c50d6f1cdc35b4e1b822e046c0134e19823204540134e178bea051c23b4e1580c607d2195c3170655384e04882149c230a2c06d82549c1f036c2c382549c1b06540ce817e9c17050c0a3839e9b6b065c0cf817e99df36d413f8cfe83b7071c0ed4c5b99de38347054c4d989a30fc1368c5a9c1b3834686825f1af933be677827504ba09c467b4e0d84c609e46784e0b9c1633be706826904fe33ba706cd0304ca35da705ccf91aea09b46cc4c3587ce0fa41ee8a1297d301141a64bdf8086041a5eecbdf17ba00ac0178c3497bb2f7c5f4803517b92f7e016803300722f7a704c1bd0651) (ReplayFast.packedGroup 6 0x3d45f48f689edf3d742ea8b309e9710747a54f6d9e963d26091841d1e92299a7b4ca971ed200a2589caef0306096c01480391c6a1aac3418f61162603e27b5ca971ed3056c58d4b13863e27341828b1a8d8b15e43628b129ec3033c0668b251eb62c4a7aecaef0306096c01480391c6a1aa436d8f5d162615e47b08f67883e109c5948b1f1ecb0e247b1c51506893d860c1825b0b393d76577818304b600a401c8e350d521b6c3628f5b164a104c2ce4f5b863e0c847a6c0e70b220962591c38d06952c4628a8389021126c628a8be88d8b0c7c19085750aee09640738b2480532b04577818304b60c7c19089b116260a3c06d8b3104b214342ba8b1116463d145778029005e00f453386c5163d2c8e18f832101b609642c88b2503060a3c598840f080a2ca458f8631808e18c2588c9b116260c7c19080db04b215d45778183051e2cc4286828b1636096c597860d16221aa436d859a96232bbc598850d0306096c7ad81d893632c8c59789b11e9a2a5a4d8cb1b1646060c18f8321042e2c4417089b1122e3d741488b17059e21627aecb2f1636192c18f8643166218a430689d29647086458d85111eba00fc577818304b62c4417086c5163e143c01e8e350d461aa435a86d51cf20c4459186051ebf152c2b146c58a223d7a000c00100060834362823a9ebf0e347104f5d95de299c0178b1b0306096c7328217043a2c4459782e10a1214fc71a86a30d521ad436186d51cf2083418783111646001c0a986050c2208ec596857f164a118c25b4f4d878e2c7c28a8f4c9eb72c6c58b8b310c96190c1908b2f0c5218344de82cf10d53d662c382529eaf0bf44bf4f5585c214fc73d4f5382ee2f7a7a8c5850c4a16b2039c36b00e53cf60bc815b1e7722a445382ff11653ce628d834a87e715fc06a83f29e6f0374082470d87160d2a0c1c31f06423cf45778f3b1626094c0c18f011e6e161c5928ac112de23ec598870d05ae3ce279dcaef1e7a0c8479d8b3104da25bc47d8f3f162e0b5c41c4f4f8b3a1b6c3544f3b95de0c8479d85131e7a2c6c190896f063e25b40cc81a105c20bf458888a50432085c0bc8b2f152e3d3618c83c7163d3d2e2ea8b289e932c7c7a3c38d1dd53cf619082dd1e793d162ce8f438e6a1ab471a4f3d9e7a23fc58b4f4192060b2c4c148ff91fe0b2c167883c91ff208416688fe9e7f0c8416e4f3d9e6e2c4c1908aef1e77097c79cc2dd162d3cde18f832104a63c042c38ac116620a0c5774f358d961b7a764cec903b5162e2c7858a9e6717b430b4f318072075a797c02f03fa143413c8f2d80e239140ee4f2b829e180423b40b5816a02dc0134f298cce3ca2173c1390bda0b9a794c1c109ad3c9e0e184da9e4b16cc08982ac9e4712740b24f21893a250278fc50f06853c7608e843c9e3706ec0974f1981ca03840d74f179bf631d41d78dec9e2b126424d881e9e27126424d849311cd3c460dc83090cba0b4c1944f0f863e05140d74f0d828a0bda785c495089a3a42155c11305553c2608f81ae9e0f011c0824749837a1d22334c6690d1604a2782c0eb0366058a781c68f0da13c0606d82509dff047421d4475867a0cec23a42ab8b660aaa77ec6b103fd3be60c08db502fe3be40644efb889a3a9a77cc03f00ea050277bc03f02093bd60228eae9de717fc778c21105ed3bbe01f8053004d3bb66e78cb3084e36ea775c041068d3ba634586e306353b9e6108d4f03f2342a772c0d902093b8e0a384a902fd3b861958edf82ca3b7634c86e69db73b241a144ad8cca12b20a0c1410286009a76cc5851d113b5e0a28e7c8b17162c32b456b8ad608a2316c5f5094e18b276ac13905fa059273ac30b1ce93b4e32e8ed186563b3e30b8ecd8e121b82765c045068d3b2635686f49d8f386415f4ec58c0211ea761c0a90146009a760c4b908f13afe2d98113085d1a5638086948d371a6c3a24ebd8a523aee02b8e5c9d6714a472e4e998a320d12746c10f025d39d632e832a9ce7051c23c45338a660d9a736c19f0191393e09d84911c9717ac22f4e3b869e0e42717c0ed02c538ae1ab83d70c9a10ea704c6910e1d1d2e32f832a8e8312a426c44ad895a1d023a4c66106551cbe374872e8e8f070c26c47418382136239fc68f0dcd11761f7845c8e7b15ac115473b8a523a3239cc1c109b51cde087812a80a7014c02a81ae8e63064431c472d8a163aca395c35708751c9e073859104ad1c8e28b8e6c8e4300bc725471f99963a6238dc50d1c750d3619d834c8e23073c73a4317862e39ca386c1c71c551bae01c8e2e865b143439b42358076393a0e6c1cd0469075e0e381d686370c5c1964229863a08a2104c1cb041108360e5820c8417072c10542ad86360ab20f6c1c903d908ae18e822a85530c6c1544227863a089a0eec1c703b9081e0e582068477073411d4237839a08da25ec3171c110ca618b8328864f0c5c1934325862e0c921f9c33507e50d4e199835288b712f422d445f897a117a374c6eb0dd11b0637586c08d231bac34841918e36064234cc71b0d311b7638d870c8d1f1c6c34746ad8dba1ab233cc6dd0cf1002638880088cfb1c4433e40878e5a021a38ec72d0e551afe39686be8d671cb435946c98e721b22381c7390e051c263a0873e8e0f1d0438446fd8e821bf234ec7490d391c063a487068df71d2438046d78e92)) (q (ReplayFast.packedGroup 6 0x38d4066825b066200a40e4831506421a8c355868301f2055c0aa891905fa26dc4ae82a5046607ac0f48693097e14ec1ca80af011a021c52b866e923300a418f83211231256e014831f0642256a545c029063e0c845458ac512b70b8448cc9b312b6078c48c496d863e25b459a8ac704ca25e41708b0a966b0c7c13e897913060bf405588ac92db25b4563842716ae10742ea8b5292db00a4132896d161610442138423083a2cd414f80ab11492cd659e8b35075a2e6a59ecf7316862cf45a08bbb8a2e3d425cdcbd916e617645e64b35966a2c5c5dd8bb30bb22d9a59acb43166a2dae2ec8b3e96172b14545cb171ee62b641d68ae692db0994014831f064223f6170895311fa25b2540c95311fb078c47e48b5916a078c44a48a5863e0c844b6896f05fa229253ec30513991bae375871b95262bf41dc821d16151bce10e86288dd73d6c11680290dd6143c2868b9716362e9c12d828d051e2d7c56981f700722a2c79886ab0d061c6c20386f28e3703dc09286f38baa2e6a377c30b122d1bae5eb871b0dd62a3c01480c314be01341bd87208dd700a437581f717ae00f47ad827703ba1aac35486770db638cc37786f3150210440618a7c95032a2c014803d03ee09dc0ee86ab0cee38cc3418a8101ed2a2e0658f689503030c0928a8b0baa2a02379cf5b084e030c7ba8a7c8ddf00a401e81f704ee077435586a90db61a0c7ad8aa9019e104407b8125155a17547ba8ab88dd72f5c01e871b1eb61bac3778aa9151e2a747a78f7715711bbe377803d1eb60c7c1908e3916d610447a78b770b0e094c12d81dd0d561bcc1a183790baa2dba71ccf5b1eee00f40d38643033219442f0843909b638e45e88bbf1e9f0a0c7a781dc9c73107449d893d089220aa377cf5b15ba2b2c7bb8aeb081e00a40618a5f009a0dec37746eb805207e43758a8f0186297a375c0291eb6072471c8aa9153a3ddc55c82831e9e1baa7bbc31f06423de271cc02903f23ddc1418e389eef030c7bb4f798b0e0a341294f7794da175c5454e39805207e401e8f5b1c6a030c7a78a7c97af1c6c7ad822d00522a845cb8ad300722f5c71c8f4f03ba07e453a4f4f8aee104c7a74e39845a2f5c01c802916362e9c1468b5f03ee077435586771c6629d60618a749c670134090806a97af096c1418b1a9783085c59d4b9f882615dc71c471b9eb600a418f83211c1e3d2c06d8f010aea096c1458bc115422e5c5af81f703b21aa436d8b7b00862e9c10e8ba30e36102c7198b9e8b370bfc2cd4bc783d608143494bc186420c7c780825b007a3d0c190831f1e02096c7a585751c1e3d6c5e08f76811b0c7c0464bc19eb60c8470780db17820c7c780825b1e9613dc2ba864b034216745e3847717ae395c1d58bba978f010c7194bc180862f1c021840f084238cc5e04bc7978e10247198bd69eef2aa455c840f0b393dd62bb859c9ee70c7c2a6808c9ee3049407b4f6f85c200027b6ca99162e2a92797c1271e5d00a638680289ed713dc10a4f69819e0c7c1908f5b04b2161c5e34f6780fe020459d8b1717251bbe01883430dde01ba7b0c4ef0ac53d7614d82951e970c7c1908d5d81b60962598c60f0b3d2cbe23183f691ff23fc47d4b2d884e3572594c26516f52c96005801702092c7e76d81dc96370c7c1908ba71eb22d2a046c08d04292c5e18f8aef8aae026410a4ac184b60b7254bc00b0ded299e72281da8983130405981908e1b0c8473f46d18a96395a014c029163e0eec1dc86d0805300a42818ac08d8b049c03845038a2a0c62039c4631cad00a601480731ece2cc2039ca670a06176403945038a36145c7b7418380b20d9a039cb17005203a40c1850314ce3d7435586770d8a2bbc01c870d00e5299e7b0818304b61b1457780391eba1aac34180f500522ca420e8b1f16263daa039ca6703fa01cc1a246c59eda00a2281cb1f08222c947ad829280533d847ae86a90db6060c12d8aef00721aac34180f90a0600a45988b2d165e2c6c0ad8a9716263da2014c0290306096c362859f06162c6a596caef00723d840c1825b1e962cb47ae86ab0d0603e4014831f0c4a2c6c4efc2fd0616277a281caef00723d840c1825b1eba1aac34180f70a06143c58f8b23068a299c1c4812316513d765778039038e060c12d8e350dd6140c2878b31163e2c8c7b84f4b95de071c7a58b310dd62bbc7b080390306096c7ae4f4b9ec22bbc01c818304b63d2c7b88f5d9eba1aaa7b8ca6715de060c12d8f3103fa175c58b4f4b95de00e40c1825b1e962c7c2878f710d5638d27b8caef1ec200e40c1825b1ebb1a0c7ae80f89e97146c5914f49863e1534757800d04292c4e28d8be88da32a5c10e8b2e8d1f1b44347812a805300a457780e91626140c2878b1f1e923d2c0cc81a117d205e44644f4b95de2c4c2878b1f0a0600a432181531e963d7459684b9068a0e247934f4b95de1424597850d1ee22cc27a4caef16261424597850d166200a47a48f4b1ee318945968f5d82ba2c6a7a5c15315de143459886430332128459685d509b612e27a4caef1626143c58f8503005203a47a4819903422fa40bc4f4995de143459880291eda2052589cf5d16622c4c7a48f4a9edf2cbc7b4c3b9163d3d2e0c185a913fd2c4e5898f499eba2cc42898aef0306096c01480391c6a1aac3418f611e962c7c7b78b291e92) (q (ReplayFast.packedGroup 6 0x39de285837d068539b6231839e9cd711fc77d4e53837e3be271cc059070a3a02719c5c51dfd387e29185250cad11de0a38476985b30b41bd83751bad30b6616836d184d2f662a385110a01017602e81ae97af06fc05b81ae94cf0b6c0f8406b83f2299c0354005800a2a825e3c58b04ad2f1626480b9035d1d6e0dc812a8eb31d643ad8500915322a45e2898301d6218a5e2c0f301da20f2454c815115203bc4644bc185f60bf44574287845e0a1a5ddc56d0a012e6e04b846b073d2e2e31f86470c4d2d06203841f083a2d045d44b89836e058a5c0c1b51da91bbe3778aa2895f00e414184ae96d70a0c1378af296ab19b41e08bd4968f399c5da43f388560fca5a1c28d04a92d0635c8b988c0f181c47140f99cee03e259ecec9068525c67a08970808b2c4c0224b3787ba24da59acbb1074e2f12595cbbd074e2f6a555c4c709922aaa54fc4c709922a7a590c82f105a11044154b1f819e101c7b84b19802e07d2534c4c7099229e47568a689617131c2648b651d5a2c62573c28b1c3d2b9601e8b1e95bb2b7412f827116912b765ae826516892b660268f2c959f13142648e66958f2b7c3378ac88e4301343904ac584b6041255cc3cd06a52ad63618236956310ac5b2495d82a62572555caf11d5a2c02554c1bd0cc20c6c7298ea687e312fc1f88692954b130c2638458953f2c847568b90953719ec5cc4a99898e13245958ead17592a3e01f8a8b80ae01e2540c0db04ad296e2c380db051e095a52bc4c3098a189425a491992460b34487435380a2147c1a944af8aee24647184045808a3abc2574a55821e06ec224865b1d6e1342257c6490c82130c2628629095d1cc626184c50e6126ce28c831892db161c12b495d8c0a12ca1cdc4c509920e6c1cc800d09ce1bda4adc3e910fd21e626184c9110621e41f1888492af131c262866e92ab16a431549199d62167a2b5c0b30ad521ee26184c7099221ec44483e3111523f632f8326917f3b3430a4733880619ec55547318c4a12ba33dc4c7098a19ea377c40f15551ae62c28e8a8cf703741fc466f867a39aa336c4c5099218662a583988c2301641b1460b8cb61862303c8e7090623822bec601029e0bda2bdc30b060a21622abc65d0bd63b42299c0630a6515360c98e6c8a7714a411c451d8a4e0d92230c28102b638c21cac54b0739034e2ab839e80fb0cd4069807d097d0cc6257814709710c3e0a3847a854b0a045cf815b0e661a0c7184239855e07d211ac09701320bda0abc5c51e39035606a82650476055c71a40018002137c0ec86a30d6a1b0c11a4001846e000433686a903ad023601c82e1019a083435c86b50cda1a8c11d84df1c69001654d800504b6097c79f8a9c810f143c01e81da800b2a7c287803d1c6a1a8c35a86c3010e0a947b6800505221764556841508062ac4554858501ea0232002c03d0a1e38d435186b50d86021c1528a99162e3db435780290c96068454e829f03ee001411c85750afe2aa47478479075a2ad428b854d0c4a158a002c1d10052001406a81ed1552147419e85850a2614041d6854d15690a9601482e11cf22a9411a829f153a1764556841508062ac4554858508c63a3a11ac237039a1384003820c810f00f42878e350d460cc4014831f064208d4170808713660a4414f8a9c846b2a647b683ad04322ad2104c50f007a38d20abc6c30d4502be0da8ee081071c6c375808316f62a7c057815587722e2a057c03d0a1e2d1c567826b1c6a1a8c1988f73166e02bc04384110846109c5c08b8917762e3207ac6250a2e16b2043c02903920c7c190897112f2255c1198bc681071c6c37581990342020c5508a9b151e05e401e850f04ca38d435186ab0d5a1a0c04380af8526175c14c408d875a2ad203dc02903920c7c03d4087819a0cc401488a5053e2a7404380af05c2023454c40af80520c7c540408d8052072418f823305fa255403dc1eb03d219ec25f853b00f60852043c8ad046a107455c85d91559020e38d86eb010e020c3758b4b04ca00a418f8321042e23f459d408395a600e45a5826514b20a4c10e8ba30a1238d435186ab0d521a9c35a86c30d061c945e086d505860334014831505c214fc046823b039a0824106860b0c0e15ec15281e304460884041863901ea06440d980ae827f048c038408d819a00a418a82e10a7e0824106823b06220c4c0e6855d04460884041857b0afa197c0ab82a50e61021e4b682930532021c1dc821d16a9021e01e850f04b638d435387250d521b5435186c30d6a1ab4043808d027e085c562413f85c204fc104820709c2001c11d413f85c20cc410e8ae70a7e04fc1068007039904fe01481eb054e0a94110822305c229540e483150a7e083433d80830afa04fc2ae83110626197c0da8730827f00a40f182e1027e0c3c32e802903d60a9c11182e11cf22b6452a81c9063e0c5429f86110c0e083433d8ae50c72020c2bf86dd15ba118423180ab117d04fe18f86ee815f0b8436a830f0372197418d86e70dbe064434e80d1010617ac09f408d807a143c12d8e350d461b0c35a8029019a107404682e1039a08ec15282a709c215f4104820d03c6088c110808302aa02ba07ac25b063e1bbc07a4155863e0c542d485d9123e245c4128a5b0c1606e439840af8bb208745e6408d842e10745b5408784b6143c01e8a8b12b6) (ReplayFast.packedGroup 6 0xf041dc8c5c9f230f041d38c689f1306fc7f5854d19f63b340bf8f911f8a3e2280fc92d12620f8c499501d8e5e15ca80dc069025d40667d188749db71f943a589269a8b07f40fc8d4499d707ec6754e958412143c01e8eda946b112451a4ca5994232ac2078ca48de716a43794e45819e104474a46f38c8e18fc3794dad85363fcc14a4da5881e1cb2617c02f00da391471a452d8a5a3972612c0310e592fc65f88427082236b25f8cda5082636725f7cc2517de2fc42078bf2984b30942138411185d309661584131849347e2088d1e9d37226474d89229c8f07e47234d138aee167a641cd131906104c68c4fff83f23ffa80bca1d141e0f8c50d50158a46404e2888538a023247417e889ca01f008c0e981010531403649983dd125934fe6078cfd03f234fa805ca21088a21ca7fdc2fd1ff51f96493889b05fa246a3f1d0090fc60fa43f2500987ca0f9c40350078ada395c7dc500587ce0f6449c500387b62852723c04d1c8d3ffe0268ffea00318fc3268fec9fff1424723c02f1c8e077272fc3cf1cbd3f660e98fd89fcb00ec213872c81cf164407345078a0e39ba4facfe513e93fbe7f78ffd87d20f9c4f648dd87ce0f6446e4ffb827202ba7c4c0fb1f113ed662c83a91b5527d67da89f49ff33c641fc4f9d837a06e44394f41986a28aa666c8d7170227523aec1b90eb92fde666840f1981233e4348f9d119d1afe5fb89ed0d7e27ba5fbcbf707d63d027fbc65f06353fd647882fd13c13fce06d81009fe31dd43e5880705fa1d2a35fc3e313cd089e15686bf044d3fbe4f783e5141115ce32f85729fdb16a42f1474b8cbe15cc397874a9fd706540d280c890bb1c6434c84d110ba3a9440d4fe99fd20edc1d28db69fd3371c1d18dbc9fcf0ce419b83909fcb3ed40dc81b510353b0676082ff06162302760c9e305fa23ca34dc5ed02721a6c30b45a58c8e19340138fdd0b4a091c14c80dd0b25052e0a58ec09e6314ac7984fc98caa194c2a882151f9202440d74fe3896e13620f6c05103d938be2518e2e8d9f0c0418188d08d7f1afc367416981d605a27f0c5470ac5232e24188ca9aeb327c6ba826b19f13f7e08082929fbb151c7edc5610a013f667e6802681cf039c1fe4fd786be01927eac6470c7e18a27e9c0fb02f13e8e7e98fa310e53f4e1f583e110f93f4618089ca9dab051476a82f49f9f169412082949f9b195432980df1e593f2e107809a9f9302547d94fc7807a00e465f4fc589ea13ec2b84fbb86723eea7e1c8cd139e0c145054fc181ba0402154c10d05513efe17f88ba9f7b161c12a4fbb86763e447dcc0b907a53ebe7d7898713a20c0446740b7816e0192724c02f1c913ede0178e4703ad3ed60de81b7037620527d9c55104293ec650481bb10d13e7607689fc941b2834467830513a13dfe7c18f7e918b0bec1838309118927d643381b3119905a61838f9d1dba05a24f9c9f507d20f744f9415f836a0c1c7ce8edd02bd3ebe7d788b105fa25f27d7c30705f6230a7c8c4f31f21022e2a7839c8113022c04481ae9f5b206c07988469f5708f4743819d05793ea600e81009f4f27a407688c69f4b03b44814fa387c621b238ac4970e293e860e982c08d1f078c3474f9f8a4614e27cec1b5060e0ca27cdc57d09613e6627884f70ae13e5e07583071da306cc76883289f2b03b40dc830b09460c5c768c6e30dce1a2c34c8ed09f270af415d81191cb93e4627c85709f1f115c7934f8d847a0bd27c5c1cf03a60aea38ac1b309a21c5c38a868b0d2e3b46768812a9f131954329816d01fa02d40d74bbb8ade2eea667c24505e9330e667840319853e1e32a865301b204027c2c04302013e0e19e8339086d3e060e9833d0b221402216c5b30226191c32687030d9a10b275bc44d037603b475b8e9e9eff386c21d442d885a0aac1f6822d0b253dc621d8f71086d1bf607788988d371a6c0b14689893e0d040778599025610a437e86889efb03b40b34e73895639ca71bc23d1c6d3dee08e82c09ef33dec7bc88b09ef703ac076899e9ef303bc4724f7587de10b27b9c1bf17893dc608b83fc9edb06741604f6981da1d6a347c68f1e493d462248a3e9e9f036408f4f4187c227ca798c3570ae13cb607181ae9e4702e4045808f178a2fd41e94f1d829e05241fe4eff823a0afa77dc1b51df30c2c18b47078e0e1b82771c0eb025106161c7807882cf059c0c2816883b700e40ed4187845a0aaa098c131030e04b2768c18b02c507d602f81f49a3720c449482cd1225345e39382c09a1f20c449f844d129931167688d17077631124faca0907b627d25fbc9f507be28224e3c10f021a271a5fac06108660d9a02bc00d002a01e202ac05700aa0b02217c42f1a1e2fd41b78bf69a1f0ddc1be8d0e885f2fe468a83711a350d462d98351085d3b8606d82549dab0a2c0bc451d870e016428e4ed187720f046204ecd837e05e2764c03b084e15e4396423989d213941578239002e0962035c02f00d503562bf80d4811b099c04640058dd600125cfc281173d0a9628282a49d6306dc7914e77883639da5ecc52317b1396601a81da88c300cc23044c1863a13023a0c31d1cb10b9e18282e6838307043a04e75836a39d2753c1c11dc512f633084bc9c2f131470b4e819d023a9c3e782fd0ef93a9e17f830b0ed93a063e487db060a1dba257c413095d)))) (q (q (ReplayFast.packedGroup 6 0x1402680c5f50c55323e05c83d686c3149c1b04c85801a3ea22dec5250b7a1402636c66709a9312601a832c988719947934c03802e04025cfc68d02012dc606e802680d701340354b6f805601ba55ac1f7053e075c00086a309c22ad259bc5a10b4e2eea527c3210b76195a069c09901a517062e0843a946f14347a245898b1a162432b45818b06160432b473d8bee0be2059c0b30e7928265b88b6f035d1a5e0b186970dc20c922dbc5b70b6a1402503c55f1fb51cfe39f8ff6940b14d429b8e60803f007c1cf49e1886a01841b349d18b7210ea4e4c30b015d14be2978656938f108c66b49c5832e067c0558ecd1fa603f405a4347808e0d1a4ddc553073126e608e8e331c5a07cc68b49b58cce136a4b5c527070e14e24afc5491a79225617f889486630cc476684b890a70b5c165885292ab225c4958305122d23d617f88f4916f3b047e14889884e3a52257c50d095d14162828b9e854b00cc1524869841e2222283c5590a0d00c60188e76906f142472c48358cce3e3a408c5f51ce51fae2e28efe87e30cd41f841298252191c31f90151d351ca6312829a8e170f041d38c528d67354c0fb8d148d631ac41dc83c118a11ac66d183bb18b106c61d38d9a825306c409486b0875f37ac63983af1bf11ac61c790008d1b003c00b80788253191c31f81291d35194e7d9821e8b4b0fa41ee87ea83ff07fc35886e2899f3f1426783a907763782267cc65074631b222dc93307d224c2094c129202904f6008801900f104b62918570825304b432381b10c7e194c16d83870a46255423e807510223c9c2a385590586019c32a85650c9a20d405c8fb91f760e4c2d281bf01563b542558e0b035e3f4c766810b023e03a421b83ed116e04f40948a0913fa1134434412988b625ac4e4888f03c606e409481ff0d661a3222dc4cf1ca21b8c34586b1025207fc41b81e310a904f639483e912be28144e789b9027a116c0f18efd0e151ca638e84cf0e5122de68788b707d2249a45bc71d099e06e441748358a8e15c2096c647036218fc32982db070e148c4aa847d00ea204479385470ab20b0c03386550aca19347dd857101723ee41c985a5037e02ac76a84ab1c1606bc7e98ecd0216047c074843707da22dc096883515522784527888f027a116c704875a906b3ec450389d110d220d4097412d87d21ca44338a05139e04b441ac13d1c12116a394c71d0ae606240dc8729106a214c35e8740916f350c4a6882f124e06e438e45a58c4a06c403b900f036201dc03a88b70b490d5e1ab8e3292ab18fc323895492d31c7c665841d08063342113c22714892046408901492c30f9c1f283d9146d23c628c834a91bb1cfc19248d3891e126c5214471812e11c40a846e591ba1b92408c4571021222e1d18c42902316a40d880c701820e1403b80750c8e18fc3158fbb10220a2c7ec8e931116233e1e988b7872e12c2445c647043206c47dd8077018e01d4060863f0c5620447ec88891f9a3e6416d82589113053417b484d909a347c643484d881e109c64248118caa194c14c80d91f0e115416d816d1e111f9681083e9166d1b9646983dd11b106c60d8863f1e4e191c31f86e51d351bce0e18cfa8dcb405422b81b18c8e18fc74d9015204e19340d8843f0a46400416d82c30c8e151c2ac87e50de615947f5854d1f12086417b857113ea1cac372881110ce280422289fa90231c744e4896b13c2292c47881e305fa3c9479a83248e3b40747fb46e58dca0fa4434844914051b962b28e510dca1c742b98227844e2214155c4411115089e2268f508363191c31f85a90c5611f43f286f304323eec0d882c3052a15347c481d305ee2f647e7822705561a3e4dc82cf10cd0aae16588b71a01089e11383e9055326ec1678868844f0b5c165881110a2354442641b19f760864323863f0b5218ac23e85470fca1bcc2b2864d0556400416d85231cfe15c467d8feb0a9a3e240d8872b05ee1a3c42e82a91372219c4e788cd1402257c08685b303c6089c6248c8f05c20eec14589b31afd0aa62ac85651fe20aa45ec485d9a9630740fc8d068d1f400416d86470c7e16a4315847d0d1d0aae7dd82190c8e18fc2d4862b08fa1f9437984550bc20a6c14a85230a9a3e2407481d3045a3f7417b89f51f9e39fc347842d055226e44338a01021a04ac78182aa885b34ec60581f919f10aa645b8ff51fee197c37186e70d161b3442e80e9053208b421689691112078c15448b7916e0bf44da485d90ba04ac086810f13891a3e55483e912c226ec43488cf1406271c34747e5a04e15842ac8edb0de6195432386530c7e1594326854d1f123eec10c82f713ea16a414a862b0a46074c23e87e518063a0c7e783e91a353b6e76d90278c7e191c74d4edb9db64052812c3e712993b6e16186f30c8e18fc2b2864d0a46175c314862b0ab2151c23e85e1043215c47f5854d1f121cac17b89f50fca350c1f488310892251a3f2c9270fca2532601c6f31f1227d4323854d05ee15946018d0f07d23b6a3f2c7e50e953b4622289449d3716a43144c038de6191c2a68f8905ee3a6c6a18927113625343f2882f0cbe300a6a1caa907d224a2680c2d705963a444294c0381da3b425fdcc031a0240945fd4c039a8640940fb8c029a87304c0fc8d42a04b07f40fd8ce8a047048c617502192720f6c4a64fc5874e) (q (ReplayFast.packedGroup 6 0x2d4c2bc82650c96190c4d98f53179a18a4556860d12fe00d419688250f6e25cc4ac82310d461ab403dc07b167d05765e8831f00660c847808b5304ca01cc00081a70c96190c32883ed087226cc5e686290c1a25fc4c489a1134e0bf41f7821b116626a4577830e80672e141518bd102ba2d4c7ad8bbf04b601cc0008033179a18341898ae1160e15dc209823a806700cc152c0731dea0002019c2a317a205745a98f5b177e01cc0008aad054a2f344d98ae10066118434086a9065a2c1a152c2a317a205745a98f5b177e01cc00082a515c20c4e7a584e906310a8e0ae8b5300e6000418f83210a36161c12c800f1d5e0d345e683a7176508ee28680391e86167a0aecb07170a08b4039800109c22cfc0ae821b15c20a6401c8b13155a01fc11d84dd0119086e0398001136605f64d8821e82bb0a8c5e58199170a138459f82e1063e0684570817d02ba086a151c07300021b1c189802f01d22f2c0cc864309ae2e142708b3f05c208b4325831f17a20a54315860f0586274c4f1885f0cc20a8a189cbcb0332190c26b8b8509c22cfc170825b0052069c325831f0356068455a8a0905222f443158579065a143430786a913c61b6c36a859f092e0c4a270c31f15de2ecc10c8bcd045a01cc00084e10a060a62270c07300022c4c1da8aac843722d4451407380e62c1c43e8b53007a143c1dc8bcd170a086c47b86d30477099471a86a30d861ad403f82e1041a035473c84e1177e2ecc11d858508c6032c1fe421b91f62c1c43e8b53170a09941dc8bcd00e6145c01e850f067e00a40d381ab03320684556808304362cfc17080d5156a2efc5048585052216b247dcb0710fa2d4c5c2826500e600f428783b9179a0cfc01481a7035606640d086050c4a23dc5568083043638d459f86a905c21b5406a8ab506262efc504815301ba0a445ef48f7878a2f2a039cbd1077601ca369c219167d01ce5838aad170a0ee45e6821b167e21f45a9857904da00f4287832d05c21a8c35480d50d6a1b6c5df8e791766152c36880730da62cc45e5487d867e0eec37548259eaa099435a86a303bd1b4e2078421177e118c5e546838b16096233ec4e90ac5023e0e1808f07aa18fc32a856f1e463c9a334c03f16e118e631c888f07ba21f231cc3db12b518260ce82f48b37197409d8491015d150e22b84da8a8317ec667446589ca13c42d6433588ca0fda191cbf11949060e2b78182862b13bc27b82571f2508de11b8c7b0772319a151c13103723ba2150c3bf077a319211fc3a90776344211bc3bb078237d2111c54b073d00160028a9284173d3c0d74207840e31441d18c52840f0eec1d48d9a83d70ee45ea41e98806106c6384007806a001c71a41cd87820ee463041c99f2231d41d48dfa82b313ec2768562822313e4275856281a3034c267409f86420454796807d8b760af2035c23f0571000e0a0817880032dec18f800116762bbc10c821717262e8c1da8aa0800323ec12d8afd00520c7c00082e116961bac7b3803500062e9c7bb8a5b16be2b4c0fb815b03ae001e355867d013d000e00082e116961bac57e803506420c7c7a68b9711f6096c014850d065a15dc35586a90d061b6c369846115a60a2c5af81f70006166c16c400395fa00041708b4b0dd60c8418f8f4d172e00d419686ab0d06118456988fb04b60a2c5af802903ee1aa436d86a30d6a15dc28683351ece07242cd80030d2607ac1054003840a23da000c8fb15fa0c7c190800116963d343758b97006a000c1458f77000e2b4c5d386ab0d061182001c321063e00045a58f4d172e0cd457e86eb006a3d9c47d825b0052072452c831516be07dc0eb86a30d561aa435a867d0daa081c10682230442150c00181e905460a84004807d019609642c38ba7013e05640c8863906461824188400395fa00a45af81f7063e0c84485400191f6096c57e8029000601ac5af81f7053e076426e800080d7000c57e8007006a00bc53a8aa0800f2bf419685d7174d000e47d825b15fa00a435186b50d86000c5af80d100d6138411d8237000e078c1034003853e2ad400181cc80d71a8c06884dd00d5034636186b511f6096c73d820d0106001c1488c79047501ae16186a30d861ad447d825b14b200a418f831509c215042a1823b046e001c08880cd01a20a9c1038221122e01ac41281b90cd101ae18f891715fa29640148315123a197c31c8191037201aa47dcb1b15fa2ca458d8afd00520c8479f8b5f03ee0a7c47d4b1b95fa0c7c1908b4b16363d343758f0104a62e5c01a8ad30aea104c1418a36916b00a418f83211169094618f83210516094263cc579174d2f561dd83b718f12ede5db8cd51bda10446ff4bb7998610742038de69743281c31441cb839601fc25f4b55898e13241c0836095672acc5678bb717aa2d545d08ef515652f561d38bd496ab132455984c50746399c5db4ab395662d541d48bb699373b3c64e840f19353b3e21384111b0d3b1628c8f5e9d8306fc055817e895312a479444d58cca129c26a4e9b91ae21cc075898e9d2703ac4ce4e83842e15f273bc5170ac539ce0a7860105e939663a286e9065505a616981689c13149c0c1472b8b721154395434587020d126f0c5b9086d35460df8cfa9a973b3c1944d439dba0ca200fc01f0a01347e2dc84389a2f199c79345fd829e3b122fcc5f90bfa) (ReplayFast.packedGroup 6 0x3a8227cc4a30f3913ce32f809d0ece1e6417e8139015e13ae250879c876711241d944c199961c7c3ec896888eb197445f8326880330b41bc837f06e6308a1f8c41b080a37921a8c417082a10046f4433d8916128c24b8a5086770c144c443399a920ea462342f983a6074430082f8866f127430b42ad855a0c2418388e6855b268418588ac822714442b141078a9a05e2009c9a900260fa408940138fa6041c0098457022613ac3af87c10ff206e449687ed1fee1b8c373868b0eb603a4076877701561e9426081331d9904be0dc873f0eb5044e08987e7066e1f1419c84eb020e1d8c08687d3067606e4404812f11f624b434388010fe21bec1a84113866e1f143c8833909d6041c486883510021d8c40485b302263c6c34386cb055a078c3d4433980ce26ec4d48457125a1fc41ed8808866f0ce419e815709d6041c19b87d30ec6200408789a908ae1fec404866115523adc23e847f0ef611d4401433b86720cec1f844eb89d60dac4d443f19f720fc2275c4eb09e620d43a944f3925a13ac3af875507c61d8a275c4eb106a26a2275c33906763ee43e9878505ae1e341f1879085b30b6435086a489af191c31544d18b760afa257c65b09a1110e0dc8ff687e30f7c1f587f0879b383416043b3821e1d6a1d7c8bf1ce90eae11e8292816707840594337820e004a0e3c30b0b35041e08381c7020e20d419b875308861d5a19bc44508961f7a083c107087e242a083c1070ffe1fcc27e84eb09f213cc3ac844f106a1f82083c7f309fa13ac27c84f3020d07661858f051dba3c420e3c1c70ff223d43ab41c7888211143af4107889a1d6207ac1b50276058a040c5eb0cba1852012c1a30cad00862dd82ba80370514178401380420dac4dd801b002601e2010c02501560082012c337067612bc6ee83a918c1008604081c700420094009810712e61ec40ec827f04fa335a040c02109fa0cdc19d83ab03ae03d404043ab818626ea197ce411b3d076619b833b09ae36ea088c8b51165020678b8111010237720ebc3af075637741d98c60838f0cec68e833707463452010c02104b60cec0e38e95134e12bc0eb81d902ee0e8c6fc41d9804a004c08041d787460cec19e8df7082233220e3c33b1a3a0e8c0104111875a1822010c3371a2a096c4dd8021038e1a8c0888e35006a030c6304111866e3454284850d1bda37bc2d48110838f0cdc68a81c70a1a37bc2eb8d9f1d521aca0e3c3370676377429e8d15038e0cf46f183391bae0cbc7548d530d66147c6cf86930aee15fc6f7828d1afd02061da8c6080430cdc12d8ea91aa60f346cf8dbb004235bc04086a303ae07647e3850d052237ba040c3370676377419c8dd709fa009435a86af1cf207b416f82e1053a09646bf4021866e0ce46eb8ea91aa6147c028833b1bba14f40e3833d1bc6008427c8219042e08546f68c610bfa142441b803501021e241f886a28a7b14f42a28ded043235ba1e6c3370676377419c8dd7125a0f343c243ab87560f146344609878e31a215cc23d05760ae4322860893773f9c4d4c4eb09e614e2241c48314a9269e19d833d075610246fb497f8cc63fb20f6c51f03d925ce19b833d199637bc4b4ccd7082238024adc6450c5125660ce81051d9924b619c833b1f711f6621f89688fa71f6419c833b07ba3ee43e9491780f601ca3e0c339067a043408787c102ae1ffa486c455121716e47c148fb8b72114c7c148f79bfa37ac2078e0688eb051c23a48f5889223d42dc87f291eb10fc2248f830fe5238621f8aa8918b198c31548c384fe33ca45cc58d07ed0d1e765834702f522d618580cc916703344628f5684cf099c13f807284cf099c643826918f9099e133828119ed229e311861f0cad22960a68fca91470f8c49648a185fe3cca43ec4810936124c47048598932124c4a0482587be26aa164c2d30592243240ec5470a92195a3dbc3b7077e31822cfc50f0b3d1ce613c82711b9d1b4e7bc881d01e62122362ca0d0d8a230c18589e48d8b0bf447a46c382ee3ca2328c6670e71183e2268a4a8b4f16842d385008b3f00f459e451b90d60c0c42c45179dda145c656841b1971145e20e841f1b81141618689d289c3045c21c44dd998a105c66041e983d231bc2078c768297052c25a44d787463712257c3a3077631a2230c50f15c90d363128e76865b199c2298f26862717147bd430f809a07ec36242a58aa611a41cf42a38b120ff211dc4691375086e2c2815d88c60ff203dc26d04fe0a0c64c407380e609ac13e8d7c80e732e41328c9c80672e140398001033206840ae8ae100f6086c019815b16262ab210dcb1302f100ce019821b114a00a445081e31125086e0ae8ae104fa2c1a066cf3b118a1b3c45c407b82ba2b84019831f06422f441408b070072143411d8e350d461aa435686db04362f34306850512fe1edc4b98959177e3d6c5a980cd0af20b8403d421b82ba2b845e8828104760a9410d423b80e6000432586430c5214645f4864b0c8618a43028b0702ba2b845e88281006601cc000831f03320684556817902b6229c2578bbf1eb62d4c7a482e1167d086e0ae8ae100660c7c0cc81a11e7a2ab20aecb0700e60004363831f00660c847808b5304ca192c321819917a2057426b8bcb0c56183c4d0849313590576039800102ba2efc06e8bd10a1a0c7c01983211e02))) (q (ReplayFast.packedGroup 6 0x126c1f4816309e609ac3da41678976074c0e781d9063a04d40de87490dce064408585bb058103c607881378faa04d61f487d681e303c409a82fd01aa1dd209ac0f1039e07446948ced026a1dd43c58139036a147c0fb8c07064a1b7c36b82e9100e18dc061874b0782312a09ac1d119da074c6b181cf1a5213b427a80ff0a3e07dc6038d6501863d1c29c85d7189635a41c78d6d006a35ac1368579083628da07fc3e90f1d03c60e981d100123a84046c7cb010b074c0e880091d4201ce1f487cc80130be40428073001101ee2268aa880e701cc7404009801201ec3b7807383a201ca03dc00900f61df440580ab037a07640e8821f101a159c2ac874b101901ee004865d011a1b84384807b0d4202ac3ba84950ee1023619587490eb901ee32e8009010a074403d86170ab2087c04680ab0ee9023604680d587d21de2046c1d10ab202ac10f407b83a217b43b68073815617f2004c08503b207140a98e81011a0be403d818d027204dc09a87c90f021d343e58e75093a1b8c37386df0dc21b2434c86bd0e1201cc31b85e90bce08ac11481e303ce079410687b90d761adc27584f30012138c16187ad03aa165c078828880e719740e981d10c2618542ac8595043e02740b380e900e501ee04281531d02023417c8023002201ec36c86e70e8639d43c187c90faa17b4173865b093a0cdc30a859501aa08243d7826d01fd08260ec81d309da073c14c84f30f76078c18c83b91a8d03562ca81d301d209bc14c87ae80f71a6404281531d02023417c807b0faa0824758407b8d32074c0e88e750dc21c2406a87cb093a3ac45c4809d01d2087c2ac860b0b2a01ce14c87ad00f601cc67840d581aa127425187f681ff03fc64042f989da13d441a85388413074404e85fc81ab39d437087090cba04e40e888a10a7a02ba046c08502a63a043e7808d02721f6c27684fb03a2203432f80af013a13f2046c4a10ff902160e981d105f20bcc17885730bca18ec0998193028a02143ed87930f8e20143be82cb036a023410480d508bd082638786e91fee2032046c1d9010a1e4c2b987c703c61f6c16581d303a20bc40a2877d0266056410f809d011a0c1c1d3820881ab11f424284d9101502360da81cf064a353c373869907620592042c1d303a20bc40a2857303b20c9c23a849103c615143b782cb0d42035410e81d303a20bc40a2876f06121da417c859b096e074c0e781d11a6a34b46738d41041214fc042860d011a35841488c9081ab0c240ec82f903c608742bf82f905be13fc0e98023039e07446ad8ce31a5634cc284853f01aa0ff46ac46a183a217f22cdc6a10ee515160ec81d303a20bc40a2832708ea15cc24881e3061a166c2a285fd82b2087a2a2c21d04130be416f81d309da073c0e88ce91a6e34bc2bf8d5b0a8a021473c808d0d6a324c3518319041235522cdc30b0ab61f5a2bfc01309fe13b427d84f5003d03562bf8f6f01a912463dd830b0ed511d63c1830b0ec90c9e0ec8475064e078c248447583a60744178814505e617942b982f90f761ef423a876a864f073c2b98491064e096c16382dd1a7512460e981d105e2051417985e505f21e0c3c3876508eb06d4248859b0a7a3b4a193c2f903a6074417985e505e205140e7813309da17f43b787690ee6197416583270dce1b8436e87090d4211d430b8e4b0b2a0eb414c83191a8d1a8624487708c2706d476945fd85f217f425184910fe9182632e89c88bfb073c6a682f903a607441788145096d15ce0e981cf03a20bcc17886451ed914f62ac809d043d147e0e781d11a5207e467644fd8ac6087a27cc1fb19c913ce16d84eb83a6073c01044bd8fde0f6c40343b38eea0bf43e543af8ae61cbc47e42878cce13620ecc1d9050e1d9c1d784ad0f450ebe1f487a68653374c684826d1af50a1e0ec84fd0f320a1c3cd87a70cbe074c0da83af05fa0a6414a80e905860ca21d7c7950a3e076427e87990f361e5418381b50f4e197c1d9832986521b9c34c84eb1d490766143879b0f560ebc3b3830b09e61e5425e86e70dbe1a6436b81d90f420be43cc82e709f201ce074826f00e507663cd813b092207643a844f38f561e6c1d78767061606d414381d309e63be43738699053203a427c879905f21e8424880f489f31e6c2528ea489e70a1c0e982c305290ebe14381d3075e0b0c29e83b38f360b4c3a843af8f560ecc3cc85ed0f360bfc3d3865f0ab61d443ce81b9062e1b84384849f0c2d0a1e3cd82870f560ebc18582ff0ece0ecc3cc43af8f4e0a1c3d585950f36197c1d7876707661e642ad85ed0c261d1437488fd0f36074c0e782c30ea20b340108796875f0a1c3d585950f360ebc3d085fd09e50ebe3cd87a7050e1eac2ca865f05f21e642f684f9075d17f63a286e91ce913ce2488080897b1e6c78887508767074c0e8801a850f0ecc3d382870f36074c0e88ea109e6087c312862107d213643d143b3876613ec0e880ab043e189474e8ec10d8e382c7f443b38f36074c0e88ea107661e62143c79b03a607440c9873d0f32070c3d1828707670bec1d94287850e0ece2d48794850f0a1c0df8766850f074c0e881930e7a1e643a885950f36074c0e782d30bfa12f4371868b0d920ecc143879f06261e5a2fec0ed0f3914f614a87948a3f03ac3a8407383a601cc68642f9829e0be227ec1d303a2) (q (ReplayFast.packedGroup 6 0x1ae413182c30352131c32784c9067216142bf859704e209745c182bf08563ab45bf459784be1ae419c82630b0a15fc13b84c7099216947568adf08562b5a2c2c4c903f607dc5828a6508561474580433984c60b4416a84c710c9097e12d859b04be036c77b83388aff2c142158aaa8673098c2bf827903fa2a32131c3390afe0ce42cb425f84be098c5ac43398baa0b0c19c80e90af50ce6161864f0352161415f85291f16144c15e858703aa19240d18339157e3bc452d4339898e1324161864f0352161415f8ead057a161c12d8271090a1ae412d84c70af62e1c5bf8b8308560ce408145858b0a1ae426384c904ba1694756873b0b4e2b8c56f8ad714c210ac093882c8b4f161412e85a50e760b0c35c84c704ee2c245828aab024a10ac41645a5958609dc5784585858616142bd459b8b362c3c13d8abe8b3709dc13c8aec8b0b0b0c32781a903c20afc12e85850b2f09e41388b8e8b0b09742bfcb0f04ea2bea12ec2c31c1e2b74579825d15f509be1378b2c8af715ec2bf8acd04e22b422bfc27704fa2d722bdcaf7157e09cc57d4573898e13242b9426384f22bca12fc26304be2c3a2b9c52706d115a62b482d505a221822b4c82905a6248229fc53f15060dc45ce455d961209dc571454586e60dd454143c5878a2e3c1328b588a7f0ddc1b78a768a7b14a429c4361898e13241b0452f963a07e4539435588560d521e2c26d04fe2d22135c4c5098e09ac33783c515bd0e0e26384c907060d8228fc5770af2147c5824521898e13145a7866f1761147e4ab8af289d713ac46d45018892114451241258246049453744ff8aea15dc2bc8e8b16a10f165e48283160909ae1358aed157e09b4564426b96d62d641358b0e87870f0c1d283c4878719b41e143c5878a0edc5ca43c5878a0efc77a8aa6879315dc2bc8b9912ae2d321e2c3bd074a2ee21e1c4c50992399c1cd83c3174a0f2455143c387860f1455b43fd87fa16142f8862a89fb129c3a344fb8c9a18fc2b7856d097e178a275cfbf118d138e2bd881305fe205225fc5ab0b46075225ec1f31c6512ee2be8258892316e42f144858a2616b202ec06100b90e1629b853503a9060e37983d503063ee431f83851e4d060e05c86f307aa060c1e94475829e18047c6445f829e180479583fb05e905ee110817a87e305040bd43b384ae316a19cc3391db2385c4a189250b52241449d847f105a0b4c03d43b19a1a09bc6784345817a009a19cc4ad12890cde24d8aa8814b02b405281d8866b152c28c852707023884005800d06ca0d9c1cf83cf054e0b8c32b86631d890c9e619837b1bd9019627a85290a4e0194013431d8bea18a209fc02d027d0be6295852e8027004c2d342e98026281a173c0130cd10b960098ba085c7004c2fc42a7802616f2001c013000505060098140853f004c4e2428980262812128c0130b6d08ce0098ec68463004c59b422f80262eea114c0131ca508960098bd8816b004c05a422180263bba106c0131d8508260098710840b004c738420380261c8a0f3c0131cc107960098e1883b3004c70d40278026009a0eac0130a0107160118011020906de1c18538830b00640088184804b06840124191882e0fc20c4c58d066905a628a834480d70454035416781b609420b1c44f0d1104de182869a826b25847a040ffa00e323a06ac1b31c5d02be0dc8168811b0b4c7cb40738942234a00fc2fb0d9d002603980090156007c046877e803f007c06a81cf015e01cc0558338815f0354057801f1a0a01cc05583a9187d02be03980ab03a2087c2ac800901aa07dc04681d90f761f0c2b383ae811b01cc0e98023039e00442dd802105820b6c4ac4009811a0764004820301aa01cc0a981d309da073c00880ab015e078c6988cdf188e08bc003850f02cd02be057878e8013023406a80730012076418e81d3039e07446948d631672078c153829f0f061e3c47e801f0ace197c36f88110d3a17bc3c3408d80e6074c0e880091d4212b404640d5803e00240e8807303a63a842568137011a0bec06a812901e2169425e40f18172388a06ac7b507d21eca00fc013001201cc27f84ed09f613d4705801f016312ac76040af80e600241f484ad0f1501ce17c8072810b19943164073826e074c0e880091d4202141d980af05fa01ca057c1d303a20024750808501aa0eca042c163016202141f487c2810b02c404280b1031212ec07881d9063a074c0e780ff1a620b8c0578567044a1f5c3a486e7032204343b040af815e04d405840af83a6073c07f8d31045e03c417282e303b202c425d831d03a219843a486df0d3a16bc0db821f1a9e02741de83e9015e1de20dbc0d5039e2c74014800909360fa46a687b50252229a07fc0b103b2078c07f4189837a06dc3b740b182c61efc07881d903a607440048ea10f96080c0c481d5040a1d3c30281cf043a1e2c0f18d3119be353c1198231045e02c40618bfe816314240ec81e3038a00bc71a86a30d4e12fc34987250162013c2b485b10aba1d04360852083ab07640e78c4703c61e2a0c4c1d909da073c008878b03c60eec0b3c6f71a8d058e0e881d902c61f543ba81b5100e159c32f8167013a087c2ac874a82cf074c0e880091d421f2c7fd84a10fed058e0b18085027203520b1c13501aa076407881670e921b9c34c81cf0442337c0e98d310312) (ReplayFast.packedGroup 6 0xb41b58611006e0db426283b907462ebc30c8baa80db1bd437886850db600dc213803b00620f0c55984c3098a38c44ae8d12808b11344d14037806e3d1c0164037808a00dc5ca83a9043a2a8a022c03703be2e5201bcacf154619b41e08ba4805f13c42748538805b00dc01683f714ed00b6092802f0586190432785e3005a00f401b802f008a07dc5348125150601b401886b914fe100c78f86ed0dea1a7c34283f3163e29ac530828f0789011601b8125150601b4016803107862acc0228a5d07ee29dc23083c7024d011601b83c315662b3c53d81a3008a29da0d1c037024a2a0c036802d00620f0c559833f08c20eb4093c53b0e622a22092c5d5154a01b401b8031151a0e2453b81250cf6255c53084ff1fc9049601b8a8d00da29fc1f6857703b901b61b58aa5006e04945414037805e00b40fe84c309921f92016c02f058619240d1864f14ca00dc5848127005a2afc2ae806d06722bec4bf828f05ea066c2018aff16aa2c04215887a8337218c44382ff10b501b601b802f05860d52016ca65005a00dc584837f005e049c1618031098e01b45828407163e19fc339830f0afe220201bca6507862acc0d6819b006e09ac0188aff070617545808b0f06e2147c7f2403794ca00c455f855d070617543188b01161e2bfc28f840f06e23092017c02f0bc200da038c071159e0f0c5598045172a0ee410e8bb883bf0e9c5d24071874e0e8c1e18ab3008a08745d2402f805e077c0388b9d07862acc12e8045155d097626284c907820ea45e78619176901c60388a83161200c419f850f07220d3c7238a9883bf06b40cd80c91d962e7426284c907462d1a038c36b06c215145d6402f806e00bc03885d7151901c6532807114c2107c01c81df0af215dc12e41df94ca00c451b412586d60492038ca650a1a1654018867b14fe15dc202859d0e6a1ab40ef8a7700e207720efca6500620f0c5598045136629740ef8a8883bb299453b803d04bd04961b0837314f101c619f836f00e100be01b812506fe00c413182db03ba00bc26f85750a3e15e42bb853504de0e6c091852f0792299c59343c9898e13144ab83ff16322c521cdc4c7098a2b1a137c67b05162d420eec26306fe09bc1e481dd05222c3c1cd853e87930f24137c26304de0a4429d839b873626cc595426f83ba0fdc5a041dd8bae2bb2017c4c7098a07740178405083e0e6c1378adf15b60fe41d3800f1d5e2ba22aecb050cf62afa017c02f0a062afc1e4c12310f100be018802f146d07762ca837f006214ec6128aff005e14340ee426386fe00c42eb8263005e0fdc29d853f0a1a10bc1e481dd8b3a1cd435681dd03f238ec54f453f80623a545d4453b968214ec5d48aed080619ec5e4453b9682106c2028a9b15a90fde1e18ab3035a066c13543c58062130c263899d1336112419c426f8cf626cc59a426386fe00c4587851f04c62afc33d8b05080a30942818afe84c700c426184c90246210442383e3109104961bf81250986131c0d4d00b0882113443841258986131c07bca1b143211244374037835a06a40cd81a314de00dc1b58aa514120ddc1b08b64806f066c0d48263035a131c0d18037154a28241aa81250d7221c45b68361156100de0cd81a904c629bc57b8031035a131c0d184c5006e0494504838916c217541e28b78806f00bc01881ad0352066c0d1826f16c200dc33a8681071228240368b6d019e101c07b406d8c82193c35c85e2806f00bc01b8b0b009e01b2137c0310a1e39145b686b912ae2de41378b4484c72bdc53781ad0352066c0d18acd04c60fdc504452f805e07e456c43f7959a19ec5b6802f006217541c1863116f22d945b0857706e23692131c67b16da2bdc21f83f716c2100c131842f80623a521fbc39b13662da41d38b7484df142c13743ed951a29fc2078a76878b3f942ba857707ee2db21aac6410c9e178a19cc0310986131c421884708822112131c36b06c214fc0388bac84bf00c453b872d1519097626384c514d619bc53f407186d60d8453c837d172100c601885d704b900c612f825b04c600c45878b59171e09f457680db00e22f4c77b8a8d06720d542818ba886ab100c1be859e867300c4587825f16b209740fc83c5166501c62f0825c8063097401880710bc22e1a038c03104be2d2457d828315a2036c12d8ef700620f0c55981ad033601c45be826b808a0322038c03115f629cc1be8263080a097c5a4825d04d60abc038426b95820972038c52f0b3d00de017804d03f201c2018c26304fe09ac57f840f05022afc12f8af304ba0fb401886ed0cd60d54578853b00160ce2018c50b04be2bcc12d83c3156613240188a65007e147470e8b0102ee0dbc54a803706850d5613f828107da098c1358abf067210fc005803f0ae62c04217835487db09742f08b08878b0abc73f433984fe0a0455f825f15e6036c562426b84fe0a0455f825f15e6036c12d8f0684c7098c5828bc904fe2e0a131c3ed0d7219ec135425d84ba098c5bc8b5d04fe2bda131c57b0a26097412f8b450b0e074c12d86490352068c3278e0f14b60afc17b85ad0a520844009425f84ba097c1348265161e175c57b425f845a097c1e28afa84bf09742eb8b5c84bb097c12e85d504c6157212ec25f0a260b0c32481a90346193c12e8f8b057a0afc2c38a5b0a523bc40ea426384be))))) (q (q (q (ReplayFast.packedGroup 6 0x126416b889e89bb09f413f8caa839b07346f683bb18e9093e1dc83a31b5505260a4824e883b1b5c20e84dc8daf37ac6f78425197d1ae636b86b88d9f37b41de8dea80ab01542fe46cb8d961b3c184830b115d1b6e13f826919e91b6636c8867130a0b5449346d98db20b4c168882e8db3211c16b89068b170b5c41f455d857a3e2c0f243a5874a162a206c40d0aba37a236bc3b7077a368a369c56912011b3e4c2830d11991b2e4798a0b060e26b2356c9ff061a2322119cf8b046517e62fc86ad077e3142360c28f08711aee6cb83b91b21093e004824f05ed1ae66d983b91b411ade07180ce83bb07640ee843c8d6b246441546b385ae0b2c42846a7801202d2351c6a70d451ab62fc8da08c2b185443545738ae620ca180c6ad0d66261418089ce8d672f04183897a8d5b23345e088c08d4f255418582fd123d1a8e44f8895112d1a8625084a5148d1a7e12582f28d3706d434d469d86121a6e32e8d4a8d27291c4ee82ff13f51a2663983bb1bd51a16317831d09611a0e40d88d7089e238a127c211049e0bd2236c46d09690cee19d89748a0b007c282468183b210e233fc2fd13b1151674b85451d460e6a151c8ab13020c2c4c941dd83ba0a8a327c49909362342198c3311d39162e3278ddf0b1519ee75e87eb1c1119e61e28e5c8143028405380268b13051c2c4467581f603f40134589834200940a28588884f3fac2684413884e104c6dc466f97da32240fc8c808cdb00a453881f915f10dce1b9837f06ea370a105c19d081e082c14c41fb805219b40fd81f714c519b60148a6d03f22bd2334cce11819196e01f8b9e8caf07f40fb8c00835b00a40d644bd85f21602189c4bd0625193e6ef8c628497091412582dc8c93070c06446419e42226231dc097098518de1fd84c08c5b0bbc0718258800b001404145fd8642079401380cf01c60b0211fc23f0bfa310230bc2991d6a096230ac92b059e26f2241c9f713f6218c4ff848313f1184e4178927059a24421b4c54d1cca33ec1b443a5877e0e941db8c5c8c1b036408044c380a6130a305c497092a227a2ffc6010bfd180e300893d0942226a300c49b092622622ffc949091e226a2fec23f111517e61db83bb18ad17be18f80ce8bd3002400986288bcf11fc47745e581b23e121b9cc1906e630722e1c39d099d17063858fb48b7b02540134363805a0d8c06745b789620c7425c45b189c6207a2d7c26f040a0a622d3cbef06f62fbc1ba8dd91976104c6ea45a58a760b02285c5ff0bf60e12283c50b0a1e141c693459d8c9a18fc2f142e785ce020c0ee45018a02304a2cdc5270b810c9e193837f06f230a22cbc49d1195162e1d18c6a8b130d843014369805a0da22c2cf790da622122c0c02d06cd15fe1e281ee8af714ec07c457989e23a122bbc66304c515ce16689148abb108c1cd45458736109c74b453f8a9217ec0ea406d80da218c4fb844913f501b6036844d088a280220fc1dd1d09107620e841f083237ca1b2c2f906c914ee2e185bf03a914c62a980f88a4317242e980f88a3f173c2ef80f88a030dec6d144ff8012079c26444df9c4a133a264c5a9098f198c314417582ea05bc06744c58cf204fa121c243004d130e08f80ce850736641418c9e849f093c0ea443384a2049a1b1c43306c511e67cc822484f709ec686444781b6009a220c0c5017e033a217c96d04a60454268442b84a204a409344118136009a207c0df023d1016202844b088e206c448830b10cd1016202840f061622342808a4c881f280c1f58a00880b23a41f588ea87ff0bac10f43e187c20f7c52943f787ee0ffc1f0882487ff0fdc4cc83eb132d0e862398553074107fe0ff831a87f30b8c23c43f79322262c1f1898e829b05340a4802687e714447af43ed8afa039a1d8c917076232021e4c3c907da24c464788a287db0fac1f08c8f126d0f26499894d07be323c49c43c7889a03bc1698661060e1c521e2c05f00b6033a1e1c01d02090eb601f825e87370e6c1d68cd1084232f21d6c409081633121cdcbf719b50e0e04a80ce86df06d41698ee280bb0a0c444402d805a017217cc02d05f105ee016817a866b00b419a4361805a2072151c02d05450d5601688a6841700b4105434f805a3b921a4c02d1c510d0e0168682813f00b404f433f805a3fe219cc02d178d02260168088851f00b42c4426f805a1602135c02d12bd098e0168a4e84bf00b4713425d805a2f5a110c02d1c3d0816016858a83bf00b478741dd805a3c620d7c02d0441014e0168052835b00b429841a3805a34f2093c02d04090496016834881b300b406c40f9805a195a067c02d035d01c60da82fd1a863a92036c8670882219201dcb21007624f4224893a80771134768403784a2178a018c02d02d6389a016c037077600c401b833f005a01c4548867b0e661bbc55785d5157500b601b802d0986131c264851d00760dac1b6837908b22eb201dc127085e00da018c1ad006e01b401883a3177900c60d180cf006e1044092803b00620f0c55983b907462ee452b812702a603e478f41a380da00dc1dc83a3035a068c35c8bb080db00dc03683a3035a0774290406d806e142c092803b084e01b41a141dd806e04940188ec8835b00dc1dd83b90cda2b3c55b41a3898a13245ed86191779049e01b83a3077213142648b0d0c322c0a092c4c9098e) (ReplayFast.packedGroup 6 0x33e209eccfd1b2609fc6d84101881a095a06cc8e313f60bf44ee408b867a12542f3407792f60bfc4d640758a160bca02cc2ad0d5a260a02ac0d913e20c34463400380060c8416e80550b560a4459180830776000202ac0030186015410f8b171e8e133a02ac2191e8e000c19082dd04b6069c32a80010bc214444b5803313a2323c1bc80330c863c9c06183df0c860004004864b00ea01dc02a83950c323d7c00e862b095604041dd808280ab00040d581990342026c11f83bb004e3a5417381e88083094c3788a7d13fd000e00180c70182030c3468057027a084c02085c900b2022c01f8291151e015416e40d986120c1c46d408b8082000c79c80030d1a030c06080c70426010402c85d91a2e174c2e4805701160b7406c8521043d036606186d31ce607ac2d682c1033a3a1c259408b80061a3406180c1018e084c02080590bb2345c02b85a9043e14843698e73096607aa02cc28d0dba25b415883ff019d01061098003018e0304061868d00ae04f402c82dd0b76010401f83ad151e07940ef805504ae3dac10f40418426000c06180570082198c10f86290aaa1cba020c0030bc2345c109805905ba16ec02080c302f2178468b80c30661010606380c101861a3402b813d00820d2c0138a8b00aa13a402983ff04ad016616d821300061a34045865b01b2000c10982db00b2022c68b80c31dd605e625c81ea8117031c061868d00ae04f410f808b035e05b477581ea811705e4175829880b3084c001868d0116016406cc0d90531022e2e785df018e0304061868d00ae04f401f81af1c72196c10f816d028a051c3a38fb303ba116202cc0031dd6177c16d8213018e0304061868d00ae0d0c045805903d612e422981830a3e130a02cc0591dd618441b1836508a611b41d083a48117084c00180c701821a341b084b90116114c39184c286c33bac06181ea8117000c77585cf0bbe084c06180570116133a1a1c6d30ca616bc30b42138bae000c109871f0ac225aa181c9cf0606282a109c00311e2000c346821305b63bdc00185e1042638cc16d85bb04320d0c2be83610cc615842fa8f9f01f10d8668b855901861a34161802f202a177474282570b120ec21a1c003042616ec06180570e3e15841118f9f05430d541d242138432000c3468057027a0b7401785e1202a17340d182131bc23dfc01f82990976039a109c741018e03043468057098618b41d082990186196c0b683a48007175c001401f803e04444e641eb83d6084a129c9df0de1084e1508df10782318a0e4c84d190504761b0811281b30b6c387409980e6238a04ac3dd1461000e03b8075018e030400480d9012a0b742dd85bd023a033c0f28099012a0b7403b8009018e030403a80d90b7616f408e80cf022a030c34d8002823b06741608e4d1d75000e03a80d90182031c03b8009012a0b742de83ad04ce0e1c1e988350006030c067811d099e0e2c0e4825304170fa41ee8996812b0e1c03a80c70182036403b80090bda009c04a80cf05b6082c22a8de101320f4c10985350bba0e142b8828e81b3030c10f8003843201dc03a8009018e03040618343000603640138141070e026c2a58511022602c408286190e22323a1a1c835001201dc03a80c70182030c1c3838f0a6e14d413585dd0b9a3af40ea859106860b74089854505121ccc31588cf08f116466f08e331f82164414c82dc8687002416d85ed0c76009c08083d3114a0a642b883428c77002416d85ed0c76009a3a7cfaf07d20c0234dc105000517b606c840d05310ec613384c1130625e44d0899d115a04442f6849d0d35099e13383b08c43291c7348a408af7188430d857a8b7b0ac420685bd019d1d3657784ce8e930f94812472387a6323c2b68b9a8a3f147c5cd43df87be30d439181348d6f0fa445b45ef8586134435945458b7617f2290c5210429109612b8f990671103606f86b6873715141cd842508190b2641182c5104d089e16a82c8807300e411342539356212422489a482bb39b427b815c81c7038c06f85ef04a51d16298839e8e870b5416882c7109d153e2a7855303451876437898d01d623522d6cebb09ca13c40d6861d0b591d06288901512d6323a298c54f0a610f7e80c8fa310fe0f7c447413181d604c239fc22f191d1cf64ce8aa91305147e2a785530a3d1b4e0df8eb48b1726ac1ed89988ad31b4c2b4858b13011cee4ca899d07c6267a2bbc57705b91cd62b3871c8e6700240934045888a0112398c3d307a2065c0d28fc88e5f17dc10a45218aaa1544290472d864216ec1b0472589ca3d82391c3db146900d601e80348e3f0aac089457b864215ea38ac2d70596215a388c1291fc1183e09483548117022c15280f88ae715cc30a42eb85d63dac12c42ab89de139c29c403980720aac4474039888a183a01ac035007230ea387ceab0991086e21d8437022e086a35ac3d70b2719343238593045d10262048e008d671ad435989b7059e218a2c4c1bf030205e40d083550b111c2e49189410616226237ac30b13951bc645e88e705fe2322377c8e311be112440c46ed845e0f5a33ec4f70cf9000e00480028cf70e1c33d46dd8b0e2d0a27ec66509f918b62c7862c8d2f0e1c70441ad83c206b22e2c2d70d2d151e2e289b884d7151c1354229801208a2350cf130d42238a36bc3a91b51193e78a864f0936)) (q (ReplayFast.packedGroup 6 0xb741578e2d00e6217203bc01f00da238c16e810311060abc075866e808300ec02080068037086404d801b043a383401d8027000e178416e85bb0582036403b80f5099a095207ac499134101de4ce8077077e313206cc2091189026e01d8027000e026408182668133267424d88ac80e30d44038842107d901c61a884091bdd00ee2f08007004e086416e8321007609b4260810301b60194038867d150101c60a28ec080cb198c4628ed70c8e0ce201dc071043200ec032801b092601de03b830306120bec4f140658206099c27c403b8b76087446282ad04120f32013c007043a009c01d828b0302019435040738dde1274310406d8c8224f2032c28b0302010646285f510fa026201dc027000e178410c82c300821a8400d82db00e601940368039007613344418a3d1386110c2d986e30dbe1b3435e818f12cd019610e8e0d000e178400184cd0012156416189fb148a24f4349866d0a2209ac2ee82a70aca0eba020c2990006002410e856100820192039c21d0f6d019614c8027000e1784001800904320c3416d88c50bea0a240f7887d0bfe01cc341847110b9009e00385e1004e0a2c20e8421082a271a013c299004e0b6c10c85e1000e019406c8007013605041a8409b8bc208740eb854b0135036610c85e1000e019400d821d1c1a01c400189d11c2a124c06c8415082e102c6b88d8105c2246a06cc03304d1026e0eb8e0b1d81019603884930679009e0038065004d01c60388415082e3702038cdcf084236ea032c5610532000c004821d008338346da80fb01fa23140f3806502863b02013c8c50bea21f424340078136178400182190586001c16e83210b76009c132826d05620abc21c804100e2036403683090c4103666188d21076207e46af40719b9a307c6848d4d03f200ea020c21d0cc6231432385f70bea0ce4206801d0302088a013c73d133a210c22484510e76266c1ab898c800f026c2f080030432087412d83290082054c0c080fb01fa0a2c00d807103361a4c0038449004e01b431082ff13b501c60208219043a060407d8e0d02a6178412d80090ac2157c0038663118a09441fe8289087203d2020c0030bc2026c12d83290432087416180710516012406c804101ce09640ad8235071601b211ac0091a3e37842dc8681034a229411a85110a4e14fa12cc9fb11c60c2c52340d98516002416185610abe0bc406c815b118a0b6c12885f10512096407a415b98e62aa4669815b11910bc62fb88c480e327d410c82c305320c44074804100e215f407382f305e219140ce843909062aa41c5c62106161bba194cdcd183e34246de837d1d290c462af85610c0a0b0c10c89f5053203a4038825b001208742718311118a09440f382890a4e10dc07ac03907ce03da038c9fb148a238c7fb865f0dce01c434c89dd0afa3a845218a47061603d204dc38b02a608642f0819101ce106c10e8329013609b41328077000e113403fc83b10960bfc41e407780ee2612003cc731ae637ac690807f0a1e001a04dc21d07160ca410c85e10322026c10e8181028319f4744409b830203f40c880dd004f36d4706800913a214442cd853906ba009c0a08f5f01350ff664683fc862331cc6b98d211c0e2aa46c48c4905c21aa436a8310871708642f0819101ce106c10e84e106520e2c2268688865317840c8821906520b7413688c50bea0c4c45c44e38532037433188c50bea0ff2270c2190bc20644073841b09c222da073c57d01ce138a0c8c8f7032237cc2018e02883737346e9841b1b7913862f083290206231427085168653086428f829905b60ca228fc55f0ac217840048251118a17c40f385f50512149c7478f7111ee03dc0c883411be513e624984a1115d138e17982f10b1a3c72270c5f70601121e24384a111d90cf645b857d067a12ee479848911d911c606c88e30afa01ca156c5f70bea21f4180401f803e1b2c156857d0b2e27fa205c415082e346461581f91aad0e966138d5303f23452194c28b074a0e6a136c0e70afa1c9a132c26506510396072847084d309ac08942658db634941328d8c84ab09541368269118509b66c582651a4509566e78d7904da341a071c0e304a90fb62058de2874b0fb47a64223844612c41d244ab8aa6396a23dc2e308f512161dc83a71b6d11b60cf81ab09791156251889a8877079c3144383892e2aa2048c0910705103606d833887ff0ee465b43df9d0a0c8a151c11b017a3f5a02ac05505450f1636783b7077238121d8c923155224f2121c86904860bca12cc2591e9a13821d6c021049d0a9e2cd81d5054e1b021d0c2951aba0a6a031c063046507d671981f483530ee45fd40f7835203da127c283044e23fa0d8c24f0362368a1c5c4e30b6221ac17e885e82a3005c0a843658c2a1c542b941dd835a19e209ec1dd02790b164878923058a240a1b1c1d1059e12fc09343618a4e16021a5c0f9068708842b84331844207520efc1df1a7d0c5629d82be82a300540a883c4861b002c60142eb9f2639fa173c385059f15442aa81248593103412c428d83e60e420fac1f50875089e11382c885071d0c141883d059620e2141c2d7059e25ba0efc65703bd09fe6a28d0284a708bc078423f878a3aca109ceb3002e0c52093c5d10b8e049c137848483d3149c29c41df89f22fe20eec7391a0e09d469141838506) (q (ReplayFast.packedGroup 6 0x313c7598017053202ac7c2403199ee001c627821d1b1e14240f98d831d66016c02f804b00163af4604852903e201f42f08d8b06ee33dc5ab8441006232741339022800f3acc02f800b0a5207c41e08d8f0a2201f437b800680ef02ac03b40d18c7a256a056c00905b101de03b85110a263954056851101a2087a03bc0051cca002403b855f04a202b40038663037e056c2f180050162050c0bf84f119f60c0a0bfc55f001212b417482251d1e0e14293835508b2383421e415b8cc60024312861b040605fc0d0822080ef198c0a18009043e00140df81850b52168459280771d66056c18f82110bee0cc20adc5d714b608541d6815b059d061626385f70be6384c0644157858e0b120a1c005020d04be0048289099102b628a8f47015a0c6408340ad815a1bda071c5150a79007e742801e818f21bc50e812f13d103060a180e280f304ec22e405382ee179201ac10f0896406a011ca2b155227ba002c003004600141c3851d0d2e0d7c03c803f12d6144c0248f4701860a6c18840238cf6001601180051e8e030c00186b08047001401a8f470186008c3318511000e157c2fc800904a20d342f140238a2200147a380c31ebe001c1034005804600240618ebd1e8e055c2e385d100a616a408e800107760012029c5d10b8e144416183ad049e161c190872d044a15ec08e4023858600d47a380c70182030c0f584cf039a055c2898ebd136a171c10d818507ae1c8c291856d00463e2c15d858703a9008e06380c10caa033c029856d0a460b0c261840f004612fc1d641858ba2171c11d8185035e069c000824f0992168c1b280390bde2cbc2ad8403178506be298834a830b0c8413185310685055e06380350586167464789b500bb1f9431c82d713e500d61c780570556031c06181c9042a0c7c02e81130baa3d1c1828ebd0bc200bc346818501821ac426f8c4503d6133c11b87231cda09e40d7829b006a093c3f5829d02ad07261c782ab00ba044c061821e82af15a40e482b7067901761c785db0b9617542f080571e8e0304061805d05420f5c7dc8655171604a43a2846309fa11640ab8311849e1ac2150c0c31e8e01741c782ab00ae170a02ec38f0baa1784017868d030a3d1c06085110dda0a8419080011eba093c77b805c85430e3c1558057073a030c80a85cb1e8e0a8216cc289098d0ade16b8311108507264c183df0392322c71a81f705b1056e54e8b73162e0ed45b3406d82b601b20dec2b703e103f60de88470372261204cc1bf02fe03ec07e809886a321d41f48872865320d476542fb86ba0bea083c1bf020d047e2958e5e80c3018408f41bd837606f441e42fb83b202da17cc431083d0b9615583290a22405438f825106a90266353809885a328cc1ed8a4481cf0be41b340d981ce0b9418380d8812f013460540938d62024c103405d95962d8c57a8b7706da0172012c09705f60092163c97105a20b1c4db43458bee131a19ec3e712110cee10680c8865313d4276853886470c8c188cc8b03ee0722182c5071cdd0bc605b82f083af00240eb43038ae21cca17dc473073d0bde4c38e9113550bc67d085fc85df23641f488d685cb3f4446342df8a1a3922105c20b0b150ace46c84a5145d0ac63a4845a855b00242a08e7d1de61c940ea42a7929a156c4a7428d9d7a0a32145c3b917cd056e0ad8455129d04de252813682e7168c1c2408b82e6022a13ac55f086509c6429868e83d311ec25941e783ce07a413a82711a490a061ac86ec80630684018410592c204120b9c49b02e502c60a380b084f702ac36941d383a6111a139c36b080909b62c3842e84cb06d42e242598bf61a7a018c1930061095600482e4849b198c2f4408b8c0e022c25d423583063b8462d42238a7e3c3205dc35b0175082633284a71a0107be27885bf1f2507a668482791ba5060e0c1819b833607a413d8c8083d309d41398c868307060c26e8d03050231fa0f3ccef1b29075e29f82f6833709dc1388279197105ce2528172832f3a6400341919e1a3e6a05ec1f3017902ee05d83d6831f19943a3415182a239720c0cddb0752317a0b9c48f14a105b6577873082cf142c17a415b8c1601b20a2c28b1ce504d604c830c820b04d41f4900281cf25dc4c082fd115502f61e983d1017a14b202cc059019a039c1cd409381260e5206dc077020a079406d82c082870ac41598041004a033a00dc4eb00361bd416f830509d504464f78a2f06162362080c51b05f60c2442f40cd820203340888504828328bc51683e3142d0406088833b019903d635b86c4817702ec1a240d985f622ea04dc63f09ad001e2eb800680cb062423684bd08ce0cfa003c00700ca0b72024c51103d1001e0248321000e14447cf85bb06aa1c7a04cc17302da033a024c32100ca000c0048219043a17842dd8099072215347f5826b0a6a17741c281f306d20b041258205049a065c0df842502060d6c1e78049082102662a380e71c5901de00683c280e700240df8071853e0322032c003043a01942e685dd1cca0472032c0070006002410e85610abe0944732860e8083033c1778100807707941604007800e178463640278942127c44f401f80e2064200dc67f13e1001e10e80270036001c0c0816704d208740c0816701b6086403240078432009c00d826d0076001c2f080030132010400f807700da) (ReplayFast.packedGroup 6 0x5fa12fc2c30156109a12ec2a905ae0b2c42a424398260f045f042418c8e0a94711423f91063a4c471413180d20b54098407f8346404a000c00100fd08ee00082c8846f00047b9422780021832029c00100a50266000809881cf000407340c180020302110c0010bc9086e00082e48427000417c4211800209d20a8c00102a101960008064826b000409a4205800209a20bac00102e9077600081dc823b000408e41278002049a101c00106c104fe000813e840300043a241fd8002107a0fdc001084907d6000853083e3000439941ef800212f20f6c0010afd07ae000843283b70004220402d800200b20bdc00102f50746000834e839b00041a441c980020cfa0e2c001067102260008088837b000413741bb800209aa0d7c001178906ae000825e834f000412e41a3800208820d0c0010409066600081a2824b000409240f9800203e2067c001019d0616000816b0cea05c401640fd80020744173409180023e6414740878002024410a40499dce342c2cf8dbe802300043128513002101160228049195a021c28a8eb8808b011465b83a71961021e61c8045078232da024c3ff008b011410e8c38808b01141dd8cac808b000428880091e8e012474c8ef519022fb41c0838918722f746578cb3010e013c003850d1e5e327c13582df0cde14a42ee8e7f14ce01440fa81d51e4e0abc2ba8267146e011461740878a3200041df8cb501fa00461a68fe1002101267a3836b17da01241ba8cae810708440964033a00a4032014c80f01e62082000c0831ec6020c32a81ab030a06840008029157a0664531838107120f5c01981230c7100a60d08001010600a41c6808704b606bc0fc81a71e7e2b2c13e8b5a835f297c13e8a70810f020c1c681af034206ac32a838107ae0614325831f04161f9426480ab010d06be0d08ef5010506b6284852e834f0c8411341a19cca06661c68082830b190c0cc85428107020c0028e6481070274000808282ff1c3411f41678a520baa0aec4131b95056e100857c82ab0b6c2684097981633e469d80971b3207e416f41098012042205dc551025901e624580788033006405d40418c960102066c4950199016e02d8e5c824f144c093414d842639fa06dc1c501b5050e00482428177002c05d41418012059a020c58f008101d60048074827f144c1b14121833e1c8a080c66703863f8a07ec625196903360dd844d095d025616883e9012901fe29a842a809b05041f08a3b07d628e2025c1b9060e23741b7400780963374003804c8097001c662821d077630f2003c00517e63d8c1b58381198e013c025807f019a001c10e8c95190e30f45b786710d5e07b414e8ac11f6d01fe7b18381198e012c0028bf3190e013c1b581831f6d012e0028bf3009632ac0fe8c86809700145f98c8703f23254003c52903e20abc003807f19ba086402580fd192d01fe29481f1055e001c75980151972012c03f810105c2139c10a8c9681fb0b8465c404b8a52012c66e9013106a14a480981cf058607c453382af0432099c03a897d12ea03f439a8952809714a40028bf303e63acc0f88cc7002a0abc080807f09ce145410a8cc506e20f0461e804b14ce099c4bb407f8a5214e42f0807f05190406002852903e20abc0f982b5039e040409085390bc20a344d8854d02cd048631f8cc7000a2fcc28a8cc506e214dc2f089d119ae3c9c07b410183e60ad45758101000a2fcc6638515198a0dc429b85e113a2335c68b80f6820314a40e785390a16068a066ccdd00ff0f044d88c3c809b0ee4662404b8a52073c29b85dd03e2299c157821d015632e421d8075019900f6080807e8003012c000803d027e05dc0268120827f04fc01e804b013a1bac3218f270206178414a413f807a04fc0bb8643043a16da09fc04d0096000401e81218c960c7c32180ab043a189c3518154809b012c014809d01861c6c10e81f9150e0ef4542404b8c62012c01e864b063e190c05580c3043a18a4026808781ea19b2026c029063e1a8c5c68a7115f23b2c1c0804d06e60b7a025c6430332136c22b8eca807b175c00285d5006600a404e81fb01561b1c000871b007a021c35586770242012c53641218a1e0df4390404b80520c7c190824f009616a43518a70812f025c69d40c1840a0302084c14d1cf903ae07586fd112503ae0758fa480fb09040f740518c8a18f40d681bc80630c3475940118a920492003c011006233dc0038d39000a30241bd850f0e4100460088005181100460088c9d00a2361403e8d810a2a3d8c37b8389001a003c6c58419080e36340ae8d8680fb327464d84231b1a0ee41dd84631b1e1b44627405180a20e8c6c04051800e34e40268cf703f232747b1816906d60e246c18ab91b16131437c401180a200446c28005181204846c08515070204241d48c4e802301440038d3919ee2d5c0028c0903f201340908d810a2a0e047108011066a363c2848e4906fe01f2090c0071a7233dc0fc837b04ce1182028cd83028636040ad8d83193a33dc7a38c0900a235dc14b812104ee2082028c375000e34e40288c9d19ee2d5c2f08d8b027e19c4339866b0d4a2ae41a9817f1b0a0f2c284854f1b1e3b141cc84d50fc905fe67b81db1939056e0038d3919ee07e47a38c0882870db467b82671d2901f67b28d8a80970df418740318a063602003c031000e)))) (q (q (ReplayFast.packedGroup 6 0x242414f8f6503923672050cd17129a343c05080270055028641882c305a6346c48485bb12fe25440508495127d02862658d0f00563a441698d1b05fe24240b3891c8137043c0dc80ed1f2a04ac4a88687094e1bec38080791295009e01382c3106220d44a68e510dce1c6449f8d0f019a0e0c735806192a22274058894a804f009c4a3832d0561009e1618831021e026c03086e30e0a1a2c05080271266112c3ad8ebf12260b6c48480ef127d009e1618027106102861618831014224cc013c835129a11240138aa881430b0c04d86e30d1620c40dc844b06ea3a3204dc831021e018437f870503720c6c72886330cba25344a88835095a24cc49f889d089e009c1a080ed042610a44a585950411018641881b90dd21a4418d8e510cba25344a88835095a24cc49f889d089e3da201bc0011d3100a615886f3006500460758028800300dc0048011037600041028010806f004410280110a2201dc29a85cd106a07c42b28037020601142c2855913ea026a01bc011106a06ec004838500ee086412c874e802300dc03080110012144441a85c704a216d42dd854b014203c41054037806e14447f0409b8e9622a2030c037001200440308465024d018601b851100c23d7c0788011000a08642b187250cfa152441a809b0156041c0a38feb136605340aa8206813712c40a5857d0552082a030c009013613dc2a4854b01e209a40308005018e004401b8511106a030c067ceb3152e0a32063c0ab0451030e105813d03ce133402e87e50d9610b204dc113006f157c01b80c30012026c118812c8187157c00485110a6a07aa008c0110abe00240004011843a001400882290a9a3fac28882190ac63f8433e82ad0a92049414d83a100621342008c0c300220024288800504320a6c4d98391051a149c035821d0a9a075c33e83a08187172c2ed811c816b0a2c5f240a5890a37241d18dbe804f009c03b82c5004e06fc23e8286804f02940138899094a2502052c601014a128449e847d031d0296300847d031e226a044ce750e0e393a03cc0790c6a084a030c2250399010e2528efb06163b7a01dc24b0281007e2f08009014a088c0b880c30bc21b0c0bb804301d20b0c01d810b034a035c0e882db136201841c88401005e03dc00f80c680771734021817102d6002406780890076036c0b8816b019e002402180fb016900ee2e68ae70a5200ec16e81a70ce90296052800902e2010c4e880891a3e061479b422382e2010c148807708ca17240e880db85ba016c06d4213888a0a22012c1f50049046e272811a81c3038411e40638016018a00cc0170031000629b800082f7002c17d404b85a6012a04cc0991d99051e0048222823713c414040a184b608d2007c11b0996041411981470162084c64780f1072e003c80487e9093e1f72007c1bf005a11f411b80a1001e035c05582b6814302840bd4213899611f4266811b046602c40a381bf068e191c23b82130cfa0fd422c83c482f706fc0bd8d50842706fc08280b9046e11f41a3821301561eda11ec4350af22782119c4cb09360f94177411b87ca0fa42408a2881ab39d41858edd01a9045e00280b91c56045c08d82c88423178468b41ef991e04120efc5510aaa06620eec00519f5072e1bf837b1bd5059e2dd823d02ce0ae20d1c97f0cc616a4322852504a906462dd82328103197472c808082b313c42748e5d0b4904de32c855b026d014602880bd03ba080203fc0451aea09dc1308cf080df187c311807f006f0024311862500de157c2b0803680df086430f8835032215842af806f00ee10fc004862508fa000436c810307d2060c7d782f682ab134412740cb820609e413a861c80df188c30f81a30012189415080cb0c3e073422b80770aca156409489f5020601bc13c40cb8c46187c03f406f91521c742c24067848207ba015c02b000a303a027c1590b4219f2015c02b065e019c027402b843a019c015404f9c862fa4015cc551c7a303c721802b0a7a05a47cf81df1a2e0f22015ccfd18aa00ac1b5815507020f046d38daf0666013c10c806f1f6e359c6c9867104b609f40e5827901963c1a0aac00518aa390c004821102aa323c0ef864d0506059a108c1691c790556002800918aa390c1c881df0a5238fc6d7847904223b1436b406b82aa046403582c9841a3faa163c10300890b1642c894f093e24f215bc1bf07e10aa612d83b2854315842ce8210853b03d46e883a71b8d0a5e6a08db319fe3ffc608428f9f820fec14c4279851e30dc13c89b119410a3e147800517d50a3e147827919423a6464f8219052e09e46508067013a0e242a681070752328c7628c431cfa0fa41df83010e52329a14bc2791942019c04e8219193e0ea46518ec500ee0efc653854d0e5239f47d7428f878232a213cc3bb186e08741dc8ca8800f16640034187830e0a620dbc527036d06f62e381f5037909d613a8279102d09c613886128513043c7ba42838172323c37685870b3909e607680f3107d09d607680ef1155077605e846908d60772031c01500c503e607c82e3040109be21f8f2684930074124821484d7144c0d18538837b144c0de81d482b305641378009044905660ac872504d509be30d812484d7089428981d504d31524092425f88a6199c2484071800a06fc055800904be01c4141425f84be02ac0df82638a9a) (q (ReplayFast.packedGroup 6 0x3e00780c2801b21d41618035001a28ac2268495004500364f78875001a0b0c0dc865d06361b8c366868b0ca221d400382db13820434161843f0bb2114c3ad8a2301d2061a003c06b11b2264401a88750bae27bc0448a2f000e007c03d408980ae0b0c01a84ad010318bc23e80c280f706e401a859906123c2c51580351d4e12b45148a2f09120202035c99100d60c1c4f7406b806a26440798153058d011e0da81c701120c2c1da8556801b06e432e860502220cac373869911b2003401a84a31ef9003646c800d145204ec06a8034801b00340dc809d0cba1814088832b0dc21c2436f86bd07820acc79989d7000a1bcc4b28a1502b615aa006c605022228ac78580348017002c006804700ae087c00481df03aa14543a6800900ae087c10881df03aa175c1a280050a2a3fac2a6809900c7015c0bc40478016148c2938c8f0a6a178468b8104801700340028feb0a9a002400584e509de008429483150742011c10c82ac808f0034010800b09ca13bc00480051fd614a418a83a10a46149c64780b7052a0a6c10f820f03a6011c26f4029906a00a2005c07b000a0024005806b001a153401083a11de6075428a8062810f0014015837f1819018e002821f01421534779804f1fd60264031404f800a1bcc0278d1680c70d140bc400b800a3fac2a680991cba002c0314029800a00a2031c0211b5900362788005001a15342a084f71fd602642d1829b00c601ee000901280c702c410f400d801a00142a6854109d213dc2788feb0132002402b821f010e2bbc0e183f909fe0076045829c801b13c400284f70a9a15040068057043e08547f5808703862bbc2748099001213fc2d18c8505323e040f4400d89d213dc006821f00de158a006c0050a9a150427b8feb01320854006801d1fbe161c6d6405b80b616ec1b580a3015602a40c8855d03c214f4289801707ce0f9403d8fef13ea294c447865d00c501ee1b58005065a0fec7f980350a66169a031c36b05623fbc03482d703fd016e1b580051fd61344294805b0c920ac47f7807b07ce0f9416b888e807316ec0318f8b000a07cc01c84d081a315f478684b4819f0b34792404582ba0112066c1f71809031e06281db03ca07b2001c0030de500c60818279006208fa061ca2b089a008a058cc8504290286176829480ff01fc1e083bf1b6501fe62c83bd18ad01ee358836b043617e2003c0ef000d017e7b284da809f04b40e6403d99d609fa018cfad01da03bc457402180be14d400080210c8e04fc0be80210b06017c28980090ba214d432381bd04a620d402e80010bae06c2010c05f0002049403d80210b4203f40be80b08043175c002812500f600c42ea802b00be00041b5804f004239fc0508f5901861b1c13c8123007a34ec6cb807f035a33e2061c05f024a01ec00080b1824a00142eb85d50722047c0d840a18bae000400485c70ba2168c0b980fd03ea05f40d8407b80be20d400480210bae175412784fb00b9013e027805f8ba2144c29c85271f3e175479381ee809f002400280211cfe175c289836b0a6a000441a850b0292049402785871c1e3ef407e822f04f6096c2d4857d011612cc02e8296809f0bcc17a82170176064c0ee40218b8e17442eb85d50a263e2c01085351f26161c1c281f5009e094c02f8ef3033a033c268405f83f6053408a82be809f171c2eb80211f1617542898005019e01aa010c5d70b8e3e2c28980050a7a01ac2eb85130a7a14e401085d104d609b42fb8464807306540d28115067500c60278c1304860ee45898c0c802f00c427480390a223f54068852900ee3acc73f801700be095c15e807b02a217d42bb407b8a2200e475984e7002a0854062821e806300c414a82990a2218bc15a80a0806300e411c851101a213a403d8257006225fa050c52900b604d4759407b802e3aca01cc51109ce14a42fb824c8063178403b8031053500d601a8835007206fc05581dd012900e603d89fd11ca02c40508a4500720cda058c8e50142291424d88e1014200d400481170129028641a8035943a0284524807b13fa0f945228027110a06e432e831b0dc61a2c01a832d147d01ee03d89fc814322144fe8061143a028433280c30252287405883d9031e310c27e8a3301e200fc063808f0402173c2d4829a818f0014379403f8172070c0298227007e1bca061ca1d13fa02c4472899f07ca2914061866504dd030e183888503720c94371868b0262009a058c4ad01430f94522409b8206161413c407b804e0b5c442406185ae009a02bc001032d009e494893f00ae009c4a6405790621984226806105860b4c68d890900f622747318e9f123a1c5c3898e370e061c0402b894680f720c403082d3121201e600481bf01560a7c00280c880c301e424a849708fe018203cc07b1061015e418810f0cc20f1c73180791d6e242448e894b08ea346a013c0a11eca028441a8667004e114c04d8d1b0386015c0cf81a502fe134202bc0a1106a199c2298831004e026c16989091a3616ec02b889d126624fc1a081c309b2251c04f807d1d0a02c423a84a7123a254409c80d4816324fc4a584b707de3eac8088db880af24cc49f83410386251c00481c1053e02ac4a5864903920fbc02b82010301026e0e184d91062251c087893f126610fc0dc80090136227425681c112a2252c1a0816307de) (ReplayFast.packedGroup 6 0x24000854d1fd6005c0b485dd00160b7400d81df070a00ec0b68215017600540d081588037000402b821e802f004400780630001004e00280031ec61004009837f06f607cc1d240139ec6000c002800100ae0c9c0008057000a0f0405a40118cc60044000805700160b7400985d71faa131c0e285f30492087a009c0050002002c16e85bb1fd6015c1608021015a005a008c00100ae00aa003c5e10001000e0008003000d003e10880008007000c2ad8022800700a40098011001e00041618877005a110c00186e70d32027443b81c30cce0a1c0e08a1f08fa236c00d8f7c804700a40098011001e070c0008057000a0f743338d17065a0a1c2ec81c1087e00bc00180b9011e00fc194801b004601440228048805f0004161886d141e3e54372401b9d06006a014c011005200b42ad801300020b0c1ee886d142206e424685eb008e1a743728079131500b61ee8a168053003c0088001000603fc04780b90386199c1968287020205bc03340138022003c43089f107ba156c4f3801301d23e9c00080290952177c0e040298002000c0e180ff050e000400180a7011e02e43e881c300ae05bc0ba824113d23b2c070802d03b22edc26980e68027000400783dd13ce000c0558001001e0f744f38003013a00444f8855b10c2070c02b88c7094a06cc09b89cb00260e4c01489eb029e06bc0178cd908c627a476585e1176d00be00080d7028a2f7a014c13b1c9e1a540b040138002000c0e183d51f7218fc2b7856d1e4e2fd40d7814f0051004600780010bc2310a007c10507d200140088d5111ae21cc50d80ed000227d416189ed1fee1b8c345800f14421b7c35e86e70d321b2432f89630ace002c009893112c621cc076800113da0b0c4c782dd09420234782843f031a062c189822b009608b40fc82848027000402b805500560362008c009014602a40008ffd05860d4422186e30d9a0fa4008803307d2258c2b3835105de00047fe82c303720fa404e805703b604cc0218a2d002600ae2fb85d7098d004e17780011ffa0b0c1a884430dce1a640dc83e913aa333417e83bd0e9500460ec81e5144226fc4b18035056100361f488f880030004015802f002600141f3801107ca223c1b587e3020a0ac400680690a2230341dc8500805f00ac00083e700220f94447836b000a0ac40348ecb006e090a015c00107ce00441f2888f06d600f47f7401380560de4043400d805e06dc39f4001807200c400980010022028c054824f0322073c05585bb0aba387436c83e90c9e02740638021033604cc45889af0c12261a000c04d0072004c00680010156004435c8217009d013601c8031001a2c4405580a9018a02fc0d5801100420e040c1820b0b3a323a01cc00d0072000410f4039800a3fac0188013001a0044026824f00ba05543958039006602f40b680d30972117a026c013001a0004008807f0b82389401984b88063002c10b80310026003402689b10156000400886b9009f12d42be80f50d7501360188013001a00040268011097201fa026c00500e500ce00280ab1aa100c6006801100ba00c4279807d0a6e00e439f403184e20fa412e8d1a802700340188001025e01dc33180010022093c02e85bb1f16013c05c811b017a07d40098684806300340198030806b078c0674033800204ba018c077002200c41f4809a801b00440198fef006a0134008800d0cbe02ac1778351013a0fa4029898f1d36057c0578279027604e423e8bdf144e275406e8f2a80a70044082812901e20874010802f0556068c2ed831d1cad01367f78351007b0b5c158403580223fbc1a882b105ae00cc05580111d9612e410e86b8806700440068005001200cc01a81bf00ee35440648fa3009a1afc80f829f0cb23e7418d83f7202e1b7c18485991e161af401e89630166284a01ac0330016032a00bc53d0042005a019c00b0ad100a60e184b71cae136431f83d4802300440e1800504c6004419688350a66070c1438667039e02fc19480a90146014c06381211cfe028c05580a9017e16ec04f805b0aba00a41d58569019500a60fd80210535008e0e481fd08c601941e98090802300d401181c300be20d41438029015202ac0518217043a02fc019822104820184127801104f101862648dad052612dc2d1857d0475017e2dd804e806b008c01a88351a2e3d94497805b0d65013e7c58060806b008c03580351622028c02f8665031e13f403781b10b96080201ac03507ba013a035cc4300bf00d401183dd07ce013c055800500421c2c04b404f800a1bcc49a4023800a20d40278ecb004619a4002821d0351008e0e18d17106a00bc011804f017e07f401082871d96014c19185cb0012018414d8156809f070c333805f000a070c1438023106a0aac02781891fd61344010806b06461acc00286490de6024a035c0050c921bcc04980710016040a030c00505760afc08c80df059100f6010803d182a03345fe403d9a8a00f2011c02104bd007e00f8c1700c2007c60b8057076e0e8c60f8c1b00de0fca00fc0231362007a030c3b91841008e01b8c20803f0f045f1400f888a1cda006c00d006a28ac0078874801b21d403089ee800f0034517801f095a236402b8085145204ec01a848b10ea03b400385a9098e27bc01385f704ca0bf44eb401f801a28bc43a800700ae0b0c01a85a90101))) (q (ReplayFast.packedGroup 4 0x175c00889b1001a005400480a90ada000c29b835b1e620e141068247051e164a001c0150c8e003c00380a30022004c00082db0bc226c40068e150152002c0028003042e005c00c857d0286034404582a3039609cc6184019801e03d200bc005003e0dfc42e4015801200042f080071362003429385cd0bba028c0548199002a03c401280f9040214dc2378681018a080a00ac007014600042f0801113620034293800f0026002400a819900ae041425585370a160b8c00e40158002066400784b5054a0b8c07885370209004e00085d700ae04a431780ad09920a9407881048023001c05f80a9018a06ac00082dd014600240f281db042e003c2eb85e1002207cc157800d04ce038c28a820b00ea02f407286b4802300042ee85d7000e02fc05480c503560b74051800903ca085c2dd800f00ae001416082f1008203040b4811f098e12e402c8fe8801b001420083910005002e0078603004e0fa400787e5000e02a4158802700160274493882f1136253c32f80af120e04a400c889b013a085c7fd81091235002e007860500da002c10b80068017001c04e800f00020b0c4fa800b124e226c18583170dce1a645c08165123604ec2be894880170fa40134007801e000400389f5004e0044161800d0ace0fa449382a70e39001e0038013000a) (q (ReplayFast.packedGroup 2 0x2ac2a680331d9a000402b821f0a06137a001c00f000e028c008801300020b6c2f089b1001a3854054800500120054323811f000604140058017003205ec0418142802f001c0078105014600042f085d71362003408f801305b6002c00c808300ea091470886370129002e00080570149000e00380010bc2) (ReplayFast.packedGroup 0 0x50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21141 : (runProg 6 (evenMask 217) (s21141,get4 s21141 0) p21141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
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
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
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
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h38 h40 h72 h76 h82 h84 h86 h88 h94 h104 h106 h116 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u72 Z1211 72) 86) 88)
  have u96 := (R u88 (R u86 (R u72 Z1222 72) 86) 88)
  have u120 := (R u88 (R u86 (R u72 Z1224 72) 86) 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21141 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4684 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R Z5739 u96 96),Z1023,Z1023⟩,⟨Z2137,Z6774,Z2137,Z2137⟩,⟨(R u127 Z3166 127),Z7836,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z5036 u76 76) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1307,Z6010,Z1307,Z1307⟩,⟨(R u38 Z2350 38),(R (R Z7042 u82 82) u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3417⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5225 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1506,(R Z6200 u82 82),Z1506,Z1506⟩,⟨(R u113 Z2540 113),(R Z7236 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3716⟩,⟨⟨(R Z722 u94 94),(R Z5532 u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u116 Z1847 116),(R Z6510 u94 94),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2940 113),Z7596,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4923 u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1141,Z5775,Z1141,Z1141⟩,⟨Z2153,(R Z6837 u94 94),Z2153,Z2153⟩,Z3214⟩,⟨⟨(R u72 Z275 72),(R Z5088 u87 87),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1349,Z6062,Z1349,Z1349⟩,⟨(R u38 Z2366 38),Z7108,(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3465⟩,⟨⟨Z579,(R (R Z5258 u84 84) u96 96),Z579,Z579⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6256,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2619 u52 52),(R Z7283 u82 82),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3774⟩,⟨⟨(R u79 Z749 79),(R Z5571 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,Z6556,Z1923,Z1923⟩,⟨(R u124 Z2992 124),Z7648,(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R Z4350 u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4971 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1265,(R Z5842 u106 106),Z1265,Z1265⟩,⟨Z2243,(R Z6907 u82 82),Z2243,Z2243⟩,(R u127 Z3251 127)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5134,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1393,Z6106,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7133,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3543⟩,⟨⟨(R u79 Z645 79),(R (R Z5297 u84 84) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u38 Z1723 38),Z6334,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2713 49),Z7339,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3875⟩,⟨⟨(R u79 Z788 79),(R Z5614 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z6658,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u127 Z3061 127),(R Z7696 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4456⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5002 u76 76) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1291,Z5960,Z1291,Z1291⟩,⟨Z2321,Z6996,Z2321,Z2321⟩,(R u63 Z3274 63)⟩,⟨⟨(R u65 Z447 65),(R Z5173 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1452,Z6150,Z1452,Z1452⟩,⟨(R u49 Z2518 49),(R Z7178 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3615⟩,⟨⟨Z693,(R (R (R Z5461 u87 87) u96 96) u120 120),Z693,Z693⟩,⟨Z1812,Z6456,Z1812,Z1812⟩,⟨(R u86 Z2797 86),Z7394,(R u86 Z2797 86),(R u86 Z2797 86)⟩,(R (R Z4110 u76 76) u120 120)⟩,⟨⟨Z917,(R Z5702 u120 120),Z917,Z917⟩,⟨(R u40 Z2036 40),Z6719,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u124 (R u116 Z3117 116) 124),Z7746,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4712 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1045 u22 22),(R (R Z5747 u96 96) u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2141,Z6817,Z2141,Z2141⟩,Z3190⟩,⟨⟨(R u65 Z221 65),(R Z5043 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1314,Z6024,Z1314,Z1314⟩,⟨Z2354,(R Z7057 u94 94),Z2354,Z2354⟩,Z3433⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5232 u84 84) u120 120),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1513,(R Z6216 u82 82),Z1513,Z1513⟩,⟨(R u49 Z2548 49),(R (R Z7244 u82 82) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3735⟩,⟨⟨(R u15 Z728 15),(R Z5541 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u116 Z1858 116),(R Z6518 u94 94),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2952 113),Z7623,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4236 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z4927 u76 76) u84 84),Z35,Z35⟩,⟨(R Z1153 u24 24),(R Z5780 u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2162,Z6846,Z2162,Z2162⟩,(R Z3225 u94 94)⟩,⟨⟨(R u86 (R u72 Z285 72) 86),(R Z5104 u96 96),(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1362,Z6078,Z1362,Z1362⟩,⟨Z2378,Z7116,Z2378,Z2378⟩,Z3493⟩,⟨⟨Z586,(R (R (R Z5265 u84 84) u96 96) u120 120),Z586,Z586⟩,⟨Z1629,Z6274,Z1629,Z1629⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7296 u94 94),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3826⟩,⟨⟨(R u79 Z753 79),Z5580,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6568,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u124 Z3004 124),Z7662,(R u124 Z3004 124),(R u124 Z3004 124)⟩,(R (R Z4360 u87 87) u120 120)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4976 u76 76) u120 120),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1273,(R (R Z5851 u106 106) u120 120),Z1273,Z1273⟩,⟨Z2249,Z6927,Z2249,Z2249⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R (R Z5141 u96 96) u106 106),(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨Z1397,Z6120,Z1397,Z1397⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7147,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3566⟩,⟨⟨(R u79 Z656 79),(R Z5303 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1761 u102 102),(R Z6408 u94 94),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2731 113),(R Z7345 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5647 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1944 38),Z6672,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u124 Z3101 124),(R Z7710 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5009 u76 76) u96 96) u120 120),Z161,Z161⟩,⟨Z1295,Z5968,Z1295,Z1295⟩,⟨Z2329,Z7011,Z2329,Z2329⟩,Z3317⟩,⟨⟨Z459,Z5179,Z459,Z459⟩,⟨Z1471,Z6164,Z1471,Z1471⟩,⟨(R u113 Z2527 113),(R Z7186 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3619⟩,⟨⟨Z697,(R Z5495 u87 87),Z697,Z697⟩,⟨Z1817,Z6464,Z1817,Z1817⟩,⟨(R u63 Z2824 63),(R Z7434 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z4134⟩,⟨⟨Z934,(R (R Z5710 u96 96) u106 106),Z934,Z934⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z6731 u82 82),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u63 Z3126 63),Z7758,(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4908 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1058 86),Z5763,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2145,Z6825,Z2145,Z2145⟩,Z3197⟩,⟨⟨(R u65 Z232 65),(R Z5053 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1330,Z6032,Z1330,Z1330⟩,⟨Z2358,Z7064,Z2358,Z2358⟩,Z3439⟩,⟨⟨(R u15 Z524 15),(R Z5243 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1522 u22 22),Z6234,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z7249 u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3756⟩,⟨⟨(R u15 Z741 15),(R Z5548 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1866 u104 104),Z6536,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7633 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4244 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4934 u76 76) u84 84) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1247,(R Z5819 u106 106),Z1247,Z1247⟩,⟨Z2219,Z6874,Z2219,Z2219⟩,(R Z3229 u94 94)⟩,⟨⟨(R u15 Z317 15),(R Z5112 u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1370,Z6086,Z1370,Z1370⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z7120 u94 94),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3510⟩,⟨⟨Z591,(R Z5273 u84 84),Z591,Z591⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6290,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z7321 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3847⟩,⟨⟨Z758,(R Z5587 u96 96),Z758,Z758⟩,⟨(R u38 Z1932 38),Z6608,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z3036 63),Z7681,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4396 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4984 u76 76) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1282,Z5865,Z1282,Z1282⟩,⟨Z2260,Z6972,Z2260,Z2260⟩,(R u127 Z3259 127)⟩,⟨⟨(R u1 Z423 1),(R Z5147 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1405,(R Z6128 u94 94),Z1405,Z1405⟩,⟨Z2477,Z7162,Z2477,Z2477⟩,Z3578⟩,⟨⟨Z669,(R (R Z5311 u84 84) u120 120),Z669,Z669⟩,⟨Z1770,Z6428,Z1770,Z1770⟩,⟨(R u113 Z2739 113),Z7356,(R u113 Z2739 113),(R u113 Z2739 113)⟩,(R (R Z4062 u76 76) u87 87)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5660 u96 96) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2024 u104 104),Z6686,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z7728 u94 94),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩,(R Z4514 u96 96)⟩⟩,⟨⟨⟨Z165,(R Z5015 u76 76),Z165,Z165⟩,⟨Z1299,(R Z5986 u94 94),Z1299,Z1299⟩,⟨Z2339,Z7026,Z2339,Z2339⟩,Z3351⟩,⟨⟨Z476,(R Z5187 u120 120),Z476,Z476⟩,⟨(R Z1494 u94 94),(R Z6172 u82 82),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2531 113),(R (R Z7216 u82 82) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3637⟩,⟨⟨Z708,(R Z5514 u106 106),Z708,Z708⟩,⟨Z1822,Z6476,Z1822,Z1822⟩,⟨(R (R Z2855 u87 87) u120 120),Z7452,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,(R Z4162 u106 106)⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R Z5716 u96 96),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z2102,Z6742,Z2102,Z2102⟩,⟨(R u127 Z3151 127),Z7764,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4640 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4914 u76 76) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5768 u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2149,(R Z6830 u94 94),Z2149,Z2149⟩,Z3203⟩,⟨⟨(R u65 Z239 65),(R (R Z5066 u84 84) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z6042,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u38 Z2362 38),(R Z7096 u94 94),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3456⟩,⟨⟨(R u79 Z555 79),(R (R Z5251 u84 84) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6248,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),(R Z7256 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3762⟩,⟨⟨(R u79 Z745 79),(R Z5563 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1918 u102 102),Z6548,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2984,(R Z7642 u94 94),Z2984,Z2984⟩,(R Z4322 u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4966 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1259,Z5834,Z1259,Z1259⟩,⟨Z2238,(R Z6890 u94 94),Z2238,Z2238⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z5127 u96 96),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1388,Z6098,Z1388,Z1388⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z7127 u94 94),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,Z3522⟩,⟨⟨(R u15 Z621 15),(R (R Z5289 u84 84) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6307 u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R u116 (R Z2696 u84 84) 116) u120 120),Z7331,(R (R u116 (R Z2696 u84 84) 116) u120 120),(R (R u116 (R Z2696 u84 84) 116) u120 120)⟩,Z3861⟩,⟨⟨(R u15 Z764 15),(R Z5604 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z6624,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7691 u94 94),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4991 u76 76) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1287,Z5915,Z1287,Z1287⟩,⟨(R (R Z2290 u76 76) u106 106),Z6980,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z437 65),(R Z5154 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1416 u60 60),Z6138,(R Z1416 u60 60),(R Z1416 u60 60)⟩,⟨(R Z2504 u104 104),Z7168,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3595⟩,⟨⟨Z685,(R Z5430 u87 87),Z685,Z685⟩,⟨Z1797,Z6448,Z1797,Z1797⟩,⟨Z2753,Z7371,Z2753,Z2753⟩,(R Z4098 u76 76)⟩,⟨⟨(R Z886 u22 22),Z5671,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z6710,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u124 Z3113 124),Z7740,(R u124 Z3113 124),(R u124 Z3113 124)⟩,(R (R Z4544 u96 96) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5029 u76 76) u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1303,Z5996,Z1303,Z1303⟩,⟨Z2345,Z7032,Z2345,Z2345⟩,Z3359⟩,⟨⟨Z484,(R (R Z5218 u84 84) u87 87),Z484,Z484⟩,⟨Z1499,(R (R Z6190 u82 82) u94 94),Z1499,Z1499⟩,⟨(R u113 Z2535 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3651⟩,⟨⟨(R Z718 u94 94),(R Z5525 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u40 Z1829 40),Z6492,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2921 49),(R Z7583 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4178 u120 120)⟩,⟨⟨Z973,(R (R Z5733 u96 96) u106 106),Z973,Z973⟩,⟨(R Z2131 u106 106),(R Z6759 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3162 127),Z7808,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4660 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4700 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1037,(R (R Z5740 u96 96) u120 120),Z1037,Z1037⟩,⟨Z2138,Z6777,Z2138,Z2138⟩,⟨Z3175,Z7839,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z5038 u76 76) u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1308,Z6012,Z1308,Z1308⟩,⟨Z2351,(R Z7043 u82 82),Z2351,Z2351⟩,Z3418⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5228 u84 84) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1507,(R Z6204 u82 82),Z1507,Z1507⟩,⟨Z2541,(R Z7237 u82 82),Z2541,Z2541⟩,Z3719⟩,⟨⟨(R Z723 u94 94),(R (R Z5535 u96 96) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u116 Z1852 116),(R Z6512 u94 94),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2943 113),Z7604,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4924 u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1142,(R Z5776 u120 120),Z1142,Z1142⟩,⟨Z2154,Z6839,Z2154,Z2154⟩,Z3217⟩,⟨⟨(R u86 (R u72 Z276 72) 86),(R Z5090 u87 87),(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨Z1350,Z6064,Z1350,Z1350⟩,⟨Z2367,Z7110,Z2367,Z2367⟩,Z3488⟩,⟨⟨Z580,(R (R (R Z5261 u84 84) u96 96) u106 106),Z580,Z580⟩,⟨Z1619,Z6262,Z1619,Z1619⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7286 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3792⟩,⟨⟨(R u79 Z750 79),Z5573,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6562,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u124 Z2995 124),Z7650,(R u124 Z2995 124),(R u124 Z2995 124)⟩,(R Z4354 u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4972 u76 76) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1267,(R Z5843 u106 106),Z1267,Z1267⟩,⟨Z2244,(R Z6909 u82 82),Z2244,Z2244⟩,(R u127 Z3252 127)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z5135 u120 120),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1394,Z6108,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7135,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3553⟩,⟨⟨(R u79 Z646 79),(R Z5298 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1736,Z6346,Z1736,Z1736⟩,⟨(R u49 Z2718 49),Z7341,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3878⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z5634 u106 106),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u38 Z1941 38),Z6666,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z3062 127),(R Z7700 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1292,(R Z5962 u82 82),Z1292,Z1292⟩,⟨Z2326,Z6997,Z2326,Z2326⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨(R u65 Z449 65),(R Z5174 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1464,Z6152,Z1464,Z1464⟩,⟨(R u49 Z2524 49),(R Z7180 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3616⟩,⟨⟨Z694,(R Z5469 u87 87),Z694,Z694⟩,⟨Z1813,Z6458,Z1813,Z1813⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7412 u94 94),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,(R (R Z4112 u76 76) u120 120)⟩,⟨⟨Z922,Z5704,Z922,Z922⟩,⟨(R u40 Z2038 40),(R Z6720 u94 94),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u124 Z3120 124),Z7754,(R u124 Z3120 124),(R u124 Z3120 124)⟩,Z4574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4718,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R Z5749 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2142,(R Z6818 u94 94),Z2142,Z2142⟩,Z3192⟩,⟨⟨(R u65 Z225 65),(R (R Z5044 u76 76) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1317,Z6026,Z1317,Z1317⟩,⟨Z2355,Z7058,Z2355,Z2355⟩,Z3434⟩,⟨⟨Z512,(R Z5235 u84 84),Z512,Z512⟩,⟨Z1516,(R Z6226 u82 82),Z1516,Z1516⟩,⟨(R u49 Z2549 49),(R (R Z7246 u82 82) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3737⟩,⟨⟨(R u15 Z731 15),Z5543,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1859,(R Z6526 u94 94),Z1859,Z1859⟩,⟨(R u113 Z2953 113),Z7626,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1154 u24 24),(R Z5783 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,Z6847,Z2191,Z2191⟩,(R Z3226 u94 94)⟩,⟨⟨(R u86 (R u72 Z287 72) 86),Z5105,(R u86 (R u72 Z287 72) 86),(R u86 (R u72 Z287 72) 86)⟩,⟨Z1364,Z6080,Z1364,Z1364⟩,⟨Z2384,Z7117,Z2384,Z2384⟩,Z3495⟩,⟨⟨Z588,(R (R Z5267 u84 84) u96 96),Z588,Z588⟩,⟨(R Z1630 u24 24),Z6276,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2632 113),Z7299,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3829⟩,⟨⟨(R u79 Z754 79),(R Z5581 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1929 38),Z6572,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u124 Z3006 124),Z7665,(R u124 Z3006 124),(R u124 Z3006 124)⟩,(R Z4366 u87 87)⟩⟩,⟨⟨⟨Z88,(R Z4978 u76 76),Z88,Z88⟩,⟨Z1274,(R Z5857 u120 120),Z1274,Z1274⟩,⟨Z2251,(R Z6935 u94 94),Z2251,Z2251⟩,(R u127 Z3256 127)⟩,⟨⟨Z406,(R Z5143 u96 96),Z406,Z406⟩,⟨Z1399,Z6122,Z1399,Z1399⟩,⟨Z2454,Z7158,Z2454,Z2454⟩,Z3572⟩,⟨⟨(R u79 Z657 79),(R (R Z5304 u84 84) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1762 u106 106),Z6410,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2732 113),(R Z7348 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3885⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5653 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z6674,Z1977,Z1977⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z7722 u94 94),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,Z4498⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5011 u76 76) u96 96),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1296,Z5980,Z1296,Z1296⟩,⟨Z2330,Z7012,Z2330,Z2330⟩,Z3318⟩,⟨⟨Z471,(R Z5180 u120 120),Z471,Z471⟩,⟨Z1490,Z6166,Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R Z7187 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3620⟩,⟨⟨Z702,(R (R Z5503 u87 87) u120 120),Z702,Z702⟩,⟨Z1818,Z6470,Z1818,Z1818⟩,⟨(R u63 Z2826 63),(R Z7439 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4138⟩,⟨⟨Z935,(R Z5712 u96 96),Z935,Z935⟩,⟨(R u40 Z2047 40),Z6736,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u63 Z3127 63),Z7759,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4909 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1059 86),Z5764,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2146,Z6827,Z2146,Z2146⟩,Z3199⟩,⟨⟨(R u65 Z233 65),(R Z5059 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z6034 u82 82),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u38 Z2359 38),Z7066,(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3446⟩,⟨⟨(R u15 Z531 15),(R (R Z5244 u84 84) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1525 u22 22),Z6242,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z7251 u82 82),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3758⟩,⟨⟨(R u79 Z742 79),Z5550,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6538,Z1871,Z1871⟩,⟨Z2961,(R Z7638 u94 94),Z2961,Z2961⟩,(R Z4250 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4936 u76 76) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1248,(R (R Z5820 u106 106) u120 120),Z1248,Z1248⟩,⟨Z2224,Z6876,Z2224,Z2224⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z320 15),Z5114,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,Z6088,Z1371,Z1371⟩,⟨(R Z2397 u106 106),(R Z7123 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3512⟩,⟨⟨Z618,(R (R Z5274 u84 84) u120 120),Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6292,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z7324,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3848⟩,⟨⟨(R u15 Z759 15),(R Z5591 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1933 38),Z6610,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z3037 63),Z7683,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4406⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4987 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1283,(R Z5870 u120 120),Z1283,Z1283⟩,⟨(R u124 Z2274 124),Z6974,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u1 Z424 1),Z5149,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1406,Z6130,Z1406,Z1406⟩,⟨Z2492,Z7163,Z2492,Z2492⟩,Z3582⟩,⟨⟨Z671,(R Z5419 u87 87),Z671,Z671⟩,⟨Z1788,Z6430,Z1788,Z1788⟩,⟨(R u113 Z2743 113),Z7357,(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R Z4084 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5662 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2025 u104 104),Z6688,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 Z3110 124),(R Z7729 u94 94),(R u124 Z3110 124),(R u124 Z3110 124)⟩,(R Z4524 u96 96)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5017 u76 76),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1300,(R Z5988 u94 94),Z1300,Z1300⟩,⟨Z2341,Z7027,Z2341,Z2341⟩,Z3352⟩,⟨⟨Z478,Z5189,Z478,Z478⟩,⟨(R Z1495 u94 94),(R Z6184 u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2532 113),(R Z7222 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3639⟩,⟨⟨Z710,Z5520,Z710,Z710⟩,⟨(R u40 Z1823 40),Z6486,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2881 u24 24) u52 52),Z7479,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z4170⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5728 u96 96),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2107,Z6747,Z2107,Z2107⟩,⟨(R u127 Z3152 127),Z7765,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4652 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4917 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1112 86),(R Z5770 u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2150,(R Z6831 u94 94),Z2150,Z2150⟩,Z3208⟩,⟨⟨Z244,(R Z5069 u84 84),Z244,Z244⟩,⟨(R (R Z1340 u82 82) u94 94),Z6050,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u38 Z2363 38),Z7101,(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3458⟩,⟨⟨(R u79 Z556 79),(R Z5254 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6250 u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),(R Z7260 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3763⟩,⟨⟨(R u79 Z746 79),(R Z5566 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1919 u102 102),Z6550,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2987 u60 60),Z7644,(R Z2987 u60 60),(R Z2987 u60 60)⟩,(R (R Z4326 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4967 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1260,(R Z5836 u120 120),Z1260,Z1260⟩,⟨Z2240,Z6891,Z2240,Z2240⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z341 79),Z5128,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1389,Z6100,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7128,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3524⟩,⟨⟨(R u15 Z622 15),(R (R Z5292 u84 84) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6310,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z7332 u94 94),Z2700,Z2700⟩,Z3866⟩,⟨⟨(R u15 Z765 15),(R (R Z5605 u96 96) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6626,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7692 u94 94),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4995 u76 76) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1288,Z5935,Z1288,Z1288⟩,⟨Z2317,(R Z6991 u94 94),Z2317,Z2317⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z440 65),Z5156,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1424 124),Z6140,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2505 u104 104),Z7169,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3602⟩,⟨⟨Z688,(R (R Z5447 u87 87) u106 106),Z688,Z688⟩,⟨Z1798,(R Z6450 u94 94),Z1798,Z1798⟩,⟨(R u38 Z2767 38),Z7375,(R u38 Z2767 38),(R u38 Z2767 38)⟩,(R Z4100 u76 76)⟩,⟨⟨(R Z887 u22 22),(R Z5687 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6712,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u124 (R u116 Z3114 116) 124),Z7742,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩,(R Z4550 u96 96)⟩⟩,⟨⟨⟨Z194,(R Z5030 u76 76),Z194,Z194⟩,⟨Z1304,Z6000,Z1304,Z1304⟩,⟨Z2347,Z7036,Z2347,Z2347⟩,Z3366⟩,⟨⟨Z491,(R Z5222 u84 84),Z491,Z491⟩,⟨Z1501,(R (R Z6192 u82 82) u94 94),Z1501,Z1501⟩,⟨(R u113 Z2536 113),(R Z7228 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3697⟩,⟨⟨Z719,Z5528,Z719,Z719⟩,⟨(R u40 Z1831 40),(R Z6494 u94 94),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u49 Z2927 49),(R Z7584 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z4180 u120 120)⟩,⟨⟨Z978,(R (R Z5734 u96 96) u106 106),Z978,Z978⟩,⟨(R Z2133 u106 106),(R Z6762 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3163 127),Z7810,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4664 u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4706,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1038,(R Z5743 u96 96),Z1038,Z1038⟩,⟨Z2139,Z6778,Z2139,Z2139⟩,⟨Z3177,Z7844,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1309,Z6014,Z1309,Z1309⟩,⟨Z2352,(R Z7047 u82 82),Z2352,Z2352⟩,Z3420⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5229 u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1510,(R Z6212 u82 82),Z1510,Z1510⟩,⟨(R u49 Z2546 49),(R (R Z7240 u82 82) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3724⟩,⟨⟨(R u15 Z726 15),(R Z5538 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1853,(R Z6514 u94 94),Z1853,Z1853⟩,⟨(R u113 Z2946 113),Z7611,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4224 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4925 u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1145,Z5778,Z1145,Z1145⟩,⟨Z2155,Z6842,Z2155,Z2155⟩,Z3220⟩,⟨⟨(R u86 Z281 86),Z5102,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1355,Z6070,Z1355,Z1355⟩,⟨(R u38 Z2368 38),Z7112,(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3489⟩,⟨⟨Z581,(R (R Z5262 u84 84) u96 96),Z581,Z581⟩,⟨(R Z1627 u24 24),Z6270,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7289 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3813⟩,⟨⟨(R u79 Z751 79),(R Z5574 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6564,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z2998,Z7651,Z2998,Z2998⟩,(R Z4356 u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4973 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1268,(R (R Z5847 u106 106) u120 120),Z1268,Z1268⟩,⟨Z2246,(R Z6915 u82 82),Z2246,Z2246⟩,(R u127 Z3253 127)⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z5137,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨Z1395,Z6110,Z1395,Z1395⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3557⟩,⟨⟨(R u79 Z647 79),(R Z5299 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6404,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2719 49),Z7342,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3879⟩,⟨⟨Z811,Z5639,Z811,Z811⟩,⟨(R u38 Z1942 38),Z6668,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3063 127),(R Z7707 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4460 u120 120)⟩⟩,⟨⟨⟨Z139,(R (R Z5006 u76 76) u96 96),Z139,Z139⟩,⟨Z1293,(R Z5964 u82 82),Z1293,Z1293⟩,⟨Z2327,Z6999,Z2327,Z2327⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5175 u106 106) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1465,Z6154,Z1465,Z1465⟩,⟨(R u113 Z2525 113),(R Z7183 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3617⟩,⟨⟨Z695,(R (R Z5470 u87 87) u120 120),Z695,Z695⟩,⟨Z1814,Z6460,Z1814,Z1814⟩,⟨Z2806,(R Z7423 u94 94),Z2806,Z2806⟩,(R Z4122 u84 84)⟩,⟨⟨Z923,(R Z5706 u120 120),Z923,Z923⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6721,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨Z3124,Z7755,Z3124,Z3124⟩,(R Z4578 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4726 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),(R (R Z5751 u96 96) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2143,Z6819,Z2143,Z2143⟩,Z3195⟩,⟨⟨(R u65 Z226 65),(R Z5046 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1318,Z6028,Z1318,Z1318⟩,⟨(R u38 Z2356 38),Z7062,(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3436⟩,⟨⟨(R u15 Z518 15),(R (R Z5236 u84 84) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1519,(R Z6228 u82 82),Z1519,Z1519⟩,⟨(R u49 Z2550 49),(R (R Z7247 u82 82) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3739⟩,⟨⟨(R u15 Z732 15),(R Z5544 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u116 Z1860 116),(R Z6530 u94 94),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2955 113),Z7629,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4240 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4931 u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1235,Z5785,Z1235,Z1235⟩,⟨Z2212,Z6851,Z2212,Z2212⟩,(R Z3227 u94 94)⟩,⟨⟨(R u86 Z290 86),(R Z5108 u106 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1366,Z6082,Z1366,Z1366⟩,⟨Z2390,(R Z7118 u94 94),Z2390,Z2390⟩,Z3496⟩,⟨⟨Z589,(R Z5269 u84 84),Z589,Z589⟩,⟨(R Z1631 u24 24),Z6278,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2633 113),Z7303,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3830⟩,⟨⟨(R u79 Z755 79),Z5583,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1930 38),Z6584,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z3016 u106 106),Z7677,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4374⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4979 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1277,Z5859,Z1277,Z1277⟩,⟨Z2255,(R Z6960 u94 94),Z2255,Z2255⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z414 1),(R Z5144 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,Z6124,Z1400,Z1400⟩,⟨(R u40 Z2465 40),Z7159,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3575⟩,⟨⟨(R u79 Z658 79),(R (R Z5307 u84 84) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6412,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2733 113),(R Z7349 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3927⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5656 u96 96) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1978 40),Z6682,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u124 (R u116 Z3106 116) 124),(R Z7723 u94 94),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5013 u76 76),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1297,Z5982,Z1297,Z1297⟩,⟨Z2331,Z7014,Z2331,Z2331⟩,Z3324⟩,⟨⟨Z472,Z5183,Z472,Z472⟩,⟨Z1491,Z6168,Z1491,Z1491⟩,⟨(R u113 Z2529 113),(R (R Z7191 u82 82) u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3632⟩,⟨⟨Z704,Z5509,Z704,Z704⟩,⟨(R u40 Z1819 40),Z6472,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2846 127),(R Z7443 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z4142⟩,⟨⟨Z941,(R Z5713 u96 96),Z941,Z941⟩,⟨Z2083,(R Z6737 u94 94),Z2083,Z2083⟩,⟨(R u63 Z3128 63),Z7761,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4910 u76 76) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1075 u87 87),(R Z5765 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2147,Z6828,Z2147,Z2147⟩,Z3200⟩,⟨⟨(R u65 Z237 65),(R Z5061 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z6036 u82 82),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2360,Z7067,Z2360,Z2360⟩,Z3451⟩,⟨⟨(R u79 Z550 79),(R Z5246 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1553,Z6244,Z1553,Z1553⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7252 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3759⟩,⟨⟨(R u79 Z743 79),(R Z5559 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1881 38),Z6540,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2965,(R Z7639 u94 94),Z2965,Z2965⟩,(R Z4314 u87 87)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4962 u76 76) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1256,(R Z5825 u120 120),Z1256,Z1256⟩,⟨Z2230,(R Z6884 u82 82),Z2230,Z2230⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z5115,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1375,Z6094,Z1375,Z1375⟩,⟨(R Z2398 u102 102),(R Z7124 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3517⟩,⟨⟨(R u15 Z619 15),(R (R Z5285 u84 84) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6302,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 (R u116 Z2681 116) 124),Z7328,(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,Z3849⟩,⟨⟨(R u15 Z761 15),Z5594,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1934 38),Z6612,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7684,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,(R Z4410 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4988 u76 76) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1285,Z5883,Z1285,Z1285⟩,⟨(R u124 Z2276 124),Z6977,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z426 1),(R Z5150 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1408,Z6132,Z1408,Z1408⟩,⟨(R Z2501 u104 104),Z7165,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3585⟩,⟨⟨Z677,(R (R Z5420 u87 87) u96 96),Z677,Z677⟩,⟨Z1789,Z6442,Z1789,Z1789⟩,⟨(R u113 Z2744 113),Z7360,(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z4092 u76 76)⟩,⟨⟨Z878,Z5668,Z878,Z878⟩,⟨(R Z2027 u104 104),Z6696,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 (R u116 Z3111 116) 124),Z7735,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩,(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5018 u76 76) u120 120),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1301,Z5990,Z1301,Z1301⟩,⟨Z2343,Z7029,Z2343,Z2343⟩,Z3355⟩,⟨⟨Z480,(R Z5191 u120 120),Z480,Z480⟩,⟨(R Z1496 u94 94),(R Z6186 u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2533 113),(R Z7223 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3641⟩,⟨⟨Z712,(R Z5521 u96 96),Z712,Z712⟩,⟨(R u40 Z1825 40),Z6488,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2912,(R Z7567 u94 94),Z2912,Z2912⟩,Z4174⟩,⟨⟨(R Z967 u84 84),(R (R Z5729 u96 96) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2121,(R Z6754 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3153 127),Z7768,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4654 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4918 u76 76) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5771 u106 106) u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2151,(R Z6834 u94 94),Z2151,Z2151⟩,Z3209⟩,⟨⟨Z247,(R (R Z5070 u84 84) u120 120),Z247,Z247⟩,⟨Z1341,Z6054,Z1341,Z1341⟩,⟨Z2364,Z7106,Z2364,Z2364⟩,Z3463⟩,⟨⟨(R u79 Z557 79),(R (R Z5255 u84 84) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6252 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,(R Z7267 u82 82),Z2594,Z2594⟩,Z3765⟩,⟨⟨(R u79 Z747 79),(R Z5568 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1920 u102 102),Z6552,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2989 u60 60),Z7646,(R Z2989 u60 60),(R Z2989 u60 60)⟩,(R (R Z4342 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4968 u76 76) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1262,(R Z5839 u106 106),Z1262,Z1262⟩,⟨Z2241,Z6900,Z2241,Z2241⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z344 79),(R Z5131 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,(R Z6102 u82 82),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3536⟩,⟨⟨(R u15 Z634 15),(R (R Z5294 u84 84) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6326,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z7333,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3868⟩,⟨⟨(R u15 Z768 15),(R Z5607 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z6628,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u127 Z3056 127),(R Z7693 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4998 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1289,Z5956,Z1289,Z1289⟩,⟨Z2318,Z6993,Z2318,Z2318⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z441 65),(R Z5169 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6146,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2510 49),Z7172,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3613⟩,⟨⟨Z690,(R (R (R Z5457 u87 87) u96 96) u106 106),Z690,Z690⟩,⟨Z1800,(R Z6452 u94 94),Z1800,Z1800⟩,⟨(R Z2775 u22 22),Z7387,(R Z2775 u22 22),(R Z2775 u22 22)⟩,(R Z4106 u76 76)⟩,⟨⟨Z888,(R Z5689 u106 106),Z888,Z888⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6713,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u124 (R u116 Z3115 116) 124),Z7743,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩,(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5032 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1305,Z6006,Z1305,Z1305⟩,⟨Z2348,(R Z7040 u82 82),Z2348,Z2348⟩,Z3378⟩,⟨⟨Z502,(R Z5223 u84 84),Z502,Z502⟩,⟨Z1503,(R Z6194 u82 82),Z1503,Z1503⟩,⟨(R u113 Z2537 113),(R Z7233 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3708⟩,⟨⟨(R Z720 u94 94),(R Z5529 u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1833,(R Z6496 u94 94),Z1833,Z1833⟩,⟨(R u49 Z2930 49),(R Z7587 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z4186⟩,⟨⟨Z984,(R (R (R Z5735 u96 96) u106 106) u120 120),Z984,Z984⟩,⟨(R Z2134 u106 106),(R Z6763 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3164 127),Z7833,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4670 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4710 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1044 u22 22),(R (R Z5744 u96 96) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2140,(R Z6782 u94 94),Z2140,Z2140⟩,⟨Z3186,Z7845,Z3186,Z3186⟩⟩,⟨⟨Z218,(R (R Z5041 u76 76) u106 106),Z218,Z218⟩,⟨Z1311,Z6022,Z1311,Z1311⟩,⟨(R u38 Z2353 38),(R Z7052 u82 82),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3432⟩,⟨⟨(R Z510 u106 106),(R Z5231 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1512,(R Z6214 u82 82),Z1512,Z1512⟩,⟨(R u49 Z2547 49),(R (R Z7243 u82 82) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3733⟩,⟨⟨(R u15 Z727 15),(R (R Z5539 u96 96) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u116 Z1854 116),(R Z6516 u94 94),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2947 113),Z7622,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4926 u76 76) u84 84) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1151 u24 24),Z5779,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2156,Z6843,Z2156,Z2156⟩,Z3224⟩,⟨⟨(R u72 Z284 72),Z5103,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1356,Z6072,Z1356,Z1356⟩,⟨Z2377,Z7114,Z2377,Z2377⟩,Z3491⟩,⟨⟨Z585,(R (R Z5264 u84 84) u96 96),Z585,Z585⟩,⟨(R Z1628 u24 24),Z6272,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7292 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3823⟩,⟨⟨(R u79 Z752 79),Z5576,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z6566,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u124 Z3002 124),Z7655,(R u124 Z3002 124),(R u124 Z3002 124)⟩,(R (R Z4358 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4975 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1271,(R Z5849 u106 106),Z1271,Z1271⟩,⟨Z2247,(R Z6921 u94 94),Z2247,Z2247⟩,(R u127 Z3254 127)⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R Z5138 u96 96),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨Z1396,Z6118,Z1396,Z1396⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7144,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3559⟩,⟨⟨(R u79 Z648 79),(R (R Z5300 u84 84) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6406 u94 94),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2727 113),(R Z7343 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5640 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1943 38),Z6670,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z7708 u94 94),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩,Z4466⟩⟩,⟨⟨⟨Z141,(R (R Z5008 u76 76) u96 96),Z141,Z141⟩,⟨Z1294,Z5966,Z1294,Z1294⟩,⟨Z2328,Z7000,Z2328,Z2328⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨(R u65 Z452 65),(R Z5177 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,Z6162,Z1470,Z1470⟩,⟨(R u113 Z2526 113),(R Z7184 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3618⟩,⟨⟨Z696,(R (R Z5490 u87 87) u106 106),Z696,Z696⟩,⟨Z1815,Z6462,Z1815,Z1815⟩,⟨(R u63 Z2815 63),Z7429,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4130 u87 87)⟩,⟨⟨Z924,(R Z5709 u96 96),Z924,Z924⟩,⟨(R u40 (R u38 Z2042 38) 40),Z6729,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨(R u63 Z3125 63),Z7757,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4580 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4904 u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1057 86),(R Z5761 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2144,Z6824,Z2144,Z2144⟩,Z3196⟩,⟨⟨(R u65 Z227 65),(R (R Z5051 u76 76) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1324,Z6030,Z1324,Z1324⟩,⟨(R u38 Z2357 38),Z7063,(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3437⟩,⟨⟨(R u15 Z519 15),(R (R Z5240 u84 84) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1521 u22 22),(R Z6232 u82 82),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2551 49),(R Z7248 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3741⟩,⟨⟨(R u15 Z735 15),Z5547,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u116 Z1864 116),(R Z6532 u94 94),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2956 113),Z7632,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4242 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4933 u76 76) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1236,(R Z5787 u120 120),Z1236,Z1236⟩,⟨Z2214,Z6873,Z2214,Z2214⟩,(R Z3228 u94 94)⟩,⟨⟨(R u15 Z314 15),Z5111,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1369,Z6084,Z1369,Z1369⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7119 u94 94),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3498⟩,⟨⟨Z590,(R (R Z5270 u84 84) u106 106),Z590,Z590⟩,⟨Z1659,Z6286,Z1659,Z1659⟩,⟨(R u113 Z2634 113),Z7305,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3832⟩,⟨⟨(R u79 Z757 79),(R Z5585 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1931 38),Z6596,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3018,Z7680,Z3018,Z3018⟩,(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4980 u76 76) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1280,(R Z5863 u120 120),Z1280,Z1280⟩,⟨Z2257,Z6970,Z2257,Z2257⟩,(R u127 Z3258 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5145 u96 96) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,(R Z6126 u94 94),Z1402,Z1402⟩,⟨(R u40 Z2472 40),Z7161,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3577⟩,⟨⟨(R u79 Z660 79),(R Z5309 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,Z6420,Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R Z7351 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3959⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5659 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,Z6684,Z2015,Z2015⟩,⟨(R u124 Z3107 124),(R Z7726 u94 94),(R u124 Z3107 124),(R u124 Z3107 124)⟩,Z4510⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5014 u76 76) u106 106),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1298,Z5984,Z1298,Z1298⟩,⟨Z2338,Z7022,Z2338,Z2338⟩,Z3325⟩,⟨⟨Z475,Z5186,Z475,Z475⟩,⟨Z1492,(R Z6170 u82 82),Z1492,Z1492⟩,⟨(R u113 Z2530 113),(R Z7215 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3633⟩,⟨⟨Z706,(R Z5510 u96 96),Z706,Z706⟩,⟨Z1820,Z6474,Z1820,Z1820⟩,⟨(R u127 Z2849 127),Z7448,(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4146 u96 96)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5714 u96 96) u120 120),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2084,Z6738,Z2084,Z2084⟩,⟨(R u63 Z3140 63),Z7762,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4638 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4911 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5767,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2148,(R Z6829 u94 94),Z2148,Z2148⟩,Z3201⟩,⟨⟨(R u65 Z238 65),(R (R Z5062 u84 84) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1338 u82 82),Z6038,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2361,Z7081,Z2361,Z2361⟩,Z3452⟩,⟨⟨(R u79 Z551 79),(R (R Z5247 u84 84) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6246,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2572 113),(R Z7255 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3760⟩,⟨⟨(R u79 Z744 79),Z5562,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1912,Z6546,Z1912,Z1912⟩,⟨Z2983,(R Z7641 u94 94),Z2983,Z2983⟩,(R Z4318 u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4963 u76 76) u87 87) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1257,(R Z5832 u120 120),Z1257,Z1257⟩,⟨Z2236,Z6889,Z2236,Z2236⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z5123,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1376,Z6096,Z1376,Z1376⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z7126 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3521⟩,⟨⟨(R u15 Z620 15),(R Z5288 u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6306 u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 (R u116 Z2687 116) 124),Z7330,(R u124 (R u116 Z2687 116) 124),(R u124 (R u116 Z2687 116) 124)⟩,Z3854⟩,⟨⟨(R u15 Z762 15),(R (R Z5601 u96 96) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z6616,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7689 u94 94),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4419⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4990 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1286,Z5895,Z1286,Z1286⟩,⟨(R u124 Z2285 124),Z6978,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z434 65),Z5153,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,Z6136,Z1411,Z1411⟩,⟨Z2503,Z7166,Z2503,Z2503⟩,Z3589⟩,⟨⟨Z683,(R (R Z5424 u87 87) u106 106),Z683,Z683⟩,⟨Z1796,Z6446,Z1796,Z1796⟩,⟨(R u113 Z2745 113),Z7361,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R Z885 u22 22),(R Z5669 u120 120),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z2028 u104 104),Z6698,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 (R u116 Z3112 116) 124),Z7736,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩,(R (R Z4542 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5020 u76 76),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1302,Z5992,Z1302,Z1302⟩,⟨Z2344,Z7030,Z2344,Z2344⟩,Z3357⟩,⟨⟨Z483,(R (R (R Z5211 u84 84) u87 87) u96 96),Z483,Z483⟩,⟨(R Z1497 u94 94),(R Z6188 u82 82),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2534 113),(R Z7226 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3642⟩,⟨⟨Z715,Z5522,Z715,Z715⟩,⟨Z1827,Z6490,Z1827,Z1827⟩,⟨(R u49 Z2920 49),Z7577,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4176⟩,⟨⟨Z972,(R (R Z5732 u96 96) u106 106),Z972,Z972⟩,⟨(R Z2130 u106 106),(R Z6755 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3154 127),Z7803,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4658 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4920 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5773 u106 106),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2152,(R Z6835 u94 94),Z2152,Z2152⟩,Z3211⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z5072 u84 84),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1343,(R Z6058 u94 94),Z1343,Z1343⟩,⟨(R u38 Z2365 38),(R Z7107 u94 94),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3464⟩,⟨⟨(R Z562 u76 76),(R Z5257 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6254,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R Z7282 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3769⟩,⟨⟨(R u79 Z748 79),(R (R Z5569 u106 106) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1922 u102 102),Z6554,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2990,Z7647,Z2990,Z2990⟩,(R Z4346 u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4969 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1264,(R (R Z5840 u106 106) u120 120),Z1264,Z1264⟩,⟨Z2242,(R (R Z6906 u82 82) u94 94),Z2242,Z2242⟩,(R u127 Z3250 127)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z5133,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1392,(R Z6104 u82 82),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7132,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3540⟩,⟨⟨Z643,(R (R (R Z5295 u84 84) u106 106) u120 120),Z643,Z643⟩,⟨Z1712,Z6330,Z1712,Z1712⟩,⟨(R u49 Z2707 49),Z7338,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3874⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5613,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z6654,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u127 Z3057 127),(R Z7695 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4454⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5001 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1290,Z5958,Z1290,Z1290⟩,⟨Z2319,Z6995,Z2319,Z2319⟩,(R u63 Z3273 63)⟩,⟨⟨(R u65 Z446 65),(R Z5172 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1447,Z6148,Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R (R Z7177 u82 82) u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3614⟩,⟨⟨Z692,(R (R Z5460 u87 87) u96 96),Z692,Z692⟩,⟨Z1809,Z6454,Z1809,Z1809⟩,⟨(R u86 Z2788 86),Z7388,(R u86 Z2788 86),(R u86 Z2788 86)⟩,(R Z4108 u76 76)⟩,⟨⟨(R Z889 u22 22),(R Z5692 u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z2035 40),(R Z6714 u82 82),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u124 Z3116 124),Z7744,(R u124 Z3116 124),(R u124 Z3116 124)⟩,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5033 u76 76) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1306,Z6008,Z1306,Z1306⟩,⟨Z2349,(R Z7041 u82 82),Z2349,Z2349⟩,Z3413⟩,⟨⟨(R Z506 u76 76),(R (R Z5224 u84 84) u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1504,(R Z6196 u82 82),Z1504,Z1504⟩,⟨(R u113 Z2538 113),(R Z7234 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3715⟩,⟨⟨(R Z721 u94 94),Z5531,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u40 Z1836 40),(R Z6500 u94 94),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2932 49),Z7592,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4202 u84 84)⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R (R Z5737 u96 96) u106 106),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2135,(R Z6768 u94 94),Z2135,Z2135⟩,⟨(R u127 Z3165 127),Z7835,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21141 ok21141)
