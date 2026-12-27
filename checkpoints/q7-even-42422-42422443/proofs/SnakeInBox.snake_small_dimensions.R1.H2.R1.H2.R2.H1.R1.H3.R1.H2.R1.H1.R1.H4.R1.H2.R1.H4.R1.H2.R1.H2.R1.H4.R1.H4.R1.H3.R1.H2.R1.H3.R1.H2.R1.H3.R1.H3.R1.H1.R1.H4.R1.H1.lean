import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s37665 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293509) (lf 7748515291257270468616) (lf 90117)) (node (lf 1319063) (lf 878307492936286266) (lf 891803992664358950) (lf 1319063)) (node (lf 15772278987) (lf 136347495268392) (lf 15772278987) (lf 15772278987)) (node (lf 1657386792662171752) (lf 1004393986301149204) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 83572078723204) (lf 3539313) (lf 9002776796880513089548) (lf 83572078723204)) (node (lf 57728185999399) (lf 684626311150501904) (lf 7748515317645549535288) (lf 57728185999399)) (node (lf 65426781003847) (lf 102260219002924) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926621122665) (lf 1004418176765280294) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1204243) (lf 783715955561054232) (lf 8707628896098669903892) (lf 1204243)) (node (lf 2007219) (lf 7895909108658213191704) (lf 990902975675990090) (lf 2007219)) (node (lf 138553297944732) (lf 9150666024534118629430) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 122608700686404) (lf 1007727) (lf 1007727))) (node (node (lf 88520954912905) (lf 138551552344104) (lf 118759201587236) (lf 88520954912905)) (node (lf 1532061) (lf 819740897712603164) (lf 1532061) (lf 1532061)) (node (lf 1108016365720617126) (lf 9298276037806919712880) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3408153) (lf 630578717038575624) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335435) (lf 3440975) (lf 945830695518486536) (lf 1335435)) (node (lf 6509830173) (lf 981890282822516800) (lf 7305739408983605051434) (lf 6509830173)) (node (lf 1810573) (lf 1116992771199516712) (lf 1810573) (lf 1810573)) (node (lf 7718199347) (lf 81370840555540) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 3416479) (lf 9002839847275296391180) (lf 1155085)) (node (lf 102816082649227) (lf 819734300642836496) (lf 972892980581646392) (lf 102816082649227)) (node (lf 9076798002144061472918) (lf 6443139116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284664) (lf 1004411579963850794) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15944596496389) (lf 107212853051420) (lf 972885281584218132) (lf 15944596496389)) (node (lf 100617327796375) (lf 819738698689380376) (lf 1098999269853921372) (lf 100617327796375)) (node (lf 942181) (lf 105559559405632) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 1062972120894373958) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 119857706909740) (lf 118760409694244) (lf 3959660571)) (node (lf 1581121) (lf 963856087935975452) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 882780300131205128) (lf 16846266603) (lf 16846266603)) (node (lf 3260709) (lf 972858892499451912) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 972858892767887372) (lf 9463472261)) (node (lf 352291) (lf 1117005970372755534) (lf 118758665158698) (lf 352291)) (node (lf 1974479) (lf 113255335444520) (lf 1974479) (lf 1974479)) (node (lf 13724936103172250681444) (lf 108858027065380) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 702640716170477700) (lf 878285499884830736) (lf 9002956940865608237068) (lf 702640716170477700)) (node (lf 11745452199) (lf 783705505637187600) (lf 8707755023276515573828) (lf 11745452199)) (node (lf 121510733439179) (lf 819750796135940142) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 882806686598291512) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 981891931620196380) (lf 1098997066267262996) (lf 1237015)) (node (lf 66524816023593) (lf 8855256894083166552088) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925283) (lf 1080977167783460942) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 122610043732050) (lf 17249050865) (lf 17249050865))) (node (node (lf 51129237020685) (lf 927837191689322542) (lf 1098993765584617508) (lf 51129237020685)) (node (lf 1663171) (lf 8855301932278463594524) (lf 1663171) (lf 1663171)) (node (lf 13429734148749317144620) (lf 1062924286098661384) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3408175) (lf 1098953083654012936) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 1098955282677268492) (lf 13355835527)) (node (lf 56628540137479) (lf 119857706958938) (lf 8707755013380910923826) (lf 56628540137479)) (node (lf 981902380672499858) (lf 136347495694376) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 134155384815652) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842263877932630150) (lf 89619862028304) (lf 909808493555646484) (lf 7600842263877932630150)) (node (lf 131954281660560) (lf 963849491537641488) (lf 972892981521170502) (lf 131954281660560)) (node (lf 53332555816989) (lf 837769592691966006) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599021) (lf 1062950674377728056) (lf 16980599021) (lf 16980599021))) (node (node (lf 7896026202252887867526) (lf 105557613084712) (lf 1098969576328445988) (lf 7896026202252887867526)) (node (lf 1116998273120780440) (lf 981868287690965016) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16443613413) (lf 1117024657037197396) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 134155385634932) (lf 3178765) (lf 3178765))) (node (node (lf 14832345237) (lf 878304194132918326) (lf 8707664934791293583398) (lf 14832345237)) (node (lf 8486466157489704943750) (lf 1080949679992864796) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 1004411577950584844) (lf 7449731119) (lf 7449731119)) (node (lf 3359035) (lf 765686710423339016) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 8707745983091911983112) (lf 286739)) (node (lf 1269911) (lf 981891933633462330) (lf 8707809049979369701414) (lf 1269911)) (node (lf 8634058124478159274122) (lf 95663149137960) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 882786897200971796) (lf 16175194349) (lf 16175194349))) (node (node (lf 2885787659) (lf 3252619) (lf 7748434228663000907788) (lf 2885787659)) (node (lf 57727112224777) (lf 8855121781696298680336) (lf 8707746009480191049784) (lf 57727112224777)) (node (lf 119311441748167) (lf 105558753935404) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259515448) (lf 990896932522786854) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570453523) (lf 927848735823216664) (lf 7231952420594004721684) (lf 5570453523)) (node (lf 16443187349) (lf 9297861658262689251352) (lf 990910679370924114) (lf 16443187349)) (node (lf 778327) (lf 9150449853951027707962) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 1099000917779185732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 119309428007061) (lf 100060054863916) (lf 1098976173398310948) (lf 119309428007061)) (node (lf 2072769) (lf 963856087935942684) (lf 2072769) (lf 2072769)) (node (lf 66528037642341) (lf 1004379691844468744) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 7231754255613330292744) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3227987) (lf 1062968268442927112) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 107215269396544) (lf 8117396148228301717546) (lf 4362346513)) (node (lf 15906414733) (lf 102261024309288) (lf 15906414733) (lf 15906414733)) (node (lf 16443662515) (lf 1098983322371915796) (lf 16443662515) (lf 16443662515))) (node (node (lf 24740152582149) (lf 3539325) (lf 8117450174931155845132) (lf 24740152582149)) (node (lf 1053944579064422562) (lf 79170474672144) (lf 9002956965054864048184) (lf 1053944579064422562)) (node (lf 14564376728) (lf 117654187327532) (lf 14564376728) (lf 14564376728)) (node (lf 1153058410180837560) (lf 105014769811498) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10182981046451145187346) (lf 878301993364799516) (lf 8117459186528457113620) (lf 10182981046451145187346)) (node (lf 9076653869361651925158) (lf 83569326522392) (lf 1062970465587101788) (lf 9076653869361651925158)) (node (lf 106994141370981130044981282) (lf 8855401031261475225664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 1004418179181199434) (lf 2105473) (lf 2105473))) (node (node (lf 10537361555) (lf 131948911886371) (lf 1098986069003108388) (lf 10537361555)) (node (lf 1441222253865320480) (lf 1116978477548273692) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16846250187) (lf 1004411577682149384) (lf 16846250187) (lf 16846250187)) (node (lf 3211559) (lf 9002677715489687502856) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3293533) (lf 9002677717688710758412) (lf 13221601413)) (node (lf 1466531) (lf 119859854393428) (lf 8707854088174666743850) (lf 1466531)) (node (lf 16107815056) (lf 1135020364117164072) (lf 16107815056) (lf 16107815056)) (node (lf 13724936103172250566740) (lf 115455096930340) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3154255887) (lf 89619861700624) (lf 1098997065730392076) (lf 3154255887)) (node (lf 16040452263) (lf 7084387473004291375120) (lf 8117513256112264724548) (lf 16040452263)) (node (lf 138003407855819) (lf 9150449847353957941294) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 1004411580903374904) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838675991) (lf 1134996726765027356) (lf 1062930883168501780) (lf 5838675991)) (node (lf 11511308765289750265880) (lf 837753099212242968) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8929278100447367282850) (lf 1117005965339394126) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952513) (lf 122609640210514) (lf 17248952513) (lf 17248952513))) (node (node (lf 10478164982626875768844) (lf 963865988708352046) (lf 134154915053604) (lf 10478164982626875768844)) (node (lf 11953940565910645915652) (lf 927827291588378652) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177963) (lf 666609717040283660) (lf 16175177963) (lf 16175177963)) (node (lf 3162419) (lf 7305658325498614562824) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7305658333200028598407) (lf 3178861) (lf 7305658327697637818380) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 1135026963804553306) (lf 8707809056576439468082) (lf 100617059360903)) (node (lf 51132995625029) (lf 1135043453861691432) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 1004400584578973734) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971784716) (lf 981891930814890000) (lf 81370840072212) (lf 1224996691971784716)) (node (lf 32439284424723) (lf 1116971880478933008) (lf 1062968272603676742) (lf 32439284424723)) (node (lf 68725987057749) (lf 8855301946572114755638) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050869) (lf 891820484734795844) (lf 17249050869) (lf 17249050869))) (node (node (lf 31337759285257) (lf 10939433000) (lf 891806189405683748) (lf 31337759285257)) (node (lf 12550824107) (lf 1134990677303263256) (lf 12550824107) (lf 12550824107)) (node (lf 1892455) (lf 1080981565830070358) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 1062970465587028060) (lf 3375377) (lf 3375377))) (node (node (lf 270359) (lf 927848737836482614) (lf 7748461264554416341030) (lf 270359)) (node (lf 7046995977) (lf 9298239962830412316700) (lf 7046995977) (lf 7046995977)) (node (lf 16175194287) (lf 118756651819020) (lf 16175194287) (lf 16175194287)) (node (lf 3522875) (lf 972875385174114312) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 891787499989942280) (lf 1204357)) (node (lf 1237135) (lf 1116999922454822970) (lf 1098997067475222566) (lf 1237135)) (node (lf 1663117) (lf 1135002771930857512) (lf 1663117) (lf 1663117)) (node (lf 1974509) (lf 909808494965243924) (lf 1974509) (lf 1974509))) (node (node (lf 10403029131) (lf 3449251) (lf 7231952416195958210572) (lf 10403029131)) (node (lf 1400875) (lf 7084252365015470014480) (lf 8117459206319666413624) (lf 1400875)) (node (lf 119311441649815) (lf 1080969471201902636) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554777) (lf 1062954526560845862) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12013723795) (lf 963877532842246168) (lf 972878684514353172) (lf 12013723795)) (node (lf 31339772796967) (lf 837753097467265048) (lf 990907373722501202) (lf 31339772796967)) (node (lf 1827023) (lf 1080966172667281466) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 1004418178912763974) (lf 2105567) (lf 2105567))) (node (node (lf 119309428007049) (lf 107215269134380) (lf 945857082320945188) (lf 119309428007049)) (node (lf 532543) (lf 1116978477548240924) (lf 532543) (lf 532543)) (node (lf 7584161833) (lf 74773166325768) (lf 7584161833) (lf 7584161833)) (node (lf 3522845) (lf 630578721601978376) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 9003001974662858768392) (lf 2483101701)) (node (lf 10805813393) (lf 1135012670153392192) (lf 7305793452179133595690) (lf 10805813393)) (node (lf 61028197556295) (lf 927847081589604392) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315699) (lf 122606686879780) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652990688889487364) (lf 3473791) (lf 972886380558991372) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 1116971880478474256) (lf 990893080071340088) (lf 24741897609229)) (node (lf 16644776088) (lf 1117012562409111596) (lf 16644776088) (lf 16644776088)) (node (lf 8255332411) (lf 1004411580500721714) (lf 8255332411) (lf 8255332411))) (node (node (lf 86321931657363) (lf 878307490923020316) (lf 972892978165727252) (lf 86321931657363)) (node (lf 1515577) (lf 7600842268271616311320) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 1080969471202164800) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 1004423676739420234) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627475) (lf 138549404860460) (lf 1062958370958917668) (lf 12550627475)) (node (lf 2105537) (lf 819740899725983772) (lf 2105537) (lf 2105537)) (node (lf 1941613) (lf 1004418174752014344) (lf 1941613) (lf 1941613)) (node (lf 3506473) (lf 828737101985251336) (lf 3506473) (lf 3506473)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 828739301008506892) (lf 2617319431)) (node (lf 10773348923201055662114) (lf 131954482479188) (lf 9003074050948594499626) (lf 10773348923201055662114)) (node (lf 102158438020456222141603906) (lf 131948912214056) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 120952655151140) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956875) (lf 878301992559493136) (lf 1062926485121990668) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 9150449830861283524624) (lf 118760409989188) (lf 8781505959233624260750)) (node (lf 9224371956933029675210) (lf 95663954755630) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 118760075100216) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268893319) (lf 4496654376) (lf 801731996492808228) (lf 10268893319)) (node (lf 16711622839) (lf 864774697781821464) (lf 16711622839) (lf 16711622839)) (node (lf 7047258181) (lf 1135024762163740756) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 1099000918718709842) (lf 3219847) (lf 3219847))) (node (node (lf 10537361549) (lf 107214061436974) (lf 129749620686884) (lf 10537361549)) (node (lf 5839118407) (lf 1080949679992766492) (lf 5839118407) (lf 5839118407)) (node (lf 1135039063399416036) (lf 1004393985764278284) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326259) (lf 747672311913824264) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1677860873) (lf 3342701) (lf 8707610877302113878028) (lf 1677860873)) (node (lf 1035927981531652258) (lf 136352529055840) (lf 1098997068280528946) (lf 1035927981531652258)) (node (lf 46734814781461) (lf 837769590141796396) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 882796792805621798) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187983) (lf 1116999919636250640) (lf 7231871355800711905300) (lf 1187983)) (node (lf 11289920815357025861650) (lf 9298275985030361579536) (lf 1062958370959196230) (lf 11289920815357025861650)) (node (lf 12839492374438441861204) (lf 981884780365381686) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549853) (lf 945863680263340100) (lf 16980549853) (lf 16980549853))) (node (node (lf 10330428896601853558792) (lf 13087014952) (lf 990885382684229668) (lf 10330428896601853558792)) (node (lf 16845856939) (lf 981868288093667352) (lf 16845856939) (lf 16845856939)) (node (lf 7047274535) (lf 1080983764853325914) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 129755190755432) (lf 3490065) (lf 3490065))) (node (node (lf 221199) (lf 100066497658934) (lf 8707691956389057855526) (lf 221199)) (node (lf 1663051) (lf 102258474057768) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 105012756545548) (lf 16040911023) (lf 16040911023)) (node (lf 3440961) (lf 7305739390291907379208) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 8707773004689676255240) (lf 1204359)) (node (lf 8191210140627507527822) (lf 927848738507571264) (lf 9003074048749571244070) (lf 8191210140627507527822)) (node (lf 1810629) (lf 100061195714600) (lf 1810629) (lf 1810629)) (node (lf 7852679251) (lf 118757188689940) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 3187075) (lf 972878683977482252) (lf 11476885643)) (node (lf 58827831894059) (lf 8855139796094808195088) (lf 8117477220718175928376) (lf 58827831894059)) (node (lf 135804116066455) (lf 113256140750892) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283577) (lf 1098969576328912934) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161436819) (lf 1116999920173121560) (lf 9002839851673342902292) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 83569326489624) (lf 1098993765584797778) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 927847082797678656) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 108864469794886) (lf 2056415) (lf 2056415))) (node (node (lf 7969822186296669536392) (lf 5637693484) (lf 1062950674377408548) (lf 7969822186296669536392)) (node (lf 1581247) (lf 837755296490553372) (lf 1581247) (lf 1581247)) (node (lf 7315742795) (lf 1004396184519131144) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 6789068426640514777096) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3473751) (lf 6272559594774731063308) (lf 4630618117)) (node (lf 12953329809) (lf 963883583041880142) (lf 8707755008982864412714) (lf 12953329809)) (node (lf 16040714439) (lf 105559559241768) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867123) (lf 122607894986788) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731940491) (lf 13086916643) (lf 9002902897670079692812) (lf 9731940491)) (node (lf 1351139264859242508) (lf 79170474704912) (lf 1098979471933636664) (lf 1351139264859242508)) (node (lf 51133398212635) (lf 138546787385388) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 97863514972210) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537345173) (lf 85767544659996) (lf 9002956945263654748180) (lf 10537345173)) (node (lf 31339772715033) (lf 9150368770466037219352) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892547) (lf 9298239982621621616704) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 1062960569982378058) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 837765199141748782) (lf 118761349333028) (lf 14698373275)) (node (lf 614467) (lf 7600923335263932383260) (lf 614467) (lf 614467)) (node (lf 62129722662957) (lf 1004423672310235144) (lf 62129722662957) (lf 62129722662957)) (node (lf 3309867) (lf 118756382900232) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 118756651335692) (lf 10134560903)) (node (lf 1368103) (lf 117660831187030) (lf 828760194950823986) (lf 1368103)) (node (lf 102158438020456222074355730) (lf 1080981565829988392) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 14966128676) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706443) (lf 864770297789153296) (lf 765693303332306964) (lf 13892706443)) (node (lf 16174817425) (lf 79171280338960) (lf 9003002007648207601732) (lf 16174817425)) (node (lf 9224371956382669815962) (lf 1080959575597514798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020088513050675347548) (lf 990893079467360312) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14429642899) (lf 100066497314856) (lf 118758396182564) (lf 14429642899)) (node (lf 12953526425) (lf 927825091759816728) (lf 12953526425) (lf 12953526425)) (node (lf 7315693605) (lf 1135026961187029076) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 14967046248) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 1116999921649516590) (lf 765703203097755686) (lf 121506840682645)) (node (lf 1035945575865442498) (lf 981870487116922908) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7584210991) (lf 1004403881369075724) (lf 7584210991) (lf 7584210991)) (node (lf 3506487) (lf 7231889363602151653384) (lf 3506487) (lf 3506487)))) (node (node (node (lf 84122371432583) (lf 3441009) (lf 7305676342096147333132) (lf 84122371432583)) (node (lf 31338833174565) (lf 1135039060579942512) (lf 1098976173398753330) (lf 31338833174565)) (node (lf 64327672045589) (lf 1080963973643681836) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 909832139229970470) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 89620398538776) (lf 9002758786880050085908) (lf 10805715085)) (node (lf 1515699) (lf 6715317487938654404632) (lf 990910678834053194) (lf 1515699)) (node (lf 16980353243) (lf 981884780768084022) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 990899676537126980) (lf 1056887) (lf 1056887))) (node (node (lf 119307280507029) (lf 131954482479144) (lf 882803388063301668) (lf 119307280507029)) (node (lf 9224227823600260169882) (lf 1134990677303361560) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911015) (lf 9298276025712291807322) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 134155384815720) (lf 3277077) (lf 3277077))) (node (node (lf 516111) (lf 1116999922186387510) (lf 972885282792177702) (lf 516111)) (node (lf 12175328513094792527882) (lf 117653515894824) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946281) (lf 1098955282677751820) (lf 62129856946281) (lf 62129856946281)) (node (lf 3547567) (lf 8117396129536604045320) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 972885280778911752) (lf 155653)) (node (lf 1319055) (lf 927848738104918074) (lf 8707755006783841157158) (lf 1319055)) (node (lf 13893197963) (lf 138546786959400) (lf 13893197963) (lf 13893197963)) (node (lf 1657395039200723052) (lf 765693306889125908) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 83572548509830) (lf 3178869) (lf 6789203536828359393292) (lf 83572548509830)) (node (lf 57727112241161) (lf 7084234350616960499728) (lf 972885284000137272) (lf 57727112241161)) (node (lf 12617996332616565440534) (lf 102261024309292) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528306077753) (lf 118760074952742) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1543675923) (lf 878297595049787416) (lf 9002776801278559600660) (lf 1543675923)) (node (lf 16443138197) (lf 8043483061248158040088) (lf 1062960569982451786) (lf 16443138197)) (node (lf 1826911) (lf 8043645209526441345082) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 1062957271447494724) (lf 1007711) (lf 1007711))) (node (node (lf 119307817394325) (lf 95668450738220) (lf 990889780730806308) (lf 119307817394325)) (node (lf 2072763) (lf 864776894657396764) (lf 2072763) (lf 2072763)) (node (lf 66528037642343) (lf 122606687084582) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424537) (lf 6124949611188743929864) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3457359) (lf 9002956938666584981512) (lf 1597579)) (node (lf 2214797329) (lf 981891934036115520) (lf 7453313361573549899818) (lf 2214797329)) (node (lf 1941645) (lf 1135007169977434152) (lf 1941645) (lf 1941645)) (node (lf 16577896691) (lf 122605479460884) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559947) (lf 3441021) (lf 7305793435686459179020) (lf 15944059559947)) (node (lf 129205167055019) (lf 837748699420753936) (lf 8117513249515194957880) (lf 129205167055019)) (node (lf 9076798001593970114710) (lf 131948912214060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812229816) (lf 1004413778987139114) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 46731190542357) (lf 783715955829489692) (lf 8117450179329202356244) (lf 46731190542357)) (node (lf 135801968418983) (lf 864774695634173976) (lf 129756868477032) (lf 135801968418983)) (node (lf 876647) (lf 1080969471202066496) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 1098987168514957382) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 119859854393388) (lf 990899676335603748) (lf 6107144219)) (node (lf 1441187619047669792) (lf 981870486713892892) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906726059) (lf 1004410478170505224) (lf 15906726059) (lf 15906726059)) (node (lf 3309861) (lf 8117233999950018412552) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 8117234002149041668108) (lf 10000343173)) (node (lf 417827) (lf 1135020368882270286) (lf 1062968270724628522) (lf 417827)) (node (lf 1695889) (lf 113256140750888) (lf 1695889) (lf 1695889)) (node (lf 13724936103172250681428) (lf 122608834625572) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1171471) (lf 734172510832263184) (lf 990910674673303564) (lf 1171471)) (node (lf 11745452175) (lf 7084369458605781860368) (lf 9002902928456405270596) (lf 11745452175)) (node (lf 138003542139091) (lf 837765193840148526) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 882806688410271800) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910035) (lf 89620667432988) (lf 990873288862040084) (lf 1677910035)) (node (lf 66524816023577) (lf 9150404799263056248856) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990851) (lf 963883576398102606) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 990907373118521426) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478164982626875818004) (lf 927848737299611694) (lf 120960775323684) (lf 10478164982626875818004)) (node (lf 1728707) (lf 9150449837458353291292) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314407980) (lf 1062972116733624328) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440943) (lf 6272640657369000624136) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 6272640659568023879692) (lf 11208417415)) (node (lf 88859811120685952419553314) (lf 119859854442586) (lf 9002902918560800620594) (lf 88859811120685952419553314)) (node (lf 1089988771729391762) (lf 138546787385384) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896951) (lf 860280998456541222) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187857) (lf 107212048072720) (lf 945837291111481364) (lf 1187857)) (node (lf 131954281660560) (lf 981863890047156240) (lf 9002956972751445442630) (lf 131954281660560)) (node (lf 68725718605909) (lf 7600923349557583544374) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599005) (lf 1062972119954849848) (lf 16980599005) (lf 16980599005))) (node (node (lf 1253401) (lf 107215269134376) (lf 801734195516096548) (lf 1253401)) (node (lf 1531963) (lf 83569326850072) (lf 1531963) (lf 1531963)) (node (lf 15906676933) (lf 1135039055815114836) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 120959097700444) (lf 3244301) (lf 3244301))) (node (node (lf 14832345229) (lf 864791194952532022) (lf 9002812839971183280166) (lf 14832345229)) (node (lf 7047012421) (lf 1116978477548699676) (lf 7047012421) (lf 7047012421)) (node (lf 16175194347) (lf 909804096918732812) (lf 16175194347) (lf 16175194347)) (node (lf 3391803) (lf 8707628889501600137224) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 9002893888271801679880) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 102265520914490) (lf 9002956955159259398182) (lf 1269903)) (node (lf 1663173) (lf 95663954444328) (lf 1663173) (lf 1663173)) (node (lf 1974511) (lf 1004410478975811604) (lf 1974511) (lf 1974511))) (node (node (lf 5033271307) (lf 3375481) (lf 972875385442549772) (lf 5033271307)) (node (lf 57728185999369) (lf 9297843639466133225488) (lf 9002893914660080746552) (lf 57728185999369)) (node (lf 135804250415315) (lf 963875879145439276) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872496543863466164280) (lf 105014501376038) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10134659219) (lf 89620398899224) (lf 7305739396888977145876) (lf 10134659219)) (node (lf 2007189) (lf 83565836828696) (lf 118761349513298) (lf 2007189)) (node (lf 778319) (lf 102261024522298) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 909835982755938374) (lf 2105595) (lf 2105595))) (node (node (lf 101715631349897) (lf 102265520603180) (lf 882806686598234148) (lf 101715631349897)) (node (lf 16980123805) (lf 981870486713860124) (lf 16980123805) (lf 16980123805)) (node (lf 7584161893) (lf 666607518017028104) (lf 7584161893) (lf 7584161893)) (node (lf 3440925) (lf 7305541231908302716936) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3277139) (lf 1098997065461956616) (lf 1089541)) (node (lf 6509830161) (lf 1080971125838446656) (lf 828755796904312874) (lf 6509830161)) (node (lf 15906611341) (lf 1080966172666970152) (lf 15906611341) (lf 15906611341)) (node (lf 16577880275) (lf 1099000914557960212) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740957921293) (lf 3359103) (lf 882782499758440460) (lf 24740957921293)) (node (lf 1053937981793255562) (lf 963849490866176016) (lf 990910677626093624) (lf 1053937981793255562)) (node (lf 136354006220952) (lf 1080981565829988396) (lf 136354006220952) (lf 136354006220952)) (node (lf 2056315) (lf 1062972119015325738) (lf 2056315) (lf 2056315))) (node (node (lf 10182981044251920580612) (lf 837759151358033948) (lf 891794097059708948) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 1080947480969183256) (lf 1098999263142936668) (lf 9076653869361651925142)) (node (lf 1892581) (lf 981890278326222912) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 118760812568650) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361547) (lf 131952334995500) (lf 118760543928356) (lf 10537361547)) (node (lf 1581241) (lf 1134992876326191132) (lf 1581241) (lf 1581241)) (node (lf 16846250155) (lf 909801897895477256) (lf 16846250155) (lf 16846250155)) (node (lf 3326247) (lf 747672307484622856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3342685) (lf 747674506507878412) (lf 13221666949)) (node (lf 24741763391493) (lf 10939531348) (lf 9003001993354556440618) (lf 24741763391493)) (node (lf 1728595) (lf 117653516222504) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 122609640030244) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301739535) (lf 783715955024183312) (lf 990868890815528972) (lf 5301739535)) (node (lf 96218744414351) (lf 8855274904083629555728) (lf 945863680867319876) (lf 96218744414351)) (node (lf 120410684874907) (lf 927837187193028654) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 909828286174543928) (lf 2072701) (lf 2072701))) (node (node (lf 3691175955) (lf 1135014318951071772) (lf 1098959680724336660) (lf 3691175955)) (node (lf 11511308769138242289688) (lf 8855274908481676066840) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1876069) (lf 1135020364117311566) (lf 1876069) (lf 1876069)) (node (lf 1157563659344281792) (lf 1062964968028889170) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 86322065875085) (lf 963877534318641198) (lf 120953259130916) (lf 86322065875085)) (node (lf 15369543813) (lf 963856087936303132) (lf 15369543813) (lf 15369543813)) (node (lf 16980484331) (lf 1004384090159480844) (lf 16980484331) (lf 16980484331)) (node (lf 3195187) (lf 7748380183268449107976) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1122313) (lf 3244397) (lf 7748380185467472363532) (lf 1122313)) (node (lf 127005875364007) (lf 1135026965952036954) (lf 9002956961756329164850) (lf 127005875364007)) (node (lf 64327672045651) (lf 864786790262095916) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 860288695038050342) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971784712) (lf 89619862126608) (lf 1062930883167944724) (lf 1224996691971784712)) (node (lf 63225878470707) (lf 1134986279256850448) (lf 1098997069622706246) (lf 63225878470707)) (node (lf 53332555767837) (lf 9150449851752004452406) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050861) (lf 1004411581708681284) (lf 17249050861) (lf 17249050861))) (node (node (lf 84626873552489231146975240) (lf 117660831105064) (lf 909820588183601188) (lf 84626873552489231146975240)) (node (lf 12550824091) (lf 963853889584152600) (lf 12550824091) (lf 12550824091)) (node (lf 7449944167) (lf 1117010363385905238) (lf 7449944167) (lf 7449944167)) (node (lf 3408145) (lf 1062972122370768988) (lf 3408145) (lf 3408145))) (node (node (lf 270351) (lf 107214598209590) (lf 972878685722312742) (lf 270351)) (node (lf 180326886850628) (lf 9298275991627431346204) (lf 180326886850628) (lf 180326886850628)) (node (lf 16040943823) (lf 122610043158540) (lf 16040943823) (lf 16040943823)) (node (lf 3350935) (lf 801715507442368520) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 8707754990291166740488) (lf 1335429)) (node (lf 1564823) (lf 1135009371618508858) (lf 990883184466690086) (lf 1564823)) (node (lf 14832722117) (lf 837769590141796392) (lf 14832722117) (lf 14832722117)) (node (lf 2105585) (lf 1004413777510744084) (lf 2105585) (lf 2105585))) (node (node (lf 11476770955) (lf 3473785) (lf 7305739392490930634764) (lf 11476770955)) (node (lf 32438747504683) (lf 702640712344371216) (lf 891813888269008952) (lf 32438747504683)) (node (lf 135804116164807) (lf 1116998268757737516) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 1062940778773078054) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161207443) (lf 89620398997528) (lf 8117396136133673811988) (lf 14161207443)) (node (lf 65424767508519) (lf 864774695634141208) (lf 8707854110164899299410) (lf 65424767508519)) (node (lf 1585337444088922204) (lf 1135009369001033786) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105535) (lf 122610043633734) (lf 2105535) (lf 2105535))) (node (node (lf 6789122479188201341064) (lf 113260637044780) (lf 118759604289572) (lf 6789122479188201341064)) (node (lf 516155) (lf 1134992876326158364) (lf 516155) (lf 516155)) (node (lf 8121032745) (lf 122604673597448) (lf 8121032745) (lf 8121032745)) (node (lf 3359007) (lf 8707493781512778776584) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 1062924286098735112) (lf 4630585349)) (node (lf 12953329821) (lf 1135014321366990912) (lf 882798992432857130) (lf 12953329821)) (node (lf 12322920488879339945998) (lf 105558753935400) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 93464864047140) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997286160605194) (lf 3506559) (lf 8117459182130410602508) (lf 9887652997286160605194)) (node (lf 59926403964965) (lf 1134986279256391696) (lf 8707854095871248138296) (lf 59926403964965)) (node (lf 1794139) (lf 1135026961187029036) (lf 1794139) (lf 1794139)) (node (lf 8255266875) (lf 1004418177570586674) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268876947) (lf 927848736091652124) (lf 8117513229723985657876) (lf 10268876947)) (node (lf 35737953558569) (lf 783709903683698712) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876131) (lf 1116998268757999680) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 111063493050442) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 138551552344108) (lf 1098987168514752548) (lf 14698111123)) (node (lf 1597507) (lf 819740900531290140) (lf 1597507) (lf 1597507)) (node (lf 68727060930667) (lf 118756383383560) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522857) (lf 882780298319003656) (lf 3522857) (lf 3522857)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 882782497342259212) (lf 4764803079)) (node (lf 88255274378863047984037892) (lf 136352529055828) (lf 7231952437086679138354) (lf 88255274378863047984037892)) (node (lf 102157552558725185994768402) (lf 136347495596072) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980582645) (lf 122610311200804) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956871) (lf 837759150552727568) (lf 1098955282677825548) (lf 9731956871)) (node (lf 12953444497) (lf 9298023783451228373008) (lf 1062968272469459012) (lf 12953444497)) (node (lf 8191345281055680184474) (lf 1135002771931168814) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619436) (lf 118759604609080) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12282175639) (lf 13086588968) (lf 828753594659684388) (lf 12282175639)) (node (lf 106115288719513) (lf 8855301930079440338968) (lf 106115288719513) (lf 106115288719513)) (node (lf 7047258149) (lf 119853210615892) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 120960775348316) (lf 3227907) (lf 3227907))) (node (node (lf 14832345243) (lf 1080959579020197934) (lf 134148204068900) (lf 14832345243)) (node (lf 98531217821735768159698950) (lf 1116978477548601372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 765688908842614796) (lf 1957999) (lf 1957999)) (node (lf 3359031) (lf 8707610875103090622472) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2751602697) (lf 3285391) (lf 9002758782482003574796) (lf 2751602697)) (node (lf 1035923583015338118) (lf 138549404860512) (lf 990889781536456754) (lf 1035923583015338118)) (node (lf 64327135158293) (lf 864791188308672556) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 1004410480183771174) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520417976457) (lf 1134996725959720976) (lf 7748380189865518874644) (lf 88520417976457)) (node (lf 12550856883) (lf 702645107438092312) (lf 1098987168515031110) (lf 12550856883)) (node (lf 12839366271999406669852) (lf 100062001266742) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16980484317) (lf 1004418178778546244) (lf 16980484317) (lf 16980484317))) (node (node (lf 10330428900450345598984) (lf 131948911853603) (lf 93465468026916) (lf 10330428900450345598984)) (node (lf 16845856923) (lf 9298140881439586730008) (lf 16845856923) (lf 16845856923)) (node (lf 7986798631) (lf 1117012562409160794) (lf 7986798631) (lf 7986798631)) (node (lf 3522833) (lf 129749620686943) (lf 3522833) (lf 3522833))) (node (node (lf 778267) (lf 107214598307894) (lf 9002839861568947552294) (lf 778267)) (node (lf 58829979639883) (lf 105557411594280) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 76972794044428) (lf 16040714415) (lf 16040714415)) (node (lf 3473729) (lf 7453313342881852227592) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 9002920909869565952008) (lf 1335431)) (node (lf 2214830105) (lf 107215269298240) (lf 6789203553321033809962) (lf 2214830105)) (node (lf 1941701) (lf 963870381587218472) (lf 1941701) (lf 1941701)) (node (lf 7852679219) (lf 122610043224084) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 3219847) (lf 8117396131735627300876) (lf 13624369291)) (node (lf 90067113590792198824411146) (lf 9297861653864642740240) (lf 909828286778523704) (lf 90067113590792198824411146)) (node (lf 9076798002144061571270) (lf 1117005965339246636) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 1099000915765919782) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7748434236364146507923) (lf 1135014318682636312) (lf 7305793440084505690132) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1080947480969150488) (lf 9003074072938827055186) (lf 101717107957927)) (node (lf 1585337444088922144) (lf 9150512907644345892928) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056383) (lf 108858631249990) (lf 2056383) (lf 2056383))) (node (node (lf 7969822190145161576584) (lf 13086916652) (lf 1098979471933243428) (lf 7969822190145161576584)) (node (lf 1564859) (lf 864776894657429532) (lf 1564859) (lf 1564859)) (node (lf 7315742763) (lf 828737104602660872) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 7231790284410349322248) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 6789068428839538032652) (lf 2483200005)) (node (lf 864779649611399312) (lf 981897981551394894) (lf 8117477213021594533930) (lf 864779649611399312)) (node (lf 13893165199) (lf 1080969471201902632) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867109) (lf 107758515421220) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537246859) (lf 117660831105059) (lf 8117513225325939146764) (lf 10537246859)) (node (lf 1433647) (lf 79171280011280) (lf 9003074058645175894072) (lf 1433647)) (node (lf 50033349713947) (lf 1117024657037197356) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599003) (lf 122607492726834) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268876933) (lf 107212853379100) (lf 990910675210174484) (lf 10268876933)) (node (lf 66524279136297) (lf 7084369463003828371480) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892515) (lf 9298276011418640646208) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 1062972121162809418) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 878304193596047406) (lf 990907372917112868) (lf 8043618171440365453450)) (node (lf 680003) (lf 864776895999770652) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 105012488110088) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326251) (lf 990866690986508296) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 990868890009763852) (lf 11208302727)) (node (lf 30239724216359) (lf 1080981571400237142) (lf 8707746006181656166450) (lf 30239724216359)) (node (lf 133605361377491) (lf 1135024762163740712) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 129749620613156) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 878307490117713936) (lf 801722100888141844) (lf 11745222791)) (node (lf 12886327440) (lf 1080943082922999824) (lf 1062957271447568452) (lf 12886327440)) (node (lf 1810525) (lf 1116988373153349678) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 1004423675531460664) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 107214597963816) (lf 990883183660941348) (lf 12282159239)) (node (lf 16711688377) (lf 927825092565123096) (lf 16711688377) (lf 16711688377)) (node (lf 7852564549) (lf 131948912312404) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 129756868477023) (lf 3318163) (lf 3318163))) (node (node (lf 10805813389) (lf 1135002774548742190) (lf 8707628905994274553894) (lf 10805813389)) (node (lf 963883583311200390) (lf 8855419025868775440412) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449960527) (lf 882782499154460684) (lf 7449960527) (lf 7449960527)) (node (lf 3211577) (lf 7305676339897124077576) (lf 3211577) (lf 3211577)))) (node (node (node (lf 684626317392527492) (lf 3457393) (lf 972870987395973132) (lf 684626317392527492)) (node (lf 22542605918217) (lf 1135043458626453624) (lf 9003074055346641010738) (lf 22542605918217)) (node (lf 64327135043605) (lf 1116992771199516716) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 909818390569893926) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1187981) (lf 107212584583192) (lf 6789167512429386874900) (lf 1187981)) (node (lf 12416606357) (lf 7084252369413516525592) (lf 118760812642378) (lf 12416606357)) (node (lf 14832853149) (lf 1080963973644025910) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 1004423676336767044) (lf 1056879) (lf 1056879))) (node (node (lf 101715094462601) (lf 136350381572136) (lf 891810587452260388) (lf 101715094462601)) (node (lf 1581243) (lf 9150666008041444212760) (lf 1581243) (lf 1581243)) (node (lf 16577781959) (lf 1117024657037197408) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 1099008059235991647) (lf 3293461) (lf 3293461))) (node (node (lf 778255) (lf 1135007172595253302) (lf 882796793409601574) (lf 778255)) (node (lf 12175328519691862294538) (lf 119852807585832) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 70926084186217) (lf 81370236092436) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178821) (lf 828737105206640648) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 8117450172732132589576) (lf 90119)) (node (lf 1564833) (lf 107214866645050) (lf 909818391173873702) (lf 1564833)) (node (lf 15772377291) (lf 864786790262095912) (lf 15772377291) (lf 15772377291)) (node (lf 1657395039200723048) (lf 1004396185324437524) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 83572548509828) (lf 3277173) (lf 7231925394598193938444) (lf 83572548509828)) (node (lf 31338833158153) (lf 684626313834856464) (lf 8117450199120411656248) (lf 31338833158153)) (node (lf 12618104422856248672278) (lf 1080966172666970156) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926621024313) (lf 118758396649510) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3422724115) (lf 864780748853870616) (lf 7748434233061047418900) (lf 3422724115)) (node (lf 1515669) (lf 702645111196188696) (lf 1098989367538286666) (lf 1515669)) (node (lf 794719) (lf 864793389479493690) (lf 794719) (lf 794719)) (node (lf 974959) (lf 1062972120760156228) (lf 974959) (lf 974959))) (node (node (lf 101715094446217) (lf 107214061027372) (lf 97863514603556) (lf 101715094446217)) (node (lf 16980074653) (lf 927827290380107804) (lf 16980074653) (lf 16980074653)) (node (lf 8121032807) (lf 122608834625599) (lf 8121032807) (lf 8121032807)) (node (lf 3473689) (lf 6272523563778688778248) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335443) (lf 3490127) (lf 990910674404868104) (lf 1335443)) (node (lf 4362346521) (lf 105564055797824) (lf 7748461266753439596586) (lf 4362346521)) (node (lf 15906611397) (lf 864793387331960872) (lf 15906611397) (lf 15906611397)) (node (lf 16846332147) (lf 1062930883168428052) (lf 16846332147) (lf 16846332147))) (node (node (lf 24740152582155) (lf 3473789) (lf 7748515293456293724172) (lf 24740152582155)) (node (lf 129204361715851) (lf 864770297587630096) (lf 945857083797553208) (lf 129204361715851)) (node (lf 136903762043033) (lf 136347495596076) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521802424) (lf 1004418177033715754) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10182728842672787832836) (lf 878297595318222876) (lf 882786897804951572) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 927825091356885016) (lf 134154915053672) (lf 135801968320663)) (node (lf 942183) (lf 1116998268757901376) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 1099000917913403462) (lf 1958079) (lf 1958079))) (node (node (lf 3959644171) (lf 10939531308) (lf 107759119400996) (lf 3959644171)) (node (lf 1441222253865320504) (lf 85768349777948) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040943819) (lf 891817738707189768) (lf 16040943819) (lf 16040943819)) (node (lf 3326245) (lf 666607518621007880) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3244381) (lf 666609717644263436) (lf 13221568645)) (node (lf 1368227) (lf 117660831105108) (lf 1098997067743658026) (lf 1368227)) (node (lf 16174932113) (lf 1080977167783411752) (lf 16174932113) (lf 16174932113)) (node (lf 13724918087124272316500) (lf 111057050353700) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1140973579) (lf 89619861667856) (lf 118756651892748) (lf 1140973579)) (node (lf 16040452267) (lf 819734303461523472) (lf 9002920942854914785348) (lf 16040452267)) (node (lf 121510733439131) (lf 864786791604420654) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 1004410481391730744) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910023) (lf 107212853477404) (lf 8707854076080038838292) (lf 1677910023)) (node (lf 66524279021593) (lf 9297978751853001097240) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990819) (lf 981897974907617358) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 1004423677276291154) (lf 17249018097) (lf 17249018097))) (node (node (lf 10478164982626875817996) (lf 95668451049518) (lf 14496366628) (lf 10478164982626875817996)) (node (lf 1613893) (lf 9298023790048298139676) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845590572) (lf 1098953083654496264) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506479) (lf 6789149491433807593480) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 6789149493632830849036) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 1080983770423492698) (lf 9002920932959310135346) (lf 88859811084653856798556166)) (node (lf 1089990970752647314) (lf 1117024657037197352) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986798647) (lf 1004396186532397094) (lf 7986798647) (lf 7986798647))) (node (node (lf 10035172900632860393480) (lf 963877532305375248) (lf 118757188206612) (lf 10035172900632860393480)) (node (lf 16107700368) (lf 9298140877041540218896) (lf 990910678565617734) (lf 16107700368)) (node (lf 51133398294557) (lf 864791189650931766) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719085) (lf 1098979471933562936) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 13745439023113) (lf 113260637044776) (lf 828755793682972708) (lf 13745439023113)) (node (lf 11585104751532957909018) (lf 1080947480969510936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443547845) (lf 1135043453861691476) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 120953259155548) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 878307492667850806) (lf 7231952430489609371686) (lf 8117288054694580748428)) (node (lf 4765294601) (lf 1134992876326617116) (lf 4765294601) (lf 4765294601)) (node (lf 16175194343) (lf 1004413776973873164) (lf 16175194343) (lf 16175194343)) (node (lf 3440955) (lf 7305712368694143107080) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 972886380290555912) (lf 1106053)) (node (lf 1564827) (lf 107214866743354) (lf 118758396723238) (lf 1564827)) (node (lf 1810635) (lf 1080959575597105192) (lf 1810635) (lf 1810635)) (node (lf 17248952557) (lf 891794096455729172) (lf 17248952557) (lf 17248952557))) (node (node (lf 5033517067) (lf 3408249) (lf 801717706465624076) (lf 5033517067)) (node (lf 10920940896786378440712) (lf 702640709391581200) (lf 7453376419664914595896) (lf 10920940896786378440712)) (node (lf 119311441748119) (lf 981890277923356716) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259417144) (lf 91266445205542) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403094675) (lf 107212584943640) (lf 7453313349478921994260) (lf 10403094675)) (node (lf 134152768077972) (lf 783709901133512728) (lf 1062968273408983122) (lf 134152768077972)) (node (lf 1827035) (lf 963872581281824826) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 1004413780866187334) (lf 2105591) (lf 2105591))) (node (node (lf 119307817394313) (lf 107214866432044) (lf 891813885987192868) (lf 119307817394313)) (node (lf 2072733) (lf 85768349745180) (lf 2072733) (lf 2072733)) (node (lf 8121098345) (lf 1004384089891045384) (lf 8121098345) (lf 8121098345)) (node (lf 3473693) (lf 972854494452875272) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3342675) (lf 990866691792273416) (lf 872488965)) (node (lf 6510092321) (lf 1116998271643877440) (lf 8707691958588081111082) (lf 6510092321)) (node (lf 1062970471896088716) (lf 1116994970222805032) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880243) (lf 105014500835364) (lf 16577880243) (lf 16577880243))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 8707745985290935238668) (lf 80999653353768227677749252)) (node (lf 1053944578863022218) (lf 79171279978512) (lf 118759604682808) (lf 1053944578863022218)) (node (lf 136354006220952) (lf 1117010363385823276) (lf 136354006220952) (lf 136354006220952)) (node (lf 8389615707) (lf 882803389875388466) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981046450943836164) (lf 878304192388087836) (lf 9002902902068126203924) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 1116976278525018136) (lf 9003074078436385194076) (lf 9076653869361651826838)) (node (lf 1925349) (lf 8855419045659984740416) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 122610043666506) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550643867) (lf 131948912074796) (lf 990900775847247908) (lf 12550643867)) (node (lf 17248559289) (lf 783712102706954268) (lf 17248559289) (lf 17248559289)) (node (lf 15772246187) (lf 1004413776705437704) (lf 15772246187) (lf 15772246187)) (node (lf 3424553) (lf 765686706262540296) (lf 3424553) (lf 3424553)))) (node (node (node (lf 882786900221427845) (lf 3318163) (lf 765688905285795852) (lf 882786900221427845)) (node (lf 55528357437477) (lf 13087014996) (lf 1062942977796407338) (lf 55528357437477)) (node (lf 50033618231379) (lf 119852807913512) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114419) (lf 14496292900) (lf 16712114419) (lf 16712114419))) (node (node (lf 3154239495) (lf 878297594512916496) (lf 8707854071681992327180) (lf 3154239495)) (node (lf 131403384971431) (lf 8043645186436697161744) (lf 9002956971651933814852) (lf 131403384971431)) (node (lf 138003407855771) (lf 8855364992568851546158) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 1004413779926663224) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838921751) (lf 2953117731) (lf 9003074038853966594068) (lf 5838921751)) (node (lf 12953526455) (lf 7600923333064909127704) (lf 12953526455) (lf 12953526455)) (node (lf 7315726437) (lf 9150666037728258162766) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 1062972121699680338) (lf 3162371) (lf 3162371))) (node (node (lf 10537361557) (lf 981891932828155950) (lf 1062970465587003428) (lf 10537361557)) (node (lf 125357547602052) (lf 981870486714220572) (lf 125357547602052) (lf 125357547602052)) (node (lf 16980517101) (lf 76972189581324) (lf 16980517101) (lf 16980517101)) (node (lf 3277107) (lf 972868788104249352) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2751537157) (lf 3260781) (lf 972868788372684812) (lf 2751537157)) (node (lf 127005338427527) (lf 131952334995552) (lf 118759202029618) (lf 127005338427527)) (node (lf 51132995624981) (lf 927837185984806956) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 1004403883113906214) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971768328) (lf 107212048171024) (lf 1098959680723779604) (lf 1224996691971768328)) (node (lf 11289668611578869858322) (lf 9150666003643397701648) (lf 990900776652734534) (lf 11289668611578869858322)) (node (lf 68725987057693) (lf 9298023804341949300790) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050845) (lf 909834883244310596) (lf 17249050845) (lf 17249050845))) (node (node (lf 10330320810210796666888) (lf 119859854393384) (lf 945849385739436068) (lf 10330320810210796666888)) (node (lf 16845856947) (lf 8855401009271242670104) (lf 16845856947) (lf 16845856947)) (node (lf 7986815079) (lf 1135024762163822678) (lf 7986815079) (lf 7986815079)) (node (lf 3440913) (lf 1098999263142862940) (lf 3440913) (lf 3440913))) (node (node (lf 778273) (lf 981884785264377910) (lf 8117396146029278461990) (lf 778273)) (node (lf 180326886850568) (lf 95660598984744) (lf 180326886850568) (lf 180326886850568)) (node (lf 16040943791) (lf 990868890211549196) (lf 16040943791) (lf 16040943791)) (node (lf 3375425) (lf 9002812823478508863496) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 9002902895471056437256) (lf 1597573)) (node (lf 1826967) (lf 1135014320964337722) (lf 1062940778773151782) (lf 1826967)) (node (lf 15906463941) (lf 864791188308672552) (lf 15906463941) (lf 15906463941)) (node (lf 1990771) (lf 945837291984273428) (lf 1990771) (lf 1990771))) (node (node (lf 13624254603) (lf 3506553) (lf 7453313345080875483148) (lf 13624254603)) (node (lf 32438613270539) (lf 8043483056850111528976) (lf 8707755016679445807160) (lf 32438613270539)) (node (lf 118211661586583) (lf 1135012667535654956) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 1062972118746890278) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013756563) (lf 107212585041944) (lf 828743702276407316) (lf 12013756563)) (node (lf 65424633258023) (lf 927825091356852248) (lf 9003002015344788996178) (lf 65424633258023)) (node (lf 1585320401457348640) (lf 9150666026733141884986) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056439) (lf 990900776048754758) (lf 2056439) (lf 2056439))) (node (node (lf 7969714099905612644488) (lf 113262784528428) (lf 990893079265738788) (lf 7969714099905612644488)) (node (lf 516151) (lf 783712100156801052) (lf 516151) (lf 516151)) (node (lf 108807751488355205487820840) (lf 860278797419986952) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408159) (lf 666607514057605128) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1098953083654569992) (lf 1409392645)) (node (lf 10805780625) (lf 113260637093966) (lf 8707746001783609655338) (lf 10805780625)) (node (lf 12322920488879339913230) (lf 963875879145439272) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224480056519836713138) (lf 122606955348004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652997285959254020) (lf 3539327) (lf 891789699013197836) (lf 9887652997285959254020)) (node (lf 59926403964941) (lf 819734300642869264) (lf 9003002001051137835064) (lf 59926403964941)) (node (lf 51133398278219) (lf 131948912312364) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 122610043469874) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312403) (lf 85767544397852) (lf 945837292588253204) (lf 10537312403)) (node (lf 35737953558553) (lf 783709904489005080) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925351) (lf 1135012667535917120) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 111057654505546) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627467) (lf 819750800632234030) (lf 990902974870536228) (lf 12550627467)) (node (lf 565315) (lf 9150404801462079504412) (lf 565315) (lf 565315)) (node (lf 62129722712109) (lf 122610043125768) (lf 62129722712109) (lf 62129722712109)) (node (lf 3162411) (lf 891787497707962376) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 891789696731217932) (lf 4765048839)) (node (lf 10773348921001831055364) (lf 138551552344148) (lf 7748461271151486107698) (lf 10773348921001831055364)) (node (lf 102158438002440724053245970) (lf 138546787287080) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114405) (lf 12818645028) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745239183) (lf 878304191582781456) (lf 9003074034455920082956) (lf 11745239183)) (node (lf 16174817455) (lf 927820694518611984) (lf 1098997069488488516) (lf 16174817455)) (node (lf 9224371956933029675162) (lf 963865984212058158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619420) (lf 122610043519032) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14429659287) (lf 95668450738216) (lf 882796790993436708) (lf 14429659287)) (node (lf 136902151184567) (lf 9150449835259330035736) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852630117) (lf 1080983764853276756) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 122610312216668) (lf 3260675) (lf 3260675))) (node (node (lf 88521223348365) (lf 1080971124630487086) (lf 1099008059235991588) (lf 88521223348365)) (node (lf 118211393151111) (lf 1134992876326518812) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211047) (lf 801717705861644300) (lf 7584211047) (lf 7584211047)) (node (lf 3408183) (lf 9002758780282980319240) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2751668233) (lf 3375473) (lf 6789167508031340363788) (lf 2751668233)) (node (lf 1035927981061849222) (lf 138551552344160) (lf 9003001997752602951730) (lf 1035927981061849222)) (node (lf 64327672045637) (lf 100061195714604) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 891817740720455718) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 1135014318145765392) (lf 972868788909555732) (lf 9731940489)) (node (lf 16308953267) (lf 702645107706527768) (lf 9003074066341757288518) (lf 16308953267)) (node (lf 12839492374438441861148) (lf 1116992771199762486) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345131228) (lf 118760409915460) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428900450345582600) (lf 131952334995496) (lf 1098971775351734308) (lf 10330428900450345582600)) (node (lf 102816351084699) (lf 1080947480969609240) (lf 102816351084699) (lf 102816351084699)) (node (lf 6912794663) (lf 1135026961187078234) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 129757338239080) (lf 3178773) (lf 3178773))) (node (node (lf 188431) (lf 1080971125167358006) (lf 7305793449980110340134) (lf 188431)) (node (lf 12175328519692063694914) (lf 113254932512808) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8855513644349823500462) (lf 122604942589964) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506497) (lf 7748461248061741924360) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 972892977360420872) (lf 1597575)) (node (lf 2214830097) (lf 963875884313002048) (lf 9002812842170206535722) (lf 2214830097)) (node (lf 1613965) (lf 100062001020968) (lf 1613965) (lf 1613965)) (node (lf 7986896947) (lf 990873288258060308) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 3375485) (lf 828739304229896204) (lf 13624500363)) (node (lf 90068884478223274941366282) (lf 79167790317584) (lf 8707773031077955321912) (lf 90068884478223274941366282)) (node (lf 8191327264458147414166) (lf 117653516222508) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956054201) (lf 1004403883382341674) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1220629) (lf 89620666974236) (lf 7453367392674450538516) (lf 1220629)) (node (lf 101717107859607) (lf 1116976278524985368) (lf 120960775422044) (lf 101717107859607)) (node (lf 843877) (lf 9298086860234290741312) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 122608834904134) (lf 2023663) (lf 2023663))) (node (node (lf 7969822190145161560200) (lf 117658683621420) (lf 891820483057057828) (lf 7969822190145161560200)) (node (lf 1564855) (lf 927827290380140572) (lf 1564855) (lf 1564855)) (node (lf 7181262891) (lf 1004403881100640264) (lf 7181262891) (lf 7181262891)) (node (lf 3195173) (lf 7305577260705321746440) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 7231790286609372577804) (lf 4630683653)) (node (lf 303139) (lf 113260637192270) (lf 945849387216158762) (lf 303139)) (node (lf 16040714383) (lf 1116998268757737512) (lf 16040714383) (lf 16040714383)) (node (lf 68727597867093) (lf 122608700391460) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537279629) (lf 119859854393379) (lf 945832894541742092) (lf 10537279629)) (node (lf 11142328850567594852366) (lf 1080943082922672144) (lf 972886384317087812) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 1135039055815114796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 1062972119552196658) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312389) (lf 963877533110681628) (lf 118757188763668) (lf 10537312389)) (node (lf 66524279136281) (lf 819738700702728216) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990891) (lf 981897974504915022) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 1098989367538212938) (lf 8657838145) (lf 8657838145))) (node (node (lf 1286173) (lf 864786796906020910) (lf 115455700910116) (lf 1286173)) (node (lf 1614019) (lf 8043645193033766928412) (lf 1614019) (lf 1614019)) (node (lf 68726792429613) (lf 74773770788872) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391789) (lf 74773770305544) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 76972793561100) (lf 13355786375)) (node (lf 30239321546759) (lf 1117010368419266646) (lf 9002893911361545863218) (lf 30239321546759)) (node (lf 120410953375891) (lf 119853210615848) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147495) (lf 129757338239012) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892706439) (lf 927831143100301328) (lf 828743699055018004) (lf 13892706439)) (node (lf 16107700398) (lf 1116971880478834704) (lf 1098986069003403332) (lf 16107700398)) (node (lf 53332555817045) (lf 9150666020136072118318) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245789) (lf 101162049855544) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 107214866432040) (lf 91266444738596) (lf 14429642887)) (node (lf 16711622809) (lf 8855364980474223640600) (lf 16711622809) (lf 16711622809)) (node (lf 7852564517) (lf 136347495694420) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 129757339123820) (lf 3350935) (lf 3350935))) (node (node (lf 14832378013) (lf 1135014320159031342) (lf 6789203551122010554406) (lf 14832378013)) (node (lf 1035941177349128326) (lf 9150566931048665137180) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927759) (lf 1004410478438940684) (lf 7449927759) (lf 7449927759)) (node (lf 3277113) (lf 7453250292487068925960) (lf 3277113) (lf 3277113)))) (node (node (node (lf 684626317392527492) (lf 3482023) (lf 8117333081340843999244) (lf 684626317392527492)) (node (lf 57727112241189) (lf 5756068777307456864272) (lf 7305793459875714990136) (lf 57727112241189)) (node (lf 12544308438262509879316) (lf 1135007169977434156) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2039929) (lf 1004413778718703654) (lf 2039929) (lf 2039929))) (node (node (lf 1187977) (lf 89620398571544) (lf 8117333085738890510356) (lf 1187977)) (node (lf 16443187379) (lf 7600761203478323494936) (lf 1062968272872112202) (lf 16443187379)) (node (lf 139103053766813) (lf 1116992771199860790) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 107764958167108) (lf 1056863) (lf 1056863))) (node (node (lf 119307280507017) (lf 136352529055784) (lf 909824986230177828) (lf 119307280507017)) (node (lf 12953542813) (lf 85764860084252) (lf 12953542813) (lf 12953542813)) (node (lf 16577781927) (lf 1135039055815114848) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 1099008066416705644) (lf 3326229) (lf 3326229))) (node (node (lf 86441664369572614215221262) (lf 1135014320695902262) (lf 8707745999584586399782) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 6442811432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 122605478903828) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227973) (lf 8707691939896383438856) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155659) (lf 3211591) (lf 882780300735184904) (lf 155659)) (node (lf 1826977) (lf 963877535123947578) (lf 945847188192903206) (lf 1826977)) (node (lf 14698504331) (lf 927837185984806952) (lf 14698504331) (lf 14698504331)) (node (lf 1657395039200706664) (lf 828743701672427540) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1138699) (lf 3309941) (lf 7305712370893166362636) (lf 1138699)) (node (lf 57728185999397) (lf 684626314640162832) (lf 882806689014251576) (lf 57728185999397)) (node (lf 12618104422856248573974) (lf 927847081589604396) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710259515496) (lf 122610043371558) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570207763) (lf 878307490654584856) (lf 9002812830075578630164) (lf 5570207763)) (node (lf 2007225) (lf 8855139800492854706200) (lf 9003074068540780544074) (lf 2007225)) (node (lf 778331) (lf 8855301948771138011194) (lf 778331) (lf 778331)) (node (lf 909407) (lf 1098986069003329604) (lf 909407) (lf 909407))) (node (node (lf 119307280490633) (lf 100066497314860) (lf 1062947375842476068) (lf 119307280490633)) (node (lf 1581213) (lf 85767544438812) (lf 1581213) (lf 1581213)) (node (lf 7047274537) (lf 630578720997998600) (lf 7047274537) (lf 7047274537)) (node (lf 3490073) (lf 6789032397843495747592) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3162451) (lf 118756383457288) (lf 1597587)) (node (lf 6509830169) (lf 105559559266368) (lf 972878685990748202) (lf 6509830169)) (node (lf 14832672909) (lf 102260219002920) (lf 14832672909) (lf 14832672909)) (node (lf 16443662547) (lf 1062972117538930708) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559941) (lf 3506557) (lf 972885281047347212) (lf 15944059559941)) (node (lf 837765199679471754) (lf 927820693310341136) (lf 8707809059874974351416) (lf 837765199679471754)) (node (lf 16644776150) (lf 138546787287084) (lf 16644776150) (lf 16644776150)) (node (lf 1153058410315055288) (lf 1004423674591936554) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 83418980732527781374738436) (lf 819744752848519196) (lf 9002893894868871446548) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 83568521216024) (lf 1099008065946943596) (lf 7010591510958326464662)) (node (lf 942187) (lf 1135012667535818816) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 945866978798223434) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107389979) (lf 13087014956) (lf 1062957271447273508) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 1080949679992438812) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 891787499385962504) (lf 16040943787) (lf 16040943787)) (node (lf 3162407) (lf 8707529810309797806088) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 8707529812508821061644) (lf 10000375941)) (node (lf 1400995) (lf 119857706909780) (lf 990885383489945642) (lf 1400995)) (node (lf 1974417) (lf 1117005965339246632) (lf 1974417) (lf 1974417)) (node (lf 13724936101522781798484) (lf 122609103093796) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1140973575) (lf 107212047712272) (lf 1062968268711362572) (lf 1140973575)) (node (lf 11745419407) (lf 9150404794865009737744) (lf 972892981386952772) (lf 11745419407)) (node (lf 138003542139035) (lf 864786792409727022) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 891813887665029176) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 1116999920441557020) (lf 9003001981259928535060) (lf 3691192343)) (node (lf 11511056563710617518104) (lf 7600896311467144855576) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1597603) (lf 1080977167783559246) (lf 1597603) (lf 1597603)) (node (lf 17249018049) (lf 115455701016658) (lf 17249018049) (lf 17249018049))) (node (node (lf 10478164980977407000588) (lf 107214061338670) (lf 129756868476964) (lf 10478164980977407000588)) (node (lf 6778691653) (lf 927827290783072284) (lf 6778691653) (lf 6778691653)) (node (lf 13429788193594314358828) (lf 1099000913752653832) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3522863) (lf 7231871349203642138632) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 7231871351402665394188) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 1117012567442522202) (lf 945853785262669874) (lf 88859811120682653817520134)) (node (lf 8929206034056095482002) (lf 1135039055815114792) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 860285396503117862) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224988445433233416) (lf 981874338628845584) (lf 990873288056274964) (lf 1224988445433233416)) (node (lf 1466419) (lf 1080943082923098128) (lf 118760544206918) (lf 1466419)) (node (lf 68725718605853) (lf 864791190456238134) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719069) (lf 891820491177246788) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31337759301653) (lf 113262784528424) (lf 882798990016725028) (lf 31337759301653)) (node (lf 11585104751532957843482) (lf 1116976278525345816) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 134156258156740) (lf 981902372954128470) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326221) (lf 122610311299164) (lf 3326221) (lf 3326221))) (node (node (lf 270363) (lf 927841589735833654) (lf 7453313359374526644262) (lf 270363)) (node (lf 7047012361) (lf 9150666010240467468316) (lf 7047012361) (lf 7047012361)) (node (lf 16175194319) (lf 945832893937762316) (lf 16175194319) (lf 16175194319)) (node (lf 3506491) (lf 7748434226463977652232) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 8117459179931387346952) (lf 1138821)) (node (lf 1826971) (lf 1080971125435793466) (lf 1062968270456193062) (lf 1826971)) (node (lf 1941707) (lf 1116988373152940072) (lf 1941707) (lf 1941707)) (node (lf 17248952557) (lf 1004411578487455764) (lf 17248952557) (lf 17248952557))) (node (node (lf 9597722763) (lf 3424633) (lf 9002812825677532119052) (lf 9597722763)) (node (lf 10920940896786378424328) (lf 702640709660016656) (lf 972886383511781432) (lf 10920940896786378424328)) (node (lf 135804250415303) (lf 105559559241772) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710125199416) (lf 122606687420454) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161191059) (lf 963859940656201752) (lf 7748461254658811691028) (lf 14161191059)) (node (lf 1499191) (lf 819738698689347608) (lf 1098997070428012626) (lf 1499191)) (node (lf 1827031) (lf 981886979791339578) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 945864779774967878) (lf 2105583) (lf 2105583))) (node (node (lf 119309428072601) (lf 105564055535660) (lf 909828284765110308) (lf 119309428072601)) (node (lf 138551351525532) (lf 1080949679992406044) (lf 138551351525532) (lf 138551351525532)) (node (lf 66528037642281) (lf 105012487553032) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 8117197971152999383048) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 8707854069482969071624) (lf 1409359877)) (node (lf 10805813401) (lf 1116999922857476160) (lf 9002839863767970807850) (lf 10805813401)) (node (lf 1695823) (lf 1135009369000722472) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 91265840758820) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887580933094851559428) (lf 3441023) (lf 9002893890470824935436) (lf 9887580933094851559428)) (node (lf 8633913991695749628042) (lf 1080943082922639376) (lf 1062968271664152632) (lf 8633913991695749628042)) (node (lf 136354006220952) (lf 119853210615852) (lf 136354006220952) (lf 136354006220952)) (node (lf 8389615675) (lf 1004410480989077554) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046451145187332) (lf 864780749122306076) (lf 9002920916466635718676) (lf 10182981046451145187332)) (node (lf 9076653868811560468630) (lf 1134990677302935576) (lf 1099008059235991656) (lf 9076653868811560468630)) (node (lf 1990885) (lf 9298140903429819285568) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 990902975072010314) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698127515) (lf 136350381572140) (lf 108858631045156) (lf 14698127515)) (node (lf 1581217) (lf 7084369465202851627036) (lf 1581217) (lf 1581217)) (node (lf 9224444023324234301610) (lf 945830694914506760) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457321) (lf 801715503818375176) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1105927) (lf 3375457) (lf 801717702841630732) (lf 1105927)) (node (lf 10773096719422698307588) (lf 131952334995540) (lf 1098971775352242218) (lf 10773096719422698307588)) (node (lf 63228026200147) (lf 6443139112) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980549875) (lf 14967046180) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301985295) (lf 819744752043212816) (lf 9003001976861882023948) (lf 5301985295)) (node (lf 131403384938639) (lf 864770299735310352) (lf 990910678431400004) (lf 131403384938639)) (node (lf 138003407790235) (lf 9150512897748741242926) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366109) (lf 945857083193573432) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893331) (lf 10939105320) (lf 765703198936973348) (lf 10268893331)) (node (lf 12416639129) (lf 864774696976515096) (lf 12416639129) (lf 12416639129)) (node (lf 7852597349) (lf 117654187327572) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 1098993765584724050) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230805) (lf 95668451147822) (lf 1098999263142838308) (lf 121506572230805)) (node (lf 1630279) (lf 85768350105628) (lf 1630279) (lf 1630279)) (node (lf 16980484325) (lf 860278797688422412) (lf 16980484325) (lf 16980484325)) (node (lf 3309875) (lf 8117315064743311228936) (lf 3309875) (lf 3309875)))) (node (node (node (lf 22541666230281) (lf 3309933) (lf 747674510937079820) (lf 22541666230281)) (node (lf 819750800901554310) (lf 131954482479200) (lf 1062968271261499442) (lf 819750800901554310)) (node (lf 64327135158341) (lf 95663149137964) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 882810541465698342) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731956877) (lf 1080971122617221136) (lf 6789149498030877360148) (lf 9731956877)) (node (lf 11289920813158002606098) (lf 9298239956233342550032) (lf 9003002008747719229510) (lf 11289920813158002606098)) (node (lf 68725718556701) (lf 927841585239539766) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549869) (lf 1004413780731969604) (lf 16980549869) (lf 16980549869))) (node (node (lf 10330428900450345598996) (lf 10939531304) (lf 118758664650788) (lf 10330428900450345598996)) (node (lf 12550758555) (lf 9150548914451132366872) (lf 12550758555) (lf 12550758555)) (node (lf 7047274567) (lf 9150666042126304673878) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 1099000919389798492) (lf 3457297) (lf 3457297))) (node (node (lf 221207) (lf 981891933365026870) (lf 828753597881057318) (lf 221207)) (node (lf 180326886834184) (lf 100059182366760) (lf 180326886834184) (lf 180326886834184)) (node (lf 16040911055) (lf 1004423672578670604) (lf 16040911055) (lf 16040911055)) (node (lf 3408193) (lf 7231952413996934955016) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 909801898499457032) (lf 1138823)) (node (lf 1826959) (lf 927847087293972544) (lf 1098969576328986662) (lf 1826959)) (node (lf 15906463885) (lf 927841584031383592) (lf 15906463885) (lf 15906463885)) (node (lf 7986913395) (lf 1004418175557320724) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476787339) (lf 3539321) (lf 7748461250260765179916) (lf 11476787339)) (node (lf 58827831877675) (lf 702640713149677584) (lf 972888582535069752) (lf 58827831877675)) (node (lf 135804116164759) (lf 113255335444524) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956283609) (lf 1098983323579875366) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161240211) (lf 1080971123154092056) (lf 8707691946493453205524) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 83568521183256) (lf 1062964968028962898) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 927847081992372288) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 1004423676470984774) (lf 2056431) (lf 2056431))) (node (node (lf 7969822190145161576596) (lf 5637505059) (lf 101162049536036) (lf 7969822190145161576596)) (node (lf 516143) (lf 819740897712635932) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 1004393985495842824) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 6272559592575707807752) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 666609713080860684) (lf 2483134469)) (node (lf 12953329817) (lf 113262784577614) (lf 891806191687614506) (lf 12953329817)) (node (lf 13893198023) (lf 981890277923356712) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 122607492284452) (lf 2007157) (lf 2007157))) (node (node (lf 9887652997286160605188) (lf 95668450910254) (lf 8707754992490189996044) (lf 9887652997286160605188)) (node (lf 59926403915789) (lf 864770297587662864) (lf 1062950674377801784) (lf 59926403915789)) (node (lf 67626206978123) (lf 136347495694380) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 1004423675128807474) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321931657349) (lf 89620667334684) (lf 8707809040083765051412) (lf 86321931657349)) (node (lf 66524816023607) (lf 8855220865286147522584) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990887) (lf 9150666030031676768320) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 122609103339594) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 878301994572759086) (lf 1098989367538040868) (lf 14698111115)) (node (lf 581699) (lf 837755298235498524) (lf 581699) (lf 581699)) (node (lf 68727060930661) (lf 990866691188293640) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244331) (lf 909801896485879816) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 945832893064970252) (lf 9597689991)) (node (lf 10773348923200854310916) (lf 981902379597906006) (lf 8117396152626348228658) (lf 10773348923200854310916)) (node (lf 102158438020455122562727954) (lf 117654187327528) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549861) (lf 6980100132) (lf 16980549861) (lf 16980549861))) (node (node (lf 11745222795) (lf 864780748316999696) (lf 747678904554389524) (lf 11745222795)) (node (lf 16174669969) (lf 981863889644453904) (lf 990899677141106756) (lf 16174669969)) (node (lf 9224371956933029609626) (lf 8855401021365870575662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227553884) (lf 990893079265796152) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159251) (lf 107214061027368) (lf 945847186716147748) (lf 12282159251)) (node (lf 136901614297241) (lf 9298023787849274884120) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315693637) (lf 1117012562409111636) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 14496366687) (lf 3285391) (lf 3285391))) (node (node (lf 10805813397) (lf 1116988376039227438) (lf 6789167522324991524902) (lf 10805813397)) (node (lf 127008023044231) (lf 963856088607408156) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584211023) (lf 828739303625916428) (lf 7584211023) (lf 7584211023)) (node (lf 3424567) (lf 6789167505832317108232) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79790579942186610048679940) (lf 3408241) (lf 7231889365801174908940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 1117024662070427760) (lf 1062947375842918450) (lf 8486322024707295297670)) (node (lf 51132995510293) (lf 100062001020972) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 1004411579695415334) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 878287699444989976) (lf 747678908983590932) (lf 9731940489)) (node (lf 8929061901273685835922) (lf 6420169582758764707864) (lf 9002956974950468698186) (lf 8929061901273685835922)) (node (lf 12839492372788973043740) (lf 1135007169977679926) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056891) (lf 122610043617348) (lf 1056891) (lf 1056891))) (node (node (lf 84122774184073) (lf 131948912074792) (lf 828760191729549348) (lf 84122774184073)) (node (lf 138001260044443) (lf 1116976278525444120) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911047) (lf 9298239996915272777818) (lf 16040911047) (lf 16040911047)) (node (lf 3227925) (lf 134148204068959) (lf 3227925) (lf 3227925))) (node (node (lf 778263) (lf 1116992774085738550) (lf 7748515307749944885286) (lf 778263)) (node (lf 12175256455500754599946) (lf 5637505064) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 1062926485121916940) (lf 1974385) (lf 1974385)) (node (lf 3522881) (lf 972878683709046792) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 8117513223126915891208) (lf 1204363)) (node (lf 4362346525) (lf 963877535526600768) (lf 7231952432688632627242) (lf 4362346525)) (node (lf 1941725) (lf 1080963973643681832) (lf 1941725) (lf 1941725)) (node (lf 8255332435) (lf 1004423673115541524) (lf 8255332435) (lf 8255332435))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 8707691942095406694412) (lf 7453250302387237781643)) (node (lf 90068884532266470469812234) (lf 783705503087001616) (lf 9002920936257845018680) (lf 90068884532266470469812234)) (node (lf 9076798002144061571222) (lf 119852807913516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284696) (lf 1004410480452206634) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 15944596496403) (lf 89620667007004) (lf 7748515297854340235284) (lf 15944596496403)) (node (lf 135802102669479) (lf 1134990677302902808) (lf 1062970472834891868) (lf 135802102669479)) (node (lf 876645) (lf 981890277923520576) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 1062958370959122502) (lf 2023647) (lf 2023647))) (node (node (lf 1269787) (lf 117660831105068) (lf 945863679390810148) (lf 1269787)) (node (lf 1564847) (lf 85767544471580) (lf 1564847) (lf 1564847)) (node (lf 16040960235) (lf 882810539452432392) (lf 16040960235) (lf 16040960235)) (node (lf 3227941) (lf 7748299118475156291592) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 7748299120674179547148) (lf 4630814725)) (node (lf 319523) (lf 113262784675918) (lf 8707809052178392956970) (lf 319523)) (node (lf 8781650092016033906830) (lf 1135012667535654952) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 108864469516324) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537246853) (lf 136352529055779) (lf 8707809035685718540300) (lf 10537246853)) (node (lf 11142328850567594819598) (lf 1116971880478507024) (lf 8117459212916736180292) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 1135043453861691436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 1099000916571226162) (lf 16846315739) (lf 16846315739))) (node (node (lf 702645114753925252) (lf 981874339434151964) (lf 1062968269248233492) (lf 702645114753925252)) (node (lf 35737953443865) (lf 819738701508034584) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925315) (lf 113256140800078) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 1099000918181838922) (lf 17249050873) (lf 17249050873))) (node (node (lf 18143888187405) (lf 878307492130979886) (lf 1062964968028782628) (lf 18143888187405)) (node (lf 1630403) (lf 864776896805077020) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 122604674154504) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359023) (lf 1062924286098178056) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 1062926485121433612) (lf 11208351879)) (node (lf 56628540153895) (lf 1135024766928781398) (lf 891810589734125618) (lf 56628540153895)) (node (lf 1089990970954113218) (lf 131948912312360) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 134148203995172) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 927848735286345744) (lf 882786895388770324) (lf 13892968591)) (node (lf 16107552912) (lf 1134986279256752144) (lf 9003074065242245660740) (lf 16107552912)) (node (lf 68725987057755) (lf 7084387493895012302902) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599029) (lf 122607895380024) (lf 16980599029) (lf 16980599029))) (node (node (lf 14429905047) (lf 105564055535656) (lf 1062940778772611108) (lf 14429905047)) (node (lf 136902151184537) (lf 9150512885654113337368) (lf 136902151184537) (lf 136902151184537)) (node (lf 6778560549) (lf 138546787385428) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 134154915053663) (lf 3211529) (lf 3211529))) (node (node (lf 10537312397) (lf 837769597188259894) (lf 801732000116785190) (lf 10537312397)) (node (lf 1035945575395639430) (lf 9298140883638609985564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927727) (lf 891789698409218060) (lf 7449927727) (lf 7449927727)) (node (lf 3309881) (lf 8117333079141820743688) (lf 3309881) (lf 3309881)))) (node (node (node (lf 79174032212100) (lf 3506545) (lf 765688909446594572) (lf 79174032212100)) (node (lf 31338833174537) (lf 684626310882066448) (lf 7453367412465659838520) (lf 31338833174537)) (node (lf 12544308438262509764628) (lf 864793387331960876) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528440295481) (lf 945860936248999974) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1319057) (lf 107212584615960) (lf 765693307493105684) (lf 1319057)) (node (lf 1466517) (lf 702645110390882328) (lf 1098997069891141706) (lf 1466517)) (node (lf 16980353181) (lf 1135007169977778230) (lf 16980353181) (lf 16980353181)) (node (lf 1007735) (lf 107759119622212) (lf 1007735) (lf 1007735))) (node (node (lf 119309428007063) (lf 138549404860456) (lf 945853783786012708) (lf 119309428007063)) (node (lf 16980123835) (lf 783712100156768284) (lf 16980123835) (lf 16980123835)) (node (lf 15503777959) (lf 1135043453861691488) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 5460866824533992112136) (lf 3375385) (lf 3375385))) (node (node (lf 1319067) (lf 864793393975787578) (lf 9002893904764476096550) (lf 1319067)) (node (lf 14698537163) (lf 131948911886376) (lf 14698537163) (lf 14698537163)) (node (lf 13577380161132323242088) (lf 860278798225293332) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260741) (lf 9002839845076273135624) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p37665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135a1f0c3bf07c150361ab9448a7fb0f0c9fe53e9848e4fa22a3c54728194d862879360a6ef0e749bb545b9142227c36a545990a61e0e4488782a8af462c23d919a8f2b1e540fe50f3a1e64842905c4e928691dee426877b02551eb644887ac9077055490581948fb31f6442c883a8faf22443eb54559002221a8ffd0f123fd514e1618097055551469e78886a89f15f435042cf8e4e0b3c10c43e180ce15fc1f0544d81b6035c014544b8a7200741395449873a19bc0a9832aa3f3141439e8516a3ef1cf42758123284a4ec4a2250f5a1ea11cc2379120a1eb44c423d92c688c70f0c23150f3a3f211ec87a50f1a1e243cc23d91f6a1e311cc23790f0a88f13aca1a5445843e510e0d081c2a59311cc964544188f611cc965543f8e6a1424a19844d107a20fc45688a1109e20d428b81e9090950f639a943b89d65094a1cc221286f216c0e187918ff21e42a1ac22d282550ce0d386b5089a12f2a18c23503254fce9f9919f21be11b48d1451b8a0a146a1e6c045079950be28784a6a85b4b4489e8477263950ae2f285e30a9150a61ce8153064d509e429888f9122223aa12c505044213ac28b4b3b967650945898337161d50961a1833d18292cee1a2833b06822ceaa11d42311f60d0c4b15423868a0d04483542192c6504c4b8541f843e504c627541d80b6506e021807aa8330b041545417a28e4b64238931498431c3438a86f488c718cc2314b5598422d52905c50f0e364ffc33a84a0a3ff43e4905847123fd50567158f5108e23c22231c11908c524664be8a2f067e2462a09c5050e7a145c9d29336a8230f042d68548a81f011c042540d8a72007413a4ceb83fe08240c947bb8b360224294829d10ca1fac3dd4c2199d60cfc19a8c2099d730f419c8ceaa817081c10a819296ab2d0c58e833316a950260878464a80f005400e807aa80b4fec9ff5403803201eaa00c50f09554ffe02d8274a7fb1434287845ea7f715f42bc872685df090c17753f988e2400a9fbc22f032532b6656844d19614fd61e1810f08c54fce9f990e308d2439a9f9c47708e246ea9f8c3c308c54fbe11a819aa7db259c484833f14314fae021818701014d4630287bfa6a21efa2b9c0c9057d0c562b9861d062a14a4133875d10c94fa62d6809d05590a6e120808905354f9e2f885ed0a914f961208089053d4b9e97392d107ce4af2973c3e907ca4b9a9f1cae901562f8a9f0d09902d241029efc82b0ec14f7638a870b0d4d4f6e39686d4a7b3055424f53d780724f4a9eac1ff041206529e9c557079120064268800a7a307fc104819aa79f21343bd53cd868a19129cdc3b503824d9c9cd903190061df63f5877ca03f407c818846f20094f2e9e5847908da408a9e5d01f08e640c299dc5350a6e1b2238dc57f267509b638d871704da0b429e4c5d9072e032415e4877913e228443b43a98e5e0e4411683a8a78f17642dd8602a78b1cc41d345198a0a1ce428c53c38ab2166c120808926f20a74415879aa7831f243ba53bf8d6e1cfc39353bd877e144428783e0a777023414e47c991321f220cec19d0aba156496f419da34e15548d44199833208040ce53b98232119a18bc395062d4cc61c89330a76f0efc03080df07c14ed62879343005206a410c53b3915a1efa9d8c8510f1322843c453af846e4eb60aa819a8d6f1ae435b854884e70914139533b848a4cea9d5c1a3097d4ea62ec8604a74f176412d82bea74b1fd442bc85910ad4e8e0a9823706a6066a9d0c6b5034e0d929cfc39b0d8a178c393539d8a1a0e6c3638726a71314a49c485c4a73711ec082812ca733154c12a53978f3a1d7e44d875e8d5303dc03f46a58d521c3435253958e821bd29c9c86b0f3d4e461f49282a71f0a24129538d8d9e17129c5c5310a560f729c4c869113221729c3c6cf08f2191a9bcc23d006e4de29c2c5990b81095e11e8256a707166c15a85c0a70308bc0cb537f8182072c0ea8218a6fb0dbc10c537b8ffa21ae444886aa6e717dc16f40f383b603cc06047b5a6e61ed29bcc2b704ad4dde33c815f06554dd607e807ea6d702449b5481390264dce44c87faa6e3070405a536f802e003c03f536d902622643cd536b802e003c04780f700fa4da60c0817704314d9e2ad803d08f60f229b2c473020e04b29b1c55d04ad4d8633c815f093d4d7e11081fd0a2e1e4c456884ea6bb0eec30c810708ad4d6e075889f11421daa9acc12d26af1e843bcc8730ef1171e40988990ec1170e3c388591129021604980c08107021400680828a3f171c28f85c2a6ab16642e2410b821a042c10c47ab8a2217cc21f475d8eba1eaa405c84d10154d2e9a587b4a6a71c2430288ab26a322b443a48059132204a3a7c74f1009219e2cd859922d520ae44c87b4900f055410c47578eae20aa3a8c75110cd1f363ab87cc8f971d4440347a98f52226c3e5534f8b8a4d36409934b913221a240dc89b0f511d6e3ad881aa6930ef41e647a791321e9a3dbc8890f6d4d1e076934590aa1dbe43e876ea68705640ae8028a683056c0ab8028a67f05440a78028a67b0324075533b80ce09d20fcc1f903e21abc1b386d726731f84456889ca66f0e441d442cb848a0b2c1535335a50611a4950500d87c60fa48064253847a094a7bfd3331efe00b401890369eff4ccc7ca80371efd4cce017803500763e02998c22d074d) (ReplayFast.packedGroup 6 0x324074551f8e3a0b42a8ec72f28a5546e42a887b0ede213c9d980c90bb24ea42b9828301d554660d095178d5e0d9aa8ac5a30551544e2b29348900f143c40355118e62543e99b86d72a1b22143f7550b901e2152a84c137026200a2a83c29306cd54164319503906e121aa80c07101d553fea408602a9fb08ac03894fb8a3651640b954f98e7250cc99854d98e765362a7bc7830ed953d63d28802a9e701c407694f1a68a146aa77d3b30ed153b61088192a9d70e9c3c38172a9d3033c21a54e789da525aa09c21f09da504aa72c6c709b1525e11080ab2662525c42a81f10ede03a2a71c3d129c3199c0a684868bbf1abc0d0839309da1cbc1108505109e21443f08789110a0d9c1b281c3038a1b5c36a93630112166c30d81050b8221a441587c910ba0a7417786650bbe2182a6fc153065552562eb9494a9bb0324a6dd337294603a2a6cd4ab29af521430154d58372135aa69c791115153460d386b506cd41ee83d82b72485533e0399398a99b080c1088194a997054c19654c980b609caa63c19101055316a519336a9871cc499b40e58f1a0392a60c1af09ad52fe03980eaa97b15fc1ef54bb8d5a12faa5cc559056e4de4a5bd3930b89525e1109496a933526421954b583e252ce1588366a94f1cb4a53933083f31abc36b81f9113a4ecc15e54b187fe52be0dc86c709ad52b609181c28c0f1c7425046018c0e1bec30054ab843e52a2a53c85110aa221443d94a6a9531cec99b54a78dae1c0430154a585260af2a51c7710fe95286116949f8e7a4cdca4ec7f510ae146aa4dc73d266d52661f8842ca92f4cc49d881c4a92b032c21954938ede03aaa48d4810c09523e43d8604a91b06840e2548ba762514aa44c6bb09ad521e2eb83d1086952163fb8880a9071e243c05481a8e6146a3c3c7870fe951fe1e883eca8fb4f1403f547b83461ab422684bca8f31644a3bc5d70c0951d6a29947390ae21faa38c77301d551be40f8768a8db03f4041546b8b224ea2a34c5e1057d519e07587730c091e363b7878ca8cb1d5c3ff54638d5a12f243bc8770dad518641b8484a8bf08440cd543fa8a650ce36b9423910a2142a0cd34501d5501605e81e4a7a7218442753c780de02ac07653c580ae016410c53c380161e5a9a3d34726614eee07486030ee71dcc44053ab802e01ea9cdc6ad10b14e6606580eaa71b1cbc9c3c4ed28a54dfe3f4885aa6c71b542aa86d6859f0e7c167535f808e4dfa3ddc2410f752d56282935e9077091441d4b3b8cbe50fa18ac23f0629246612294048a2f1cd428b48b58e5a4f1a459c555270d22c62aa938c915f141ca1948ada8462462450c245283115ce1cb8572913f2cec5aa489b87224f1244cc3b527a5224615b93c2911300f49cd487d8b3a4eea42cc5072755213601d9362908308f49cc40f3808203ca3fcc0410d510bb612182ec849f08f412742bd872e0af214fc241053d0a76120829c87fb0ee41fe4319872a0c62133c23f04cd098e11f826284cb08fc13242bf872e0afa1fcc3b907f1095611e825484a308f412842f184860bc21d3c391074d0e961c883a487470e441d143c9876a0f2222ac3bb08a90f4e1db83d288a30eec228445987761162229c3bb08a512fe28384be8867142c21947938ff21e4a3fbc7f90fed1fa63fc87e88f8f1fe43e347b38ff21eca3b9c7f90ee507f642c81fc8f1f21643c7482590b22092408c85910811dc642c87708fd72164408478790b21e1a3d2c7eb0f491d9e3f587668fa31fac3e8400b909a002a424c84d10911d96426876490f721f443d482390fa208a407c87d101d1ebe43e87ae906322444184837912220da406c89110192216450889e907f228441f482f914220ba3f1c8a10fc51ef645087bc90c322b44304759915a1d6241ec8ad107920ce4568832903f22b440f47e1915a1f823e9c8ad0fa521ce4398884908f21cc42347dd90e61f72422c8891089205e44488168ec722243b147db91361f6a42ec89910b91d3644c874c904f2264413470991621c22455c8b50e112196459870890c722bc384486191561c22294c8610a51217e42f852890bb2174294479990ca14a23cbc8630a5107f63cb81fc8f271e640fe47598f2607f2005c75900151d563aa800a8ea71d4c005474d8e9a002aa2ec43708110d961c9836486cf0e4c1b344bd8a0e12f2242c5090909120e2848482890f142424344358a1610d21fbc3b907ed0fee1dc83fa87eb0ee41fa44578776115aa29c5050a2d144e28285128a2b141428a5449848e514a8fcc22d23f10f361de83cca7ff09149ff53d98a1e4f62a08c247282150261e19408a66308ac28c426d8e7a4cc206dc0db04d94ee631993b8a6cf0ed49b353798ab24de29c5c05d27154e861c993a085a30e7c168443f8a2210fa153c247054d0aae12382aa8553091c15444d18a1a1342204c3c108110ca61ce8328865b0e74196432f873a0cba22fc3c308bd0de61cd837884eb091413a4271848a09c213bc24504ed0ab612382ac8597025c16544678786119a230c3c308c109be122826e87bf0efc1ef44a38a1e128a250c50f0941127e287849e864f0e74193432b873a0caa17bc24905ed0abe12382ae87bb0efc1ee43d9877e0f621edc3bf07b511961e184648937143c24d449d8a1e127226cc50d09b1135628684d489a7143426944d78a1a)) (q (ReplayFast.packedGroup 6 0x109474855f59c5a0e6c1cc95f51cc60acc1588e911b9e1bcc0f1838e9a1338b401d823d073e0e64b0b8e970aba588c42682552bea398c15882db1b9e03d46848e8aac47585c74b96211c5a1574b13803b0f461e849e788732c51585eb138e2d0076585c6ca962b0f464f3c09581692c4558ae6ca8e2d007658ac2a98e8aac5738b412a82852c470c1c73556179c5a00ec1cf83992be639bc2af96170f46095cafa8e6305620b6c07a8dceac2f38b42af803b199320041e44c059c5a3a2c2a98c05199200ec12b87a3100258ac74b83072c2e588c1e49630ac473324b158e97060e585cb118e8908ee58c6af98e6eac57588c7448e2d1d16154c6028cc90076095c3d088730f464f3cb13962108f258a609686470d9658c2b11d6232c52109c7375629ac523a5c6028cc908f658aab14d62303c60e6c1cc86f1071d588eb118e6f1c5a3a2c2a98c05199200ec12b87a3279e589cb1b812d2c523a2423c96331d2d58a6b119628ac6f588c7378dcf19920704b1ac4191d1158ce1838565079a585ab11cdcf1c5a3a2c2a98c05199200ec12b87a30eca1e7c43596331cc60e6c1cc8c7f073e31ac14c96231d2220049b3960b1d2e06f4377838eac470e6c1cc85c52c46582ab19ce2d1d16154c6028cc90076095c3cf886b0f461d941cd839f0732584415482a71d22165c04380b50b8a588e0de9622999337fc1828cc8ac331e8443986409a130a246ca4cc9861638b47458e6b050e1c4c39083991d2e1a843418c3c980b3a2c1cd87130e420e7c1cc95f51cc630146ff8305061639ac74b86a10d0634241498cc8980b38b4afa8e630562373c1cf83992c32589c716803b2bea398c7458553073e0e646ca828904aa1e6c3e49617060e0be474b8e672c420bc41498c04ac2f3a2c7168d95051204741098205073239ac0c99616abeb38b4b0296112be958c60de839b07320e3ab17c38d173558b63138658ac570e646445629883239bab10c61b2c42399ab13c107020a39fc733839b073a589608c863305ed588e365838eac430e6c1ce86150c320bdc08c8e7eac13166cb048e62ac3f093cb0ec7630161586e3e388aaac3303d416d560587360e7cb02561782d22c4ab0ac33316f9584e1cf839901f60b6ab08c39b073e54523e7c61b020a584417787cf0f924f3c441812b06861912b08c337066a583a9e6c61b020a584417787cf0f924f3c44193cd0255584619c833b2c1f04aca288644ac1b54c405a560b811202d2b04c39b073e165c2cc82af013a39e23b1c7630f3d581eafc82548fb31f64ae8560581260a9ab01c12b26ae2102b00c03b2bff04ac9ab8254abfb12249fa55fb84ae57e632295f790e61e82aface91056e373aaf9c565079957c607e82daabdf1f6424355eda68a574aaf5c39d073e57a602d826eabcf0e4c3578860a9b708a4a6d4631a9ea094a316c6310c591b5e35786d6abcb00ec12755e38eea04aaa96c0cf2a59562e0aa8194a71b07c407548398e5e0884abd938c904708ac065958b0a351bee06588391066208c42784350df6574a26ac1b90d8e1352af0c72f2af9577ea5183a6abbb0684aedc6af06c9576633b832eabaf1cbc26f9452abab1cf4ae955478456551aae9c22b0a355746333814d0631573e1499518ab9b13b40e255cb8292197c24255c98f4a1e62ae3c4ed18a957164298855111e21ec34687050bf9570e27384e51abd57062c68c5eab7f56fc65984e1175556fe26f84ed174556f62c68c68a8ef163ca3b55bb82be128aadcc4df161156de356943eab6b089c0b955b38cbe1a22089c11702260862ad8c59107d956be0228080ab5b1cd4a7dc22729f556ae27383faab530e6c0d68218ab4f06bc20284d6ab4b01c4aa154558d5a137c36b463fa8aa18faad1c29329a1526e11682930d6a069ca4d95a186ce1f8c3f7559f845a526aa9dc8612a755676065821d2b374e34accd34501d1551639c822b2a89565e11594f1a9e203aaacac0410181564e0388172ab2316ac156558f84424e32ac6c6ad0dad55beab781c2a84713a4a11415782ae0c9aac5c4332b13208c42a5587800a02d2ac2c4e9044e55f2ac1c15f0941508e9ed9423266156060aa84a0aaff13a4a53557da8a655eea1186d483f30a4c0fc543f8e5e50faabcc3c30782134aab6c293279255b41b35577880e06dc26b53bb8e5a08742dd80ab2775540ea818820aaeb054c0c9806b01d555cea3780eaaae3534c0e2556f8f1e1f9aab6c7e30f81529e2dd94a6aad7534c36a5569808e0302ab3c2e7065555963d6828caac71d9c401400b80161ee2ab0c043278a00a2aafc189095555769e2807aaab7508ca2955598f061fc41d355578af60f7aaaac153032d535615582a70b5a5352aa9c83710a5554643d8600aa9f20fc428554d844601bc075554ba66e0714aa4c78f0fe9551e06580e8aa8b175c06593ba828b128c24d81550961050e0a2814305de1f343aa41a9835206ac0145543828e05ca3b9c59100e618043b980ecaa83086419082d0aa7f0964196553d903e54ee43a8602aa7316440399466aa6f05cca7b80eaaa6b146ca2c8174aa531764064884f10aa4ecc3b7887b279254a407455338b8a54c63b38870aa5f19c4393552d8bc210ca316c62d0e4d54ae2f082bcaa530ad430155278ea21e72a2ed45d0859549601c80b4aa4708742ef938caa43) (q (ReplayFast.packedGroup 6 0x39642ae9675025e3d243bc93cf27721e844438ebb04aa186c9e093cd0c8e0d8c76f86cb07560e3ab66c479038222249b38ebb10065aec3be8f49020e049a6f8c2b51be15ac6287850d2d623d2428896cd0812007c230564bac96200ab66d6b11e9214f49fe56b1ad6210446fa56c78a1a2f546ac84e11abd5ac672c96c12d8e388c09c96b0ad97143428896b5813a16b420456b1881e3dd4b5a83bb0a1a5b2c234846f2d623d9ab65d3d710065b263d29378ad8f5b1c2078f74ad8f5b1cb5a9031806a041c1dd847120624f5ab58d6b11ef15b1e0e0840d1ecd5b163658500ad87005c06056c19eb25afe28784a8ad7b5a4c7a4550daa1a1b4ab5bc50d2d6d5aee287850d2d155ae6287850d0a220f641ed8535002e1022318c03f0c620f22a28c12b16e751443234b71860e1bd2581cb032d722dc42768b72ad7313842738b78ad6f2d845b184e115fd54ae067952aad6b102c78056b38a1a0784b58c6f10a015abe11096a728a540c68188126ad5b11ec2388f792d223d22b55d48f074d5aa639c93312d4f51cc30256a583d2146ab51c0fb2d430eac172569f856e3962a47d48f0fe55a760718448ad37543436a569980b60202b4bc05b2d2b010c0c28d94ad27143c286968ead23189c9fe568f821e1182b46c69b09555a2e1e193b8ad131bcc0f085009bc337841f08dd0ad0f01741ed568597aa56e626f8bccaa1f1cc4356950e9d5316642ab8ea8a97b019ca5e45178a0a13a431e8517284e1a22581cb032b722c12b41c7450d4d4f06082861b02564f04178568182264fc2b3fc2f7065a59f61a78351095d59ee02a82649b77022c6dd484d856e2132b3cc7e306c959de1588fe2aceb022c08381c1096a04b43ba8805104e0fecb39c52708ad187e30f862106c959c61b493e8acdf4d649bc566d8d761342b35c53704e959a6155853504e5599e04580b0accb22449275663896259743a28726acc3063c0bf8218acbf06bc26c565d896219b42544e79851239e2b2dc2c105555966045859907f14f962cd82b527c9595e1f391b0acab0f9c9745653863609d2b28c75d0f31593e0b184a8ac9b0f9c93155278b32549c294482d905a592e3be812aac9319f425655bb8cf256ea9a7c08b0b324d3c1fc5647806e00c47c44f63a8ca0f2240dc81b0f391ea62ae861b04aa0bbc3e4879a84c73d8c3cd82550a42147417787a904c53d8e3d387c91ec5591614b829504bb08fc12e825f2785590e3ac87ecac8303d403e554b843e552ab1fc2b32c7b166c2e25637821258dab1dc55f007e095ab1cc55f199300fc6648256ac6f188422b434986220d22664ccc90f4558d63fb8896ac6721cc43656318e6e0e9a7b8cf71025958ae29696298a7a19629a8c4b508ad3dc63bc87ff07913d8e131852505dd3cce3a687749e331e9c1324efd8c8a51440964ee78b361702754c3c926f61702744c471079139563eb876c9c5b0adc1294df18b3622c26ddc4b507f536969c985c09b1f139c9aa4c05980a363c1ce839f2c4d367e006852b2691363e6028da51b3e363c6028e2d1dcd36966d28d8f980a57ac6dd9351083a363c7b88dbb1e32106c77e4d8f9be2363c6dd80310ab20adc72a8e891e66022c754879b0f461e7c402876510d60fec05a85c509ce3d8c20c93519e323bf2754d3791b1d3a2672a8d8f1be20adc2ac8dbb00623a24754937901121e6c3d1879f10561d94435829d016217042e285d90e5a4d442b94e558b3616647548e891e6538fe02d95489b1f301472a8e2d1c7e57ac1f38d8e9dcf0f9c773562784e214ac1379621801a4d223dcc7b90eca582a6d2cda518093c666028e2d07d20f9478c56098c4e4fc2b01c5990bee17026e7c2a91b9e0a9aafac61105b956ae07b95498086061c03e4cf5866633d2a93c8730c893a5ea9385949b4b0fa46d24e91811202c26cfd5eb1b3d369671683e32bd63692744c39b073e16b404e82ae9cf300c44204e6fabee22ca735c59d07f107f628580cf03f9398e08296029c5b0e741cf857f00ce09da6ffc03b02d2580a6e7c535002e09da684c55904ae4e4c9aa4c05980a39bcaa48e891c5a34246e780371bfe1e6c3d1879f100a1d94435841b08163a4473c85592c120adc9aa808b2b5602d26ffce2d1a12373c6028e6f26f2106c7484d09980a10747374c05aa923a246848dff180a11d47314c059c5a00fc2af8d091bfe30141e488030ffe1e944398255060a0c2c7358e97068258843225549abea136c6848c051c5a106420f8421081a39bc7488dcf1cf2157c01f960926f2022c3cd87a30f3e20143b2886b07f602d42e281a3043e530caa481c2ac2f19f42584e8b81163a0e3d187650169398e1858e969b2b03f403e4d099a12365474b847b1cde11e4b1a4d959a12589c716803b1b2a398c74484771cde15941e6962b0f464f3c09281c1083a373a73fc4891ceb01741ef4e639d06585c3cd88051a120e6c1cf84191cde11c473f86271d160f8c73a848908be4fc425984c1003e006473c83df0a6a0abc7319623811a16741fd4d95860e3652733c08b016936566848e6b02d23654af98e6f08ee3a241808e671d0605a46ca8c0506860cd40b19627073a57d4b0b879b0f923a2cb1186211cfe31ec32a83cd1cde0f8c73a84890951588e6028307060239ac733833505dd585eafa8e2d0076095c2af85591cde) (ReplayFast.packedGroup 6 0x186409387110a1e1c7c2868ecd0d420a1c3418253195a57e2771c86b016a171475ec1bd2d893a561f4812684cb15c4028828304c90bee17d8f3a9cbb154c9c74d578aa6094a378c04326e919060218d9485f7022c1dc96931e9a049c32082fb1cba3af411e80371eea04243cd874d009e1bc4b4a8dc28de3143c288805300a23c841f08e948c830c2c77196931e9a049c388871f0a1a3df4350854f0c321a0c72e8f750f4221cc32086cb0a023d7409c94008c7f5a24004875b0c7e5a4cb6d96b30832049cb698e5d0562355c40187a5060a5b5a31fc00908321d6c00481272db6153415b9693024e143471e8e4b03c2140436586f11cc2355cb6c846f0c3218fab6dc419006e00e471e56898eb65a2400456d98cfa1a0c7278e7d1c715a262869688adaf085438f8841050e09f41448e9d1cda367417f805b05820cac13756d38aa6154471e56bd8b460ab26abc7110a1e1c7cb5e8d570d3d5b362b8856f1c6338c41f08e42ad7b50bcb5e51f9845a1cf41d393a523f15af677b8f611e825ac623783c88eb700243ad84191c16384e1f18126993f0644257475b8012383c20c8e0b1b1a049a004c127193e1d6c70f8e130012382cb588e0f1b1b39641f48d8cad630f8c7054e018a1e14442b8856f1c020f8470740099c56049c2a796c11c2e186423596b11c1e15bc00456b18a1e14441ec85690013002420d85991c4d3afe00893489aaf5ac4254475bad7a327c3ad8d572d2659d47b087190e2214347a0846b096a106c37a96cd1eb939f60c494009aaf59d4796475bad7a327c09396d32d261d6c1da85510072355c75f8f291e7e11a430c83c90ff639f442e823d1c8d39f628785110ae215bc73e83e11e193afe09385512dae0fa475f56d7807211a46dd881307913afeb498db11b5b061ca364d57ad7a327cb69875b024e5a4c6ab83e91b6239641f18f109aaf5af464f96d30eb6049c6ab8dad193e355cb5e96d30eb6049c72c83e31e19355eb5e8c9f2da61d6c01c81270aa211a41e487fb104e1c44287871f1ece355c75f83e91b8e061c25782fb0d41355e2938c9f2d7a5b4c3ad84690072049c2a883c90ffe21cc6ab86450d061e5c0c4964987d23672aafc0cb2b2d355e32281870f2f143cb24475b824e143c7778f091aae19f4341955f1d89002625a83b91b7620643ad87570f2e002422b567f8a1e14442b8856f1e0339cc1f08eea9aaf3c24b498ef308d612d4093808b0e221c7c6ab86a12cfe3bac1f38da32d2e39cc11f805505f63abc78080371c7959feb498ef3096a022c10a850f0e3e143428883e107b20f6c7398537009e006402e823f1b4600b41418f011d5e59fc1b48bfb1c7a0ac474f4f0187723d9c0848f00ada75b4c77b4d578a1a355ab69cc9f2d7a049c2a880392da60f2440187a52dae393c13e8840adaf049c1f196d58a1e144474383e11e255b4e23a8f609e4b143c2888e9b07c23c92b5ecc9f2d795b4607e8448ad7b3d54b3ac7110e3e59d4b5f56b183121a8264fc30b193d5a7e2878187095140c60c894009ef3168c2e84dfda8e6180a6d6c3e91b59327eb4880a1040e083c2868e1f1c26079470b84b5193e37f47bc8bcc9bfb384c70f96911c2e12d428690311aa613b46ac86ef1c4e0adc6fe5031ad22385c7bcc4691c16386c78ec565079a3c74b5f4c9f896a143464f8ba309d632ba7bac553006e095a7b3c4b52c6d3d663438863911e218a7a4cc33066a306279bc79310b614525b9c61916e64d92093cf59024e058cb5f4f018eae1d52711d4270d1936fe15a960a824f5ac479b8dbf0b323dd478081271ece5a7c7a484b508d25ab47118f790c32115c003800307f63aee40988989c475a7c7a481271ece5ac479b84b51eea3c042348dbf2d5a58dc75d90310606388ab56c59910521d5c40b87ff07f6000444c50319eea3c040938f672d3e3d242348dbf007a041c818569f824e3d9c6df8f751e02143c28683c327723aecb498e23007a11dc0829031ac9622626fac05d2779049e7ba8f010a1a5a7c28081272d5a078471141278a1a5a7c28081bd1eea3c042108df5007236fc287889910061df40f08e232062049c7a4810108c15a7e7ba8f01084237d401c96b11e6e36fc2ab85990d961bc47bc96bd11321ff4435969f0b895af623d846f2d7a388ab67c77d024d3dd620c96c11e923dd47bc8dbf0b625ac479b87190e2214347b386f508d612d4b66c6cf1ab15b06287850d08c24ff4008852f26913dd62b296c11eb20f3476f8f1da8161a6ca174edf8aca3a3e02593489cb3143c28896869b7f36fc6fa84231ee936fe7ba96b11e6e5b0410a850f0e3e14342888e59083e3d9c20d8f012d223d2425a93c108d2388c7ac8189030e3b7c6df83e51e3a0f84747832d060633c41888ebaa7830284103820f0a1a04740e081e5096a11b45e64e599eea3de472c8f6727825a4c7a486192d8214342128f010072156c23783c90ffe21cc32386cb02721402b3ac189279b1a84a1753c19ef2388c01a96751e924f343bc87ff26ce4f029e6c107279a00d42868127037a1bcc2805675a79a143c2868461020210940958f010ef21ffc9b353cd88f64f062128f009cb33dd472c803908363c0272ccf791cb25b04388850f0e3e3d640c486a1094d396626d80a12d623cdc2878207041e143471181e5038211e4b668f01077a)))) (q (q (ReplayFast.packedGroup 6 0xcac00c966a8827047410a850f0e3e143423d94151d363d841e193b927fa104c195853727fd1e5e30f852502ca5a441f18ef28c3f14942388e3c8b0f0f9c6d145258a4a14bc9fe85650832187a292c419023a14942c38f1d0c3f187c7b784731e89187e23c846d1ea1161e287850d1d7e11822b6c80b0f45149629296911eaa151e23c8f608a4b3d5422ac46d1e81104e388850f0e3e502c73643e1ad2204742368f1d1e810c6e00f840882cb059428785111c6105960b280091bc20f8420e831a87c3161c1f48da88637143c2888f0082cb161c6d480310512154c287851102ca0c6c740847308e211b4792841307c239cc2b28425ac420f6a209ceeb1e2e109c20984251bc23c3479082b71c5a022c2cc8ecc86373614287850d07864ee4b48846127fa15b479280190a6e11e43d4847b277a3c5c1878eeb1cee109c13b84251bc20aec1608f2111223a820b2cd852daa161c6d480310512154c12a879b0f421f2441388731bfe57fc6fa8e6502c6059418d856d08aa3a042a385250f525a4479245478a1e312a292c7d90905115631082ef08aa574433395ee86370c6c2a385251e4a187c3cb86449b0b041c0828d851d0218cc2b64df59cee0efc2c38da9051200c42a982550f4221cc2878dff2bfe39940b184af0cfa1a6c792861f0c89161e07e8e591c8639dc02d85870a6e14d4287850d0a2211242fb861100fe3c8400780110056010402180450812119c6f08dcb1dd63c3474082b708e23aa26c2c50f0a1a040408384671d0121c637785d08d03077cab4461f8a1e143430c861b1d024ee42b645879bea390c6fa85871b0a3baa2c3c6810ada161c73282870aa65aec740803f04aa1e8c40088711bc23a2430f4871807e154c340856d2d763a046fa8e7700b60f2407b847110e25524b6a4d858d0215b42c38eab2da9360e23986448d0337d473b805b042a1c7c1738681065609d2340cdf51cee4ffca648e430d02154c15d8e7700b60b047508d830ff237826c1c03b0562022412b879b10561f2414e85271d611a0673b80091b9606146f045879bea3ca22b6c50f0a2239a2292c50f2d1914762b785710ad23804b6a85872cfe3a8c73b85251b5214742b5cdcb1c0a59d2292c1911be114762b785711b0a3c942b48ea31cee38046c1856d0ad61474292850f0a0614340178e471d4e1e6c3d187a10f92209c9e788731d621a047408f7d08c11a06083847308aa04ac22b86450c8e052434086ad2a093d36b3e82749d4f0a2412a4d858ade161cb3f811d0ae23c74b6a45878ade15c47a6858708f611c47538f248b0f15bc2b896d51c02161c792869b1b093df600c82749d630c3c18d8eb1020a0bba6c2c56f0ae25b5470083e9206236a22c3cf4d007a161c7234d838a1e14446c283e11b053d362b785712daa38046e58e472d26381401f8e811e4a11bc2c3c51d0a4a16142c396069e7757dc12a4f299cee016cb294ea7ad223a0273ec86b0b7d38062b785711c025b52734ceb107c239a2700ce011cfa0474a0596be9d03143c2888e8107c23c4273ecea71cfa0c0c6e54ea79d4e59d46e54ea78e221c7c3508e010a1e0474a0584aa9c033804b5f4ea5850e0952700ce7d2d7615bc72c8f112d3e38047538ea5020e14740b1812b0ef21e842c382551c8d3aae388871f2be64f32753c56f0ae211c4239967f2be63c92752c03b1c8d39f673e96bf042a1c7c195856f0ae215a4a058e5927fe39da73ec5710ade04740048de12d7e061c6d483e91cf93a8e287851107b136a628785111b520f846cb4e7d883a59fa736c6a10955399628785111d920f847364de18a1e14446f04e6184fa0a246cb4e478a1e1444b664e358c220b7a702c69b1cf937c602d95ae830b061407a941c9b97049c0048dcb10e210747054d8d87c63bda6bbc59910b932b6115934697d335dc5f440098012103c0938cad1b1a0022656ccad0c3e0024b6581271c6a38147298df1081638f26f8c59b056a02242a683b5007237c473096931c9611a49eb87fb10061ff4413876710d60c0c05a85c51c6e139cb1b4e2789ce383e2768d529c0b104c71e8e4f2d3e0f8c1f496b91b5137c61da84751be24dec9eb4cad824e3814004461f8012049c656861f1c0b389cb5c8f2107ce370cb4f8f5c8c3f187c00481271b1b21c42058e0a90e336341f18e0e8c3f38142cd80092d9632b47518037024e154c30f960b0ece1d9443887a31c8e170230fc009195a38142cd96cb1d4600dc09385530a22102c30f85c10bee39943d187652d3a3a42732c0370aa6391e2c88e2c8c3f166c04480370aa608f4434886f10e220ac3b287a527ca0a747488e2d1cba0684064821d050e09f472380eb076a1da41f185870fc25a4cb5c8f110c3e21726bbcd7709c235f2702c0092d9632b47328e049d3b147c9c993789ccb5b2c093840d08163a9c7558ea3006e154c74f8e650f4620041e484692d263a92732c0370aa638b41438e651d393b8e2fb84489ccb00dc2a98e2d1cba09f46cc96971cc93a8e15b82b11d5532b620780088eb7021cb5e808b01123a8a31fc3c905f7558c05a400980121d6cb44863f05f632b42cc808b2db6049c2a68ecd26f200243ad8ee31b26106474a8e3c9dc75a7c7274ecd8a1a1e8c3cf87651dc5391e6d18ec52d2e39ca656d6db05f6391cb5996931e52049c2a683051e7e) (q (ReplayFast.packedGroup 6 0x197c419888b0d19540e06595028d1f16342c98bfe8d171a3c37c868aae7b0dec5f8573b835e1192b9cc155094a1282b9bc33b01655cd60d781e4ae671abc31e86d495230884548573189f2135aafcc7352bf138067008514a86f0884275943682b312840ac849aae5f025c1554f25828e3c92b96c7891c615cae0679503829a540aa69c6d529a6070aaadd55b0dad581e1a19606aa070f443339502ae533ac48fd5727828e1cbca7d57258b260fbaa41c1af09f6135a27ec4fd298105aea41816aae470da415457218e6a146aa1bd4370a295c7e1799376ae3b057c197571b829a1212a1cd43928a55c661aa86a0ae2f089c1118aacae2b1cd46324e01a7623802b89c37b05ee0c32b88c72f09d2514aa81d50308695c3e27691f882b30564232570d828e53eab83c1492e0d5c2e110948cae13135c26881b327e15c1e1e8865f090d5c1639c851aae071ce428952e783ea10d2806d2e720195c068e583e9234546761f483e723395bfe01f83c8adfb198419e868cab5f1ce4ad7851aadf71cf4a7d56f98e7253eab7bc6cd10c15bd62ba83d2ade706e40d884648b8705cc2e18688ade3057c19656ef9f0a41e41f3907eaddb00fc12a4f199e321e6a974d2d307c64ba2b75d0d1215a0f8c85b56e9a0664b6c1f292f0adcf00fc803567b8aea59eab72c7d30631526642b88250a26146c26d81eb29315b8e10f889aadc3044c23256df8816106426b5571806e55c474856dd806e0004ab8c76304a54db60d195712b1907269b683fa838f0da41864175838e079c0e4417182ea07a40b856db83de070ab6cc47b2c715b5e1b4838eadab30ec19b8c1ea9d71cdca7556d3868a2d4ab66c06304e95b0e8e88fbf07d2469ab5cd18b1f620fa48cb56b3a56e3ff41f49288a9d70894a7556478122591ab4ec7351c455a5e27c86f4ad2b06e41bc568d80ce09cab44c3a72c6a1a32b42cd232bde356ab40c6610a2d4036813900d2005405680a903507c6402ab3fc06509220f7aaf5cc5f2bd630eab3ed1251d7e452ab3ac00f002e0202b39c69b0acd59be39a966b844e146ab29c00d2d85591e0e880c0a757003c9d556419f820f948d9563785fe4ddaa85d50b0a3500be0178fb2ac5f222c44b87d30fee0c640f483a6ac430dbc1565607844a57aaaffc33d068a2fbaafcc2211c4557de1e88486abdf08b4af552c187ce0fa496055eb8e7a5276a4e826cab9b1a0c99355c38d6a4f4aadbc01f0181388e711851a816f1a6c25840b38cc21a32000c0b7000202caad9d4270a35218e431868cab5f215443d85fc859b0b342fa4f339e6604b2ad3c05d07b9569630d810505e1561609680070169560e00b82aa96e711cc5b95535806e59baa82d6912d0153e61139534a9e7088ca7953c7843a4f1a3ddc2b50f75391e26e8e469d1300f474445178e56145aa6ec4df2b6d398e01d8e62a8f70884ae6541d8e5e5612a0ac2232b49503e11494dc923357ac48c491184422442750c22b1d4139962708e64a7af03d4aca4e2d806e38b29e6c03b04a921c62b088709beb11b46fa484d847a21329e0c03907914ef61c4962e83fb0e5c0fe53b989c2570a9d3c4e528f54e3e1cb93a6a0630ad48184e5d806239729acc03f2c8d4d4627d95a6a68f087ca615201876a4f5a43ec24110f933262af8477199140c6044859b05393df602e93ea9eab154401f8ea49e9b19e4ac1434984f20d22796c4ed29f10c5e33083169e53514cac484349e4b01d419c95b49e4301941ed4f1d841208040f24f0d89f61192780c57707b93b3603082189d7f11d423d91429d630fa41f292009d5f08940b7491189c2514a487c90f12221522755c84510513a9e2f585489d430324acc93309d3716ec39686029d0f032c2eb84348c5318a432c4e8181260ab273bc70f0e2e1bd2739c73f0d3d39b65fb806f157139a61ae81969ccb068c7004e47915e553c28a4e318442070a702c22b2bad380611081c49bff1cd4ad945878c360bba0b2c58702ca5a446ff8deb1e8210640048f552782102c7964dff883a05926fac10726a105962c38d8d02c93786a1a8c609ba3041c0828eb28f2f0d4c0cb461f80764d6412a45878c3e36140b287971c7a154c2c3841300765a4477981070a1e593caff45879b965a7c2c34da983be503a6c2cd851b2f15947478dca9b0b047478e4c9fad0a2f3a3cbc61f193e1e5c08e8f1d193e0c1c76247978012372c70287971bb1327e143828b1c7a57cc6c9480b8ac2168c43844ab830e12aa3ecc04100b659023cbc51d1c720a246ce86a98082016c354451d82ca1e5c28e8009083a374228ec1650a3a1e5e1f18e728a4b12d4b398dba8a3b04747438f1d1d0e0594388850f0e3e5afc25386a103220f9c6cb44138a4a059420983e30b0d104e0b283e30f2e104c01d85530a4a3bdc3d48ec5050e095428e867d285d14763ce87510aa6147428885950bee5b423d4c50f0d36327a3cbc4130aa608f42928165076e1474287850d0a22187c7398f0908e63bcc1e193b908c24ff47578101003e006429b86150a7a102477783e71b464ffc187827305de1f3429482c10b3a3a7a30fc3e302c9104e292861f0f2e0474287850d08261f6423d94151d363d8423087a927f91f66287850d1ce63bcc23093fd1dee1ea600c85371e99104e10a850f0e3e14342098e731de60f0c9dc846127fa) (ReplayFast.packedGroup 6 0x1bcc1c686ef07120be41828f7f0b9e0b7415d85f10be60b14bb4841b081e60b4b809015307e60ec2ae98371f061d84c2381c11f2d5c06be282892e0160b67bf95eb15f6058cc1690153076157412a87a3100260d4c24cbf32bde2ff2c1ac55d309260d4c1ec475079160b6c25970100ee1d7c3ce8255305a093a3b0d8370ec23e0aaf5d8432bd55da61df8f0107b2006c24497690a913e2e7c583e31f2160eec1e8fbaae035f74b80919d30754bce1f483e525e535862c985911ac1612e02980511d6247d2be2d8392e5209ecc1d982ea90b5214be24e6b811a39aac24cf8905623f62c23d3591f06095c3d18765015a02240458fdca04711d42349022b08b414c1f4905cb087610ca7f8b8cb08753fca6c8c38b0832fcc8fc8bfcb07f3f3c7dd827d205960f67e08fb31f023e544448faeb077474c8d290e911124612c1cd05d04f641ba748c4dd17151d8674887610eca20ac3d1887d1eea405a9e1c055278560de7c182b130113e0e7c1827d1f2160d67c782b11fbd60ce8e9847921d160c682e8283209560be8e5828322b560b62a9855d21a60ac4927582ba376439c23991cea8634cfca1858298ab6474ac13d17508f64362c12d15f05064742c11d109223211bc887582186820cec6395421a84225c41168962b03f154c997581d860a562cbf8581ba2ba5eec7de8fab05023ec2bddd7bb050e09e47e857bbaf763fea8aed81b051609fc142915cb03760648a98283232d6066144827b23dd605e2ab855123a14b6e2a985590abe4b6ac0ac57904e55eee13e8fc48e471c94391801900ca5eea954d81508f611c49545815a51611cc9405813a3e20acc8eb4f9fb0263e6c7cf846f1f51604ec09847b08e2408ac09d00b08e64002c08c4712381507e5c3941f1865603e30d8646b01b1fec40283fab01746948aa82831f6560267f0827d1f85601e30c8646b00b467c86f84732351600e1108e00b00312c4253815509455b56b6a8c64afff25a44b7895f288e2472bfecc9123f232d2bfdcbfd2ff350d45f957f798be5fd6a1a8c3aafe70be4bb4856727cd5fc61b082f92e395fbe8f592ad05063fdabf6c6531ce55fae164838905b95fa6bf482830512453abf4d17304f647627c2cf8505663e02bf3c2b320c54936158924cacef3e4cb3b8fbea0f70acc83d57e5a1ca05a48c957e3a67e066ab28c23f0aea5942bf0d53309615f7ebef8039005a3ecabefd1af22d23eb41f29166a96f0adca5b57dda0a60f9482a57ab8c665eaab0fc0890562587abedc03b1f3555c62ac8254aa6708d4be651af8b360ad40449533016142d68d792372ae242d2becc55703395f5e7eb82b31f615f5690f82b323155ee619b91f88caf195c2b34afbaf722bea5b8c7170e1e2dc2be9c7392d4d523e39d948f29555f460d0954aaf9f129c9e857cd832606640aa84a6abef4adc15b919695f72becafb55718ab255c2bd9c7372f660e9abe5c2932a555f26b82858d2d4d5f1e2c68604af1b1c742bb97492f1d5b8639287232dc144ce899846f224534b66968b532f1a2f02a1bc1a309c238c2696cbc11a4634b469881a3286d5da638b871d2ed15f1639d8602a8e75c0ca398600af870f9485a54ff8e7253fabe0d3a52b3d17fe39d85feaf7f1c3c38e97bd8ca61a82ab8c2b12ae15eee0dd8218af732bec112821f16094dfeac7937f2a315ede1048211013e4cfa3eac7d5062d5ed631e84e92bc15eceb1a868aacf3015413354ad89de52b29c3c72b270d1f56b3c87d4aee75dcca8c579b8e6e5e6a665c0cb0192332abd8c6ad1a055ebe116851aaf5b1cd432f8e22af57046423257a982724fda366c8610d9a1a1abd3c661066e5e4ab7ac0552de95e96020807caf471cbc79457a184565a72bcfd0b107ce4312bced0e5006e4102bcdc72b1a694a3e94792ad07c64a0aaadc4ed2ab55e6639d83a6aa17542c1f65797821e04fabcac7350e6e34c2bc9c7372d11034e069806895f708b4110822715f55e462728d2aaf1f15dc1ec578d8246348abc5d1ab1f720f9c8e256a5a5ca4c741f39024abef2d4410d8bbea5db4bb41f292d690430f4421a8821103e20dc42796a52bed5cbe048808f0431012602480c0a6fb1c94391976d2e5e4df2bc4c00d001e0382bc3c06107b94b9e32f83d125ce121abc2c5a705555e0e04c8218af0351ccb81577f89d647e2bb2d33f2eca00a2a30c4d910a6112ca30577d88961352bbdc3e91f195de600f813eaeef091c1248a212d2a27fabbac34302dd5dce99c86d6aee3005c1ee55c38a0a570c488576f8d5a343aa45c4ed291651eabb6c5a705515946b28967aaed712c425057698c9e18d2bb3c3d12ece146ab96c4eb0246088c03885152ea621440f7972caecf5624a7457658266064a17ac34f05e95d8e27491f882df048c11284ef11361fc43fa87830f1e05babb0c3c3077e56ec4cf575f8b9a39da0adc32b0652056c13954d389de534abaec65f2bcd5d6e2cf85d0adb709141248328a84f509c345416fadb605babacd5e70d5e5d5e44e86d49d4f17bc75357558e5618f4344575389d6048c28a9459a8b205b2ba8c1b9071d20ce4199706ae9f1404216574d8b1a5d02ba5c047027d5d2624f849b02ba0f72ba3c249078618cc2a4574583d610d2ba1c8fd11fe15224d3c9a5134e1522ba0c33701650bd617a94deae7f46bc1f291a49067))) (q (ReplayFast.packedGroup 6 0x96c2b9549d8e7608b4a4e588f8cd619a42a4588d874e07d43f887832b25622e11483352ab25052aefc2292bbd62261ab94cab10f599c2e39658abbf577c07555cb8292197c39b83a70fe21e0c41b888f1d5e572c2398688b10b52049d455938446564a3c3c7872f315be603a96f8b1071ce4ae958818e7e1bd2c3fc19700866112c3ec7332ba6214c42a888f10f61a1cc3dc7050c09125624a806507bd61e633684a0ae9314ac297974902b2119400c83dcb0ef0f64bc798758af61c9ac39d3d503c94c6623484752631542609b8131073e513410c81ab2a1161c612282d0b0df004c00d807eb0db4fa4168586b84525212a8fd51f065d61a603083dab0cf08a499b58658b1a4ea23dfc5d9057e1efcbe3c7332f8d586e28583970bc2586c15f58598bae1ccc2c6860510f221fc41b9858b0c7577c074586182a6064ac2fd4bd05a1617601d825526af4d5c092585ba5ae11b49655859904a4b9ab14c5612c521742c2bc58d0d195086a1092dcb0ab175ca4254c5a98a03b2c29c5d7025d61361c382e4b09714ac29a85d0b08b017403f584198a61634628536d843a02ac9b657c98e665f22a6bd52b2a5a20943e2416582ca049a097c73b29ae0e92094c55f08e2041cb004003825e000c09456af8e725abac1fd32507ce4baac1dc33f06662cfac1ac7390e5e34e25dec4eb09ba2ef2c17cd3509ce34aac12cd711afa139c5f0581d98ba318c2738b8c9d2313ac74858178b22180259dc4dd16750b362d382ccb02b157cc0b58118b625f62bcdc7352f355e563999794a9d31784a744e2d8ab238b217ac67305e913f635d84fcade319e4b78568d8afe5a329a8c6c326a155061cf95408287051c0a157ffa13a424c1f19090affb17cc2f382dcafe7057c25457d3afa65c12bf6d2ad232609f48f557eb88723c02bf0d7e1050e0a048ac57e1a38a09e490657df867e0d045b357dd856e4592a2cc22728b1456e140828722b547ce8f9827d2335459e8f692b104fa465283bd077056e0ad48b35077a0ee0acc82957bf851a1eb43f8578d856a0adc8b9524da3a24934868576981320dd408a81baae07017478056e18e7a30f2b28cd211776138468f55eb8ac60f32a99c1730f0e0e8aa48c05b302951d627887fd908a1ff2265c09b099606ea85ac0fd2169429623990a4a8434c64238914aa83f507cc0890eca83f11bc23d90e2a48707040968007015d45be27584e518b942d630585b4a0f741ec921464f8c9e48b26fec34116ed378619b8c1896e360ec199834119f91d8639c8dfd2e051c8ec1f982f051209ec90945798af209c2379cce706722d4232bc73928ea180a166c579059916e68cb82b3245516d62dc85b48c9f459415a90508b73193cbf5981a8b6b193cbdf83890ba616d45f98bff180237845fe45b58de6193c1c482dd0be603ecbf5984d057645bc83d87610832195c27c84db30a654cc09c80ff1f0a03542f885ed01c62dc4bfb85b90b6a0e0cbff87232842152485a97290c2a0edcb28516f8c9e0e24bf580fb0de6613491692430ec213fcc1a4de18e761634116949096e30e24379876109b65fdc2c68de118791d8638b870f0dea0c2cbf0464f81f61bcc327835b22de194c1828f7f2bd62dc426d83310d96038cbf582dd309a0aec20c97d90ebe5ff42c887612fe63ef28b7c64f06b6613432786530de60c141c1838d06b657ac5b884db066203ecc208f8501fe03c420c844309f2507cbc687232fba0accb77464f8712193a3b0d825303a5fa23afcf8522de5fb4bf4464f85ba17cc07880ff309a5fac3af95eb0de62dc426d833101f6038c20c840d09fe13e4bef97fd0b22193c1c187232019193e32b82bb0d961c7425884a702fe0624bb484a31efe5b8432797d92fe63ef43b08fe0afe75fa48d79838afbf3e148b797e9056a61123afd5eb0de603ec07197eb05ba613407f80f116e2136c19898411f0a106427c985320f6058c32b86cb0e3a129c0c48f7f2ed2612cc0080772dc21d7c327879d2fb255c4bef97dcaed317cc2f885ed077e3c04bb4848900360bf4bf95853896241eaaf5c3892bd55f9e03a8b52abd71bcc5b883310ba65f9c27f95ea8e473c0400b8722b0a32fcc600833717dd613e5f98b0b06863002c26c2c505b93f4e7e99199309a3efa7e9d84f309a09e47e9584f9ffa09ec8f8584d850a09fc8af522da332427c158922ca2df0adc8b75827a04e3f3413e8fb8b04b3e0c4489808b03b09ec144889120dd5fb615a9830afcf1bccbf597469f0b5fb47c2516f84f65f9a83dd07b22de0ad482c57ed856a0adc7d6578d856a0adcc139166a487490c86382b1238d5d1eba3921523a209ec8195747ae8e3efc13e8fd2ae8f0a24c1246f38de6106c377838d2fda167c806857708723c04bc685cf001a0064032974727de04fc18657ed8e3a1bccbf6981cb08f15dc21c85f4b03b0e2420d86f32fd61c748068577087203fcc0e83d8a90b5214a5458439f0e0fa4848582da90a0e8a379c38d0de65efc1c497eb0b6260b4c0d9834b07734cc19d8ce6b06b174c38e983530862beca6597c5306f30e460e833718c15f1611697c4b06b319461d96d50686532c58d582d8b625fac3798389071a174cc0d95ebabd660b461c821f171960b6af797c584422e0ab80c07502e53e5e110822715e51bce19897eb0b3e16c407d80e30ba6) (q (ReplayFast.packedGroup 6 0x56d60a3833d2b696446b878a8cb21f1cfc3534b5996b24392c86c6550acd642e08c9360a37346848dc847121c964263138464b02b1c7438786a6a5b74b6cc0a91a70a9a4692c83c64b0ca21522c82d1c50d064722ae6d5cd2645640e1179509032d026e1cf80d701360862c80caa5066e2a825a7c1f9169d63fe82e81c121d163f60aa866d094a127aac4c0cb290e5624c4155b1ae0a214c40695b0b10b164439c9884ae4308acb9058fb82a65b32b8ed71d153a01d4540571d80e601c458553e58cf25c723dcc7b927c963e611b9860b1ef10dc79058f5857640c2c51c43700cd6226c4c8464aefb5df4242587b8cde6222a62c22901565312c2bc65f30ad550e19a9542b05311d49e0560f8eca1e8c12b42618f9208fc30d810510ba1d341308586ab4314f4232557382ca188aa97c50f2a5d199631682f68cc71f8427686af03425464af386d726c651ec33186650f75551630c81072c1d0dae1b582f6995b11a45b4c55f278103b602198a281cf039c0f580ec96cf1ccc3f887f3111e21ecc3d868c96c30e540a3879296b3470c23c91c8905f514c23f882f10a12d2639881a309ce552a57fc229121b032cab98e869217514caa784be8e8752ac0d095a083f30e240fc8a85164e0e1c57f80ab16c61d0c5b28b692b3a11045ac4743964e07e49b981f9150a0e1c57f80ab043a1d0c5b485bb31e91d0e5b1874316ce1d1c1c38aff0732242c4868b4909b613845b0850d0d7632b437a86510c964f9c393866d311e1014b844cad870e2bfc5a484e116c21aec28681f9150a02ac3a18b670e8e0e64485890d0b62172c2e79545311e2d642f98726969307e45428387292e2bfa3a1c1f9150a0e1c57f8b2701562d245b28b63162e1d0c0398cac8e872d245b28b170b1e07e45428b27070e2bfc5b194e716d21d0c05584db09c22d84c1486bb0b621bd431b987cb1eb1dcc58b4b4983f22a141c38aff164e02ac10e844116c62d64b9080cb2b312cce12c980683f30e245b498f505a62ccc59382d916ca1cb42ec85bb03f22d22c7ac38731ea2bfa5a4c37b169163d62768b62b1e748cc25486a4ab0709c413785352b0561c62eb94feb05308ac3b95783854e025cbc15823868209b2c03c34d2de15b962ec96d38e725a9cc4155298e7254a4c4156bb8986117aafdd11708e24a22ae5d2a93045558ebd595baaab3163c14653c382e20894aac52eb8aa60942970c2252b954af6ab180aea54318f499552358abe154c94347638aa260a2056c03704ae1d8c05650ada5064a842389110a0ef0d04b694f6f96f60cfc69b4f6ba5c24af27a2c24730e13cee7a6968d2de13cc6337832a9e2f41dc91a91a7056242b277dc399073e3b6e16d8eb7888e0b72729c5591b4a38b2711c22504522a1a70fc34f2995384e2f0972a9bdf1cd42c9833b04b602cc711888b03d25b926dcd5312c1506160c28e528a3b08fc9e14185830a36e420e8efa830b37bc01b8e13030a147477d8e1f08163cc270fc51d1df6387c2ac8eb69c3f37bc28e8efb006e384c12987a30f3e1d94435808b0a2202c4071841b0892580c7b5451d9bde00dc709855f04a61e8c40083c90a3a3dbcb488f4508e2002228ec47b08de147470f4e139db63bec6dcce951b7239647098f169db710746f782b71d6f106c7b5451dad263d12209c55d1e76601a0c2c127050e0a2413e8edb1b72059428e8f6f1d6e061420985932bf5061670f8009030a37ba75bc61b0c323adcb5d8f44a5c34bac23792e0a4d7041c23984578c32115a882d26b220e11bc882526b88f611c49354f199e32094a41cc4ed107163c6c4193a52f3120fe27188ae906b20fc41a45f1873e17c439358ef86160c1c0cb58ed86024dda0d9c1b7036562d602098b4b1d7163434358e99152639e3fb9336b1cb3d2c2388f02aad713bcab594acb1c715949a480130a9163860e7813eb1bf3c0caf98dc0b1bb0d7c17141b3836600a2c6dc35d0331636610884a2a9cb06e4a7258d78a0e14146a946bf8d7e1b0c2a458d58026009409f5779801e5de2c69c50b0a0a34fac68c2c12d19633eafe85371cfd633623a8f52b19762acc64c1c11032631e42384f2b18b122478546098c121c9a1fec50b0a0e02342ce83fcb18717dc2ca58c1b15e6294c5858bf8e8a19b434f58bd803204fac5dd5fd1e9562e615d82deb157142c28398aab16f11ec00158b18a0e1414c5844518a0e142430c84509d57141c284861908d662dc7558450b16f141c28286cf08d613c2c5ac095005162ce00c93f0a8cb141c284846f0c32519444c58b18d9e13c2a32d46508a162be28585070b320fd2c56c287279962ae04583f6b153070427944538a0e14240838452b14f0fdcc52c8051085628e087802880f301e49f758a18b320feac4fc5d709d65abaaa9c4a530f1121eb829553090d627632586511d4d5cfe1ce866f0e4d019e033989ea46719b43505231a46248cc1f38fd8a163429c85883e321894676c4e919d2e7d627e2bf83dcb13b3ef47d983e31f69626e33a84a0ab230dc4ac855fb8aba57eaab7c1a12ade5462c4cc62f0c561c9a338c6710e4e18bc251519f88d6467a8ddc46f23754ce699c8366b12f1cac357951926721b52311c6250c461c9ac4ac21d01560712c49c6ad09c61b42abdc229297d51a6abd85129dab033ca344ed19daa3b4410c58918bc2) (ReplayFast.packedGroup 6 0x1454427881f29d21d641e88141143e111c2518a2b0cda652225dc443062910cec6c843e862b16d417185b5137e236c064805114660e5c1df83c30e82448c18a84db09fe13e44988a23145208740d1850708822864ca6884f103e1d6421a814107a2287c28795bb0946279438a871d1e6e28bc6f78962862b286c0288a330b9a236ccaa99731446028451484410456137450c83151262068c70043158142236c0288a330b6a26fc4c88385325e0a4c500431380a20e345194051a1e224c43b084fb00a1056e11580e880a3056c0288a2b0b762642028c44714461d8425d8a290e5e236c115945310a6213c42d8783062612ec514872f11b608aca2988550ede213c3f093b30b6a26fc064815b0866155428290f122520e5c1d98a2b0bb216ec2d98ea12a364f2407588610ae600b4028831527421ee23b0c15b286612ee51490f11262136c26f9950886728a439791290ec2236c115957c8627207c51488db045616d44df80c90e5e1414878893122520e5c00e8539002a0efc1e1912309f6218451184412dd6286451784332ece287cadd98fd04ee2794483807d282a2d84038831309763f2a3b0c15b0b6228a439791290b6a26fc1de8761088e28ac2ec84431432526445393daa86716c4514872f0b6a26fccb980a10ec2553c46d4761a1e202f449846d1ab3221920adca2921e224c4a1991230ec228ac514872f0a0a43c449891290b6a26fc1cb83bf0786136c27d8a2314365d14c4986d1145e18dcba98853109e1e0c41e886102b6287cadd98fd13ca6504483415b8e8a16d4333883f13ca28041a882f302b55d4e26d8a290e5e1d8451594530456111c46d574589b628a439788a72b33215c289554f81925156115959928a51d86a2a85b5137e17643b05455a1e224c45149433aaf2288c26f872f225250cc28950f1a1e228a2894c3c107861abcca150f1a24643c4517872b2dd616d44df839707820f0c282822109da514c427885710ca579cca151238b6a26fc2ec85e11456110450c50f1945213b4110872f0b6a00741de853907820f0c50d912329ca28040d086af28a6578442788510fc21e24aee94ad1c620b9c483811d08e611eca06835d250209dc4f2831121e1448e50d8a2909da08840de86cb004e0ef400a83bf0786288c28093a7143e56ecc7e89e5120e04fc0a381232252448c1f29752a74f13b4110872f274e553ca2945b5a8aa0b4c50d8a290b6a24c42758221327e2864a2a84471456175c39c851910aa21ec51589632b5f164430245b5a8aa0b5ca2a82d3132216d45198a2b0b7664fc50c85d70a6214fc2e899750ec3136c3b08a288b6b515416983bf078616d4add8a1f327e286416b896332ee28ac2eb85b114521ce4301887f0b220f4441297452b5d16d6a2a82d301aa0074011853f0a720b5c13a9979070a0ab407e85b505a165e64b18a2b132214c429f8a330ba216ec07e9746b2ef0ef41e080bd09fe10b2cbac0bd32e70ef41e0842cb2e316ecba354678e66519acb7c5bb29fd519e06585d70b1e519acb6c31f04e960e6282850b147d60c60a494fa9ccb60c414498388f1b1e34732596b877e0f0c0a3814932d327ccadd8a58b2cf196c43059658b62180acb1c5bb0dad239646895bb11c9657639a8512a8ab515416a995cb2c35a9c289595f90f65f1acaed93f0891656ecad8a710e7229dacadc7330e6a29bacacc9292b7624f2cabc0ab2b3965561e083c32cd9654eca984ef09da2932ca9c93b09d22512ca7c155093965067928962add70efc1e186610cbe2794add8a1e9e6f5cfc33689e5143e053479b5455b28228a41e083bd2dd6236cc9f8a1928aa10b40508023002a0304abc8a2314361374a71c22b0a2a21543b79546a8ab08ac2d885cd132228cc39794e310a22214ca789312af25154511594f89da653aa71d58f2bae538aca8d57914455bae20f96eab29f08ac397945310a21e241e083c3312a4db4a1f819f14461aac26c589389f6288c50d863d31255baec9f8a1911b628a411580cb2dd613fc27d8a331446575c42a876f01d6236c0398962b29b136c28a56eb9262236c011801513220304055899111b600741de8015077e258c03f96eb233a01cc7c282c11f056506ca08962b2935f245175941b27e286451588db329228ccca699411451653603988dab293236c0398a2b327e286406599491451652e00e801500fd6526ca38a23045603ac3b788552662137450d594787820f0c35d84f909a1651627d9578b27f17ccc9f594394021ab4a728a22b283032c11580eb0ede21549988e052b1e136ca71ca232af224c237dc3d10df6538ac9fc3bf0782037c21f593d877a0f0cc9b593ba62211c48a15939877e0f042f3843eb26f4c24967846f264164d6149992eabab1cf49d2d5d5274a619aabcc1af2af164ce1f392beb2630efc1e085d30bae10fc51b592faa8e53bca95592d877e0f0c0a3814932551eae06f87aab25727acadd8a4482b719bc194944f02b55d5e41e9756b25308bcad45735845e5cd2c93c1a7297564961a8971e9cd305542528e68b03b004400781d303753a46748981cb2471c9c2649888b2431954352591fb2360cb2c8ec43b2f11646e2bd86791ce964661a994289bdf19846f7591784421384a1c550b8b26542aa1fc4ed044250fac8ac57b0cda39d2b81c5e72e05644e2cf85a10e4d))))) (q (q (q (ReplayFast.packedGroup 6 0x22fc1df83c30452286425395bb13e65e9c2c989708b0711042c185891276138451b94350627088418945898b9a65dc471838b2baa01422c1c38d09ba22fc59d873508821ad42838393077e0f0c2c19679126624f4add89292f7216d449285e10da1160e1c48946889f22fc1df83c332b6113c5288a6f14ca2cec26e8a5b2b7627d4289885310aa223c43d97b90b6a27549d48978889f656c3658393117e0ecc2278a49117a298c4b185050cfe28ecc9f8443139a23a42ec822b310654a4b72884f29fe160c2c488610d621acc9c4467f8cfe4ecc2eb89310b6a273406794a5134519fe2eb884f10ea5094c41894111d26594cbb444f87261ad4227850732b6505445f97450e111976226971a889f656c45f844f0cba110c33f85d70bb228dc4e18b3b09ba16d4bdc89e88cff656c45f83bf078619fc45d88df8cbe1984c9548bb8d6a141c1c988612b86213c49d97af328519fecad86b50a0e0e4c45f8b3b09ba144c42788610cc265842c796ea8cbb1ad42838393117e238c59d84dd11ca198432e8861109e657232ec5d70bb2237cc9f88cc889f069c35a8507072622fc1159883109e113c32f8e470cb9113ec41884f0a0e22fc1df83c3089e2914add89eb0cc2197643085d70bb24e8451b444fb106213c41e822b0a0e1b2c26e890b097a113c4ec88bb0cba198443085d70bb228e4c9f89ca8cbb620c42a887b109e08ac1d98a1110c2180cb54865d0b32162433f938931e254a42da89b693b3620c42d884f04560efc1e189d91422218432d84a302821e4c06480cb13f128462eb85d913f327a4c9f89b693b3620c429888f2e9a0e240284709b2be1c224b1c3bf0786197c33095c8928f511c02848f1a15242ec23790ce917f29c428289f9109e22fccad8a7712c627644a388610cb60efc1e188f0928f251c5338a7114a61374917894714ce1ad450886ad06fe29ea4ecc391072e16d44ec49f994e2294c4a38a6709ba22fccad8512928f27e4ca2894693f3294c538994714f60f0c1e094e514221abc1c988bf14ee258ccad8505077e509442788610cb623c6c008a18917f29c452988bf07660f041e185f711e25394ca38a1114f61cbc4fc84fb128e0884a1281a1109e556ca4587e12a320ad42ef49f994e223c4ca38a7b14a613a42a185310cb20f0c1e083bf09a22974c9e48f18882290447885b513b217841cb8a67223a29ec3568a710e5e27e452984dd0a8614c432c993d0a0a0efc1e185133002659c42748f1a23a29ec53893a5088e23c288ec9f914e2294c53384dd088229041de83c10b9a10b422380a129c623c24fcca6713f229c452984dd071248ba52ec715300127e65388a5314ce13742208a410a8614c432c8a7b0a021ab422388f113f2381452e8853109e113441b883d097a07bc1e8848293f30efc1e195bb13f21ab45388a5309ba23c4702884f107a447425e81a70702284288eca711c0a213c1ca86ad0e5e07842208a4114e2141452983bd077e0f041e187b9223a11cc23892c5258610c4430865b3001447652987b9088229045388505077a0efc1e083c33292600432d886108624474237912eb2930ef41df912d08de446a807d005201e0f8c81657a18b260cecbd04433877e0f041e187150e2e10caca1c38b00a1244639a8910920717642eb8903327e24222b9c3bf0786197c2b95529845654a2ca0c3c107862184af386ad2865645e1159418a74b1cbc9d258d98bb25f22bb3c5e12ecd5cde19b95eea753164c9d4973713e9624e16c8050af83068c7b34f59ae8a5314a0a858d1eb15d4e1c38050867b29c4ba2891532d60efc1e1844711da12bc11180712b76170c19e89f2ae8b0efc1e1865f0cc265a2b76c5090a0e295a9edc3432dc537fe06580c927b527a61df83c313d256ec51c48e5877e0f0c47246898e6a0efc1e186891bfe15ce3308572936f0efc1e189b72b76272ab75c3bf078625acadd895aacf30efc1e1865f0cc26562ae4ca572b7627baabec73d0e6229d2aa7c209032d552e39895dea98b0e441cb85b513a152661e894e8a867298ca728a0ca82b175c2ec93db947e64fc4e853a1b27e271a917d43500a144a60d19916a247466c91782b1214143d639883a4a1e31ab439886d4853f022c158859d053d3f2e1d580509ecf02acaa54f37928a53144764ea185ae01fa700c20f0e4d28ce01f855f14652d8615b909894673d8c7b348ad866250a451488ac945f18441724a2b8abe5bb2514c66f0651288e2da89c68f9f00d43e744598a12141c22c40e582ea08740724a1f8cfa0d2250dc23d0ab21664ae482568c63157c3184a19932203f4ca58990940300c42ac8da504a52796397948a937f25ac1e8896693230ef41df900c92fb157c12949638bb2175c520993f13b124c6be097ae920f12d4b1148db8aea59e245ac3a105c91ee61de83c30ec343d496a914108e24c3a2b9c9fd2b76297a25dc98112ae25e445a8952862716d400e802306260c5607081bd328e01441cc8027003a008c1de8015077e01fc80684b1094e08dc403837f03750c4e02885b505b20c4c4ea89d90bae5f22189c515109e207ca7483d1062a0c4c2c8858d12f90c561df83c314ee296cadd89f51bde25e2189c5e12d5d01460288a330626651c51143138b6a26fc25d8a19019e17845148313126208842828315072e0efc1e181a309c2) (ReplayFast.packedGroup 6 0x22fc08183f309d26574429888f004e09dc4f086612eaa0cec4ae4277917e040c1f984e932ba214c44788570e6a098428583c10786539413b83950cc25d5419b833b0b6a10c443286ad12d910c62f0895684ef0f0c1e094e5117e040c1f984e932ba214444282990e6a09dc4f743f3853222fc08183c30782009c50a94e514d61374cae8853111e1a241df83f313fa56ec21843f38676260214cc8bf020618f41e183bf0532111c47a84312b760fcc4fe443184c2040c2a185310cb20ef41df83c314be129c1e88f6a87e715ccbd08980853322fc08183c30782009c50a94e514d61374cae885510f6098453c85d72f8d098608188bf04c218f452183f314e9098601388bf07820f0c1308299141a5314ba28a75088253943958a6f14c650542c685070d5a4d4a14cc26105320fcec9f88bf13ba110c22088f514f20cf62c696e4853322fc39a8261327e040c1e083c309d265744298855111e21ec14c8441067a53944b198eb14c90cf601388bf141e61944dd4299917e040c274995d10a2221439a82778d5a1b52130c103004e22fc1e083c31486280c51f94e509d2657451d8853109e20dc447883d04c227a432f844d090a07bca3142618cc25d5419d89668207009c45f83c10786160c5028a5529ca1cac52485070d5a0a640818a3704c22932081c027140a040c1e183c1004e2814a728a490a0e22fc52a872b149a137ccae884f0d5a160c14c886110a21e2441e85430a6219640de939b0a0209da14cc391072e288a13bc3c30782009c50294e514920fcc26f88b9117e0ecc1de83bf0bba10c495f92ef0c7618e442e94370ff64d9a0fec3bf0786281cadd89e082eb009c1c1898c82070e0449d402782ea009c45f8103128a24ec31e99530e561abc0fe97b50daa079c99c41fd804e22fc081894512760a642da8925052624820bac10303fa55e40ba8a4d14c6138c13b417583fa55e408188bf067a292426f817513d65ee4ba9433d917e040c39586af0c7a13a4a3441fd89b622fc081872b0d5e0e4c27d8175067a160c52689eb0a0a07f219ec4db09f622fc081827709b61abc31e872b28d10a66357822d2f6909de08188bf0c7a1cac35785430a62113c32c83bd077e0f0cba28a630a0e069c13b84bd29760a645378441147e10cc2188f6b25860cf42388139225910ce39586af0726218444e9732853318f43958f5884ef18f439586af2ead07f61308a372b321fd443285e103fa271a0bac8bf02061cac3578393077e0f0cadd96ed02ea160c5268261146e566443285e1138e50d42da4261b27e110c22089c711c62944c4185d927a505d61df83c32b765bb445f81030e561abc2a18531089e19641c983c10c7a05d452c974514c620fc226881125ee4b8c4328431282a28fc2208a6e82eb040c45f863d077e0f0cadd830f0e561abc0ba8a57034e267cbda86d5045a22742da87e12a0e26da0bad6ed020622fc59d865f0c7a1cac35797b50daa08ac116889d11d216d4af38443139a178451d4103804e113c45f83bf078629544a581032b76297c53a8b3b328a29aa081c44f13fa009c4a58103117e15cc1c981752af229d426d85050e6a09845218513109e216c43087f70bc207f44ee4261889e009c4a583c10786597c21984a7143105d62278a75089e29ac0d389fd004e252c08188bf14aa1374cae884f10b61f841b381750fee07f62da833704d905d64ee82931365040e1e083c30d561ad4b2f8a6a804f150c298844f0cb222fc00e83bd0a720f0c0d0802714aa040c53a87350442514c428878902ea16d44ee81fd13fa09dc0e1811d23fe096c4c041fd804e113c45f8a55020629d4110873528a621443c483bf078656ec0d085430a6219640e1811d094e1ee20bac8bf089e009c53a82210e6a2954081945310b61fdc13683411301040e2758a74804f06f4ca98027020608845264103820660e40138a370b0622fc3958175138e16d40fe85d70bb61774c73802714a216d445c88bf0e561abc0d083b311521b549b186d70c72217c16b886b11c63d9c2e041fd8e561abc0d0839311565d643c887f70fd218ec0e294432dc61f3caee41758d5e0e4c2f0886510ae514c526410382ea009c2c188bf0e561abc0d08393076664fc2218441138e238c528821d019217640fe81f711565d643c887c70fd218ec0e2944327920afcaee8089006a040c14c82612bc507f65aa8a4c82eb009c2c188bf0e561abc0d08393133605d44e3993f0b6a28dc9ed8f670a161fb4471886101aa64c416b8a5082eb64b410d81a12b9e1f9c3c781fd312a28dc22188e2804f22fc39586af037a150c298844f0cb20d8c01380150c7a1b5444e87e12bba0b9c0ba813f071e0eac18641758a8614c42278659117e05d439586af0c7a1b5445487f70b120cc41ac96e300a1162631e872b0d5e1b5444e87e12bba0b9c186447f868225c20bac5430a62113c32c81a10d5e22fc395863d312e1b54453878f114620c408e94d308fe05d4a22821d0b6a01441ac8589030e28622c4c039077e1624b0f96408b13512cc0d444fb28e113a2c1c8bf077e0f0c46f444f917e113c2c18a6313461cd42208a3b0b12111c4744589aba6213c42d93b30fee619c2da97cb1399160e2278363004e00740118441088e160c2da805101c20e641c58a190376129c2588237100d160e2c1844711da)) (q (ReplayFast.packedGroup 6 0xaac2988103077a0e242e880fb01fa3c5c23f844c8957030c48194a100a20e1c1c488f712360884cb744338fee5e62218c0fd05c90fce8c992af0566489a1e8d96b020623b46ff8071044654da1d9c3e724f9097e84e83e32125030e218825f01860fcc1e884330766528447643b3888a0b5c1d984bd04b612aa25ed4a113a112aea5089d10206009c1df83c3147e3b543e187830fae574452c98fd0cda128c48a8141044a05ca219c0510b6a007429c8275077a00541df82d911a201fc466825b1f923f441f18fc68863097c061801d07a214e413a802711de10cc218805106be03f4c0d443387a227d41f98917097a051c2198051095629ba219c35b004d0f061af82e484bf038c1f9801d07a2005403f825f0b123f2c1d9d4a113e5097e00a801d01c601fc4c880c307e60f4429c8275004e0ef41df84330d3640541d9825f20223f2413e8fb487670ef48038fc704fa3eca12fc3f3018600741e8853904ea0f0c1f18fd1204208fc12f846f076640cc3088a5087670f0c810846f0c320f0480b855b004e19f41d9952688670fcc00a801d01c601fc2c440c387e600741e8801512f2256c21988c700fe009c06188fb12e25284028835f0b11030e08181472b26088c3c2876f01d64e64061993912cd10ce16b8957086623ec0a3810312e25becc494433888a259c2f08027078663f4b95896a87e70f4401383c3086663f42b9897912b625ac4b883f3088a0b5c4b38e1312ad0fce1f988c68ae701ac00e83d10a7209d41de83bf0b8209ec8ce44338866111c2b945c1ae523ac41f391f48ae7245c03a8978886710cc2e088fa87a3009c1a883d0886701d403888c687a310cc1e884bd92f2245c081801d077a00541df808100ea160a1e8c4330ae6009c1e88175289664fca0383bf078656ec25e858900ea170603988c087a3501c1df83c32b76040c2a185310a7e14e41089939097a170448788c1121201cc1e845c180ea162608183bd077e160e2408fee897b501c08183bf11f6231c4df84bc8ae710cc2b983bf088a040c00e801511fe5d844a98995010201d41e84573877e0f0cadd8433002a007404083bf088a040c011853f077a0b5c155944b303626fc8ce80fb24420ac484944bd80e23fc2255c1032df50f461e88ff089033fc41f18ffa88ff040c1df844f87ca0fa4949444dafae3ff2219c44f004e61ec1ab940d0866040c1de83c3089a0c04ae5444f804e0bfca06444d820657bc52644338b6a512a218d4a114dd0abe333865c8207040c2188915089a10c42278433055e0cc4013801d002a25c4abe833313e661ec0a9944b05ae01fc47697a900e63cda227c5430a6214fc29c89a68867150c298853f0a7210cc21889a6886710cc226843114e9113621882af0662009c4b8833313e619bc18a44338a6214fc36585d108620abc39883910206009c1df83c312e2245453798fd0b2250542dd8a59262e17fc7b992f110ea1204ca04431a9420aba19ec43f08910c4e27696ae855f16d40818331003a0054a25831301020aba189c01d002a4dd401385b5289661ec1e198fd06260cc4c0d895712d6256c709896708860b7a189c0510b6a007400a82d900fe512c19e8313118d0cf600a802700a20b6400e807f0b6a512c1e1833d31fa61ec189896b12e2256c1f9c6fb0882259a19ec5b500a2512c00a833105b2007403f8103055f606c47d4103820617dc21883f3044e5c1442a887b067a0cc400e8539055e09d42da80510712606c25d4431867a26440b183bf078610c2081c33d1322058c1df83c3020610c6add84a88207040c15780508207040c16c89f5067225e21f9c9f3067225c219ec0fd02050c5639f97bc855f0cd419f895a8533032ca7841038046040c29f8299055e007400a816300fa0ef41df831512ba231c4ab895300e20a4c7ed8fd907c63f8218ac2992896007400a816300fa0c4e198981a8533007400a816300fa040cc9f85b507420cd419f93ed2dd6231c1e8807115fe25e4011853f077e0ab44a98fdb1f6a0acc308901284ef3e14b3b42618fb61e720fec3e9246d040e0818335067e256c19883bf078656ec01382f31452058c00a9699095226420bac66f0659040e1bd8050804f05d413b82610886040cca38027117e2814506892d1412280c275891110a6213c41b888f103e0c4c0fe8447141d07f60138a0d117e1cd42eb974d25ce07f20bac17504ef0e34081417582ea040c4a28027125a24ecca3894109ba0dfc9174175820605d4224993f070609da0bac29902061104ca3801d004605d42da831482eb136c0818175117e1cdca1a88ed2f82298a14cc10300460ef400a83c105321734060842c85331124c9f826104ef009c45f8a0d141e235419e89ba84c30e0c081c27714ea09dc081802707820f0c13084e32865098608188bf0c7a1cac13b82610a16009c1e083c3141a5314ba294e514c61ab436a88a3113a223cca097550bc2274423f85b484ef0fcc13b85b52416040a13bc8bf04ee10c414c83410742009ca25895d05e622b2218c29902065d8c1f94299917e040c1f984e932ba21444428853111e0a6439a843308625d52219c051077e0f0c13b95bb117e040c1f984e932ba21444428853111e0a6439a85430a62196401383bd08621a1ca25843305160a047ea9211095647fa219c37b12b910c637f86d484ef) (q (ReplayFast.packedGroup 6 0x8844f248e388d228ca470c6612f41237e602957291ab1cccc2b48d1844e6212466c22d31e1232e2a98ea4918f032cabd483f907e5eea2d3c2c50b4d231601f897c91831cf4bd748bf8c5e5aea1b5c11506d522f635d97309177156cc1447638abe1d8a1a9c35331f122e62a998ac80f3054403c48b7845a388a45ac73d306922b604995909157005415d80e9289922a601a9242914f0884a1c48a38e5e556a0a1c2430285227610d94ac8b4f169c9be4865868653aa42cc6272a0920fe1429818906b1cdcba048118aae16fa3f4d43511ad146611085188faf138442c47cf81f603023e3c7cf09da1f1a3e7c93f09be250a3e3c4e714c10b6601c960a85af0924122991882e724ac05588d282d70aec9b940e982e603a4512838902e603a4512816b05b228f416988eb0196269416a8a6d0bae29cc9dd8387128503a60b582d902e628f400d824500261f3c16b88eb12de032c11487c7014203a43b7807f0fe6606c19883a28f8f1f5c0b9824502d61f3c16b896f0f8e006c123801300fe1d7a3ebc173048a05ac3e782d712de184400d801300fe5d1a3e7c7c702d60b640b98a3d0492091453685d7116a03f407d896f0f9e089448987d7025e0cc4199942913e11f5e0b9896f048a091c3af47cf82d60b640b98a3d0bae1f1c12282470ebe52123e3c9a502e71f1c0b5817301aa3d142e982d305ae1f3c4d5898f0e72567c3f9887b2b5d1f3e3e3816b02e603547a28245048e03ec07e82d70a6615043af9747216a17423e3c16b02e60b4ca50895e82e705cc462822b0f9e527c4af417382d60b64124801b048a004c3e387d700f6606c19895ef11ae285c482822b00de4e643b6878302e6051c0a489e327ca28723ebc7d7048a61bc1ae981a8fcf5f84bf647d78f8e092412287d712be25ecaf7960706620cdc47c942912b11f5e3e3816b05b20914c37981b066257bc46b8a17145a0a66115873500e60a623e7c94f02d60b5446289750fae1f3a3edc1552aa51f1e3e3816a8faf0e2c48e949709d625a23e7c94f12fe55fc4b447c785aa0b6422447b989d223823cac73130cd1e4606595de8f1f13ac4704787a3e24adc13e91988e1347ac13e92ac8db31c2453086d912851c26384893f09ba24da384c4e109d6291a36cc4e514951b462eb85910d13089419f80268cff1644013465d848e09da2e1d55111250ca67328f831f010b6606f85f31e890a5e41a88ae82d7273c14b816b293e26f214bc16b137a08b44e74295845a52120b5c98312aa0a544808297136a19fc012824706720eac1c3816b0e125d2c891416b852e26d414a890106720b641c389230712276c0a3837b1372091418589c5024613bc877827b02d50b661c38923052a240433f919b06161b4486e42978756092412293e5139228a4194865b0d120a5448089d7029219fc1bd89b90d5e1cac14b89d305b21e444c142d98cfe228c44798ea852f0a54480867f05b2232c4aa822300de0d142e142958492091414a991913690a5633f837b137200841228013052e0d7c1c4838713b6248c4c186af03421e54aee95190f72232c06080ab0f0e1e3c453879113a6255414a831120960acc32e86d88f730dec4dc838913b60a5c1af838712461e54aee89830a6600842a08245048e0b644aa89d30ba216ec7e993d7245a0c442c892148f2b0dec4dc8387124606841c489db0d5e260c33f87e70fc21e3c44e878711960b644e987918e5a16ec3694787815651ec4e74297875625544eb867f0a82091c19d829513a6163c8cb922b257221c495b82b313050a561bd89b9116e09240108245048e004c16c898311960e1c49180c10156419483a908320a20a5c14a82eb05d20934125825c8da3048c4e2467f8cfe0e1c491467f8cfe1a261c489da8cff06f433f86890da11c26124830c8da318dc12498d506b60c32344c67f06f626e40d0863704920d7c4e284ef061a260c08e86890f121e3c45386b513a60b6446586d11392177625285dc8da30874122987b136a06841c98509029a1e54065844113811ad639699628d1338c44e7467f93ae18f44e2416b843605aca2141038372040a32ec4ef138918ee2f682d08bff1cdcaef45dd8cda56040aa823705b20d7cc3f93ae8b8308849c345b58e6a02ca2c4c4892979160e141828922b115ce16082dc8a871a4434b87268a7f56ac07b936b00b2015c9af4539a97a14c6c8d94ca8a3b11dc23892a2897b1c74387869e897719ac2c044ab808a01fa23fc7312d360e921e1c8c300e624721dfc5750a390ef627284ef09d635d2189c221043e087456741038492091c36383788187313c5c38c332e1e3152028c4b11e99009e39d96aa803b0c0435040158a6214e400e80150a8614fc4d340239b2a606a00ec015018600744c285d9294201441c3838912a624844d9859106250076a5085b4802b0f0c01394a100a20d6c01183c3044e030cb82885510f652842da944b00a200542fb915d071212ea00ac02302c6040c00e83bd002a0efc23f80810b0511fe7e594a107850f4611287871d5d0f0e0118163002a007404080c30206009c1de83bf233a25c4a0a83d100ea164407d8ffb1f220d6c15b812f00a1008e01189151432030c0818027077a0f0c4b88a4d0b220d7494392a508fe11c47fd81872229008e25594a10b6a014406185f7004e0b7c1af80230a7e) (ReplayFast.packedGroup 6 0x23ae4698dca91bb234c6e5867d037a2372230c50f0a1a04042308dd091cf185430c861b27fa3aca46ecf611c9e3ad423c855d0076041430d8efc91af105c17c838711a606f47b08e1b1c9e3ad423c803b020a04b43ba87c906c20c3c2c3441789b6083c10388d303ca06f47b08e1b08f2143c286830d1c9e5a2c2ae803b1e822dcc9b286190d9e1dd43bc8f5d104e1ffc20b84291bea0f2477748d3823a077c182813906161c4438f80090d4250046f548c989d2137465948c395ae13a457247e98e5e53f23f1c30731d9183e333971a8c13183c30447c7a1aa0ac492847b98a1a42d4329873f0d761bd4393878d8b96173c48e42dd870e0b723b5c0412ab91d7632a864d01011bde0ed80848db30af43809506878702acacd43858d765a5a0d1c2b523a9040e0d184410205071639c8604834762e407441038eba1bdc1c283c30206068ca50892e834708ac07481a30f7202aca90876f10aa1fccac7959f146227fc35e9776834713843c69435131d040e07489a51416250c0558103043a5484530876b03461e2436c81c487871d7437b838501d20f0c4d28a0b128602ac081837f043a54845308a730ed6068c3e3878f8f1262521e1c38501d21d7406486f704561e3c495810306fe24fc4a48e0510aa1dbc1e180ea8f1f08ac074878f0f7202aca90876f10aa563c3f1838914251f8e081837f14d11ee64c5810313411e3e3c6837b13151e3611580e901561e34a90475d8dee0e1446188eb11a6040c47384e106f61fa237bc75d070a03a446188dd11d6232411081a1052654ac3e287c110ae1f8ca8386f70f1e514a3aec38501d21d7451e89a512860a4c10e80ab2a5653bca90475d870a255c3ae80138026253a3aec22b01d20a4cc97952b01561f143b883c327310e161c380e90eba237447588d72b3e50d43fa88252a5a0fc41c287b911e50e16074838509fa234c464949b11cd1d76074875d126652845398a3d070a282c4d2829329ae54ac1f887c109fa1f8cad18a60926703a450b8a31070a27fc4c7829329ae54ac1f887c109fa1f8cad18a208ebb25644ad89332b3e50d43fa87ed09d2137c41293b3146a03a4a9694e92a563b54b11881d0eba004c46d495b802625ba4acc0e912b2289451e873130ce1fb49d9989112dd2566a50893292af004c4b2494189f606bc4a0495580ca3b324a9c4e726d9252e0d481e4928f02742d682aa928b110417249418462501249ed435186924ee06e8028926f0d3caaa49338026257a498c737106a0cdc330962e925b1c7438786a0925351c4be349278aee61d2157c735044e01d4a854297852e0aba00ac0153205249600a990681db00540764923802a638a490c01531691afe00a86be836700540d941a9802a06a248ec015311d246e00a950892270054c4e490f802a5f8a481c015286123f600a97b691eb0054bb248cf802a3a9a432c01527cd1ade00a95608cbb0054a15464f802a4efa317c0152769152600a86b685b700549a04249802a4cfa0b9c015268500a600a8028810300542a440238c5e130c233401b8d9e147a009c081004603a415d801b048a004c0b9824905b623241d58865135e193c47e807b06721972432c0230492232407482bb05b60dec4c5838913621abc06482df02e60204330872b2c3611044c9464f8046092446480e905760b6c1c3891f043a0dec4c581a1071226c406483af07560ec40b9839705ae2674284814d0eb2213cac789a485af19b473484a506161a8a124c24900460e244d8808101d20e1c48f89a505ae1f1476a844313250b5e42b958e849303a415d8eb682e7008c1228987010203a415d801b00260b5c0b98249135e0d14327844705b6232403d83ab0cbb01bc7e2464f804626bc04080e9057609144d582dd0b1e0eac8f742d78a8a14cc2a0853b130e05ccba1408181d2096c011824501020b5cc0d4249849209141a88a288103006c009808102e6261a222d11504fa437216bc023048a0924074825b130e4f944ce817311fa052419883ab06a2263c4d7822510ca197c141979282e70924122834f2851008e0b980fb01d20aec32783ab05ba05cc0118245048e197416b825b122209141238915121d0b5e1a7835d066203a416b89f713c61cdc1d287ed276654ac22289e68c9f193c0b942d781d20a4c4ef89130702040c1bd892713da240c4f14173804603a415d8021048e004c16d837b07560e1c16b80c102e6096c46789df124e0a4c055904d04f241d20b9c021002603a415d82db070e03041d5837b048a091c47a914f20960a4c0b9491585660adc831464f8cba03f43274911a09624548af465d81d20aec32e83ab2be9197607482bb1c6a03f4122981a8c9f03ec1228fd31222091c32e864f04fe245e8258915856a453a489c9df070627ea488c245048e3f4c159891104f60a14c094911848a091c7eb82791f85243e12282471213476c1589070920b5fa4c048fac804703a415d802307560b6c07d802301d20aec1d582dd048a091c482875f0c225d1a482c0e905760eacaf84903843e139c5a482b52a1d240611295328047091400d8013004523fe14091728c9f091c32748fb8e2a0de247cc5932bf123de9f2836091eb091412388f5050e09e483782b123b123d6122824711da0ac4477d1d704fa48aa476d06504fa4272474c20d1c01228e11088a291cb)))) (q (q (ReplayFast.packedGroup 6 0xe761ce81530431034606c80d1089125c6ada83e72df925be11380752b6125b639a822b00e6542a4b5c133027622aa4b4c23501aa08624b3c34f2f51259624984c3098a109400097ea92c7157cb7f495f91560b424aec2c1128d256e031805f043125660e582188d4719b425286a292af255c4ac913908ea447a4acc46908d6449a4abd133228d255604c8218929f19bcb8c49498b1e0d1434548398d5e20e24a1c0cb0bae54e249fd7e51f7109462ac8250800300044aa4933800255723b5c0010ed5249e00089268c130004304453f800214fa2a1c0010a85026e000809a925f0004c89492b8002648a48dc001311124660009928802b000400a48f380025982475c0012f05199600086648be300042f84671800219c2473c00112352376000972e91af0004c4c46238002188a469c00130ed22ce000947c910f0004b9f47a980024da2393c0012cc518b6000862c8e3f0004ad441138002044a35bc0010d6d1c4600095408c9f00049e242cf80020b3a2b5c00126bd144600093fa8a1f000448c450d8002193a25cc001273d042e000810a884b00043934219800208621ddc22f1e3a065a10ad625081652ba107d181062245620d3c00112aa0f72093c001048a1b6c37285cb27f60202004c037006a4372000c20f034e144428780012d0e0024388871f1b96049c01e83e3095250bc0b181910d425a447888471020e592c443420f834e5a7c00041a780120f14288850f00025a1c7898d8d024d06160b1946c801322cc71e88e71bba002478481a7030a14442ae820f0892103420f85f71dde3c149bc82b727264e12107c0fd0001081eb0e8f7482cb4de401b961c801322cc00488e71bb900264598ef71166081c004803502c9081e045808909710596b4888b31de6041c0008e591dd6059402a87a91d8a049c11f83bb0e9a1e6c45c8e3c8003081c0008331041e502c08e88ea840f069c0c28421040e22cc08e8e9500123772103c001066208541038193041f143c25488d6800300041078e3d024e109472183e71b25083e0008e951b25000646e8e9511ae083c2b588e711ba234c0d38185000210646ee4001834e061400084191e0900060189379056e1e8c9e787650a1a06f400080b5000e01c4092450d834e061420c81a7030a1434b6293790f3e21ac2ac963f29723a7c2cc96cb1ddd23760d3818511ba10646d148dd91d6239c6c4820f11ba2da440187a526f228acb1d8dc3056236641d581271cc218442b948eb91ce00246c448e7834e10840c248dd88f611c46e396911b61235e6da81a7030a049c1f484191ded0bc631082f0884f0eac1b042178bae5aba107c217042a081c1078427023a064cb5f8ed0884f36740d38185024e00246ec842707d23b12469c1a7083e0612212c50f0a223a8c29584249167069c20c8184910f15447444525900a209c292475b87160b9238cc2c105bd180e26f8b8a8a8f0e241704457b142001c22b45038aba603a25cceef2d963a7a25bca9b152a137c54b44618b1a16445c844558aa200f41e44295a6ce00f4b2541a7896e0a540d387a902ca049c2308454834f0a540b281270972069c76281272c92049c0d38ec51cb20f8c76444b98502115225bc29502ca049c22a827d1c9d0f86515855f29ea5bfa1aac34119e9069e14a8217042a081c10783e1096e12e40ca81a71b6a386c0b483071da1069e1aa81a72d6d11561aa81a70a1a115225cd5f3052912de76f829488c3096473082831b2511565c38c4f09c231321f0cd8505290d5614a83e106aa11b46cb43e186aa11a423682950616382a1aac2952d220d5477984770616385a1aac2952d2215941aa8e8f1c2d0d561f082958e221c6426d83550dea103c14a4355834e0d5423096c686ab14341de835509ba138c5f243558a1a0ef45ef84e917b10a5614a84b706aa5a4c22a84790a8d1156715847708a912de235846908ab106c78443559ea211d420d8ef2852b16c40d3850d0a221184b6385cd08aa1d6c5e78bc7179a2f4425b84b90bae0a54b28837f176e0e4c2888bc70bae2f3c39c850f17960854281871f0c0654ec43a865f0cce1f845e98bb106ca0d54ab3475b834e1184b6385cd0b621434288875b09c2088469e98711aa91d6e2d881a708c25b1c2e68d5b0a2234fc2eb838929b2348222ac1a708c21154b634461834e143423095b9179d11862868e2688ab3cfc22a81a708c22f3a22ac45508c3108c6f281c1001111562e685b1034e14342888bd1178e108c20d8de51dde22ec01c88030ece105c057875b06fe5284b2844178bae1ce4a9e9494834f234c20b969108c2069c22a8e1a834f081c1c3838d09b6083c46981e5017a143444381a71aa6347c9d288c2910f0e1c1c687799abe528469341a7882e0854103846131de0c1c38f830106560e041c384db041e234c0f280bd0a1e140c28884df15b234846858d3f1a9e33cc5b1822307221cc4c3381a701960534b21446191a6105c1809691060e0e340de850f024e372c0b284610ef2154c13e964f30b91de610a871f0656143471b8e4b1c7211b41888cf719e2137c6794417882e1c44287871f0952129c1ae86a08a8f38ac23584751c2e5b04705441791a6105c2a38e1a882f105c17c88dd11ae23ac7b081bd02c6000c9e788870ef21ffc26d820f040e234c0f288e726ce22cc77b84291eb9) (q (ReplayFast.packedGroup 6 0x3c16591807517e53bf62718cae9def06cc269412d88da04b2779d5c7170d0b6e104809f05b53bbe2b086589dd715847514ed1987e0ce46764ecd9ff23b269588289232924060a38900986f537461b4ec587b2370c336892f0eb93ade58c8c39066a307259fcb3504b62cfa75ac10b027d3ace35081911ce53ac627584e917253abe61c8c6118522e34753c7372fa1316e6348b1f187e315462d8ea586864b82751c6230cb13a7e338989b01013a5601f90509d1300f481b46758cea1602741d1e5231609f49434e6585020a1c8aa4e6184f2485a72cc8ed20a1393e90f90910562462a725cb9117020cdc5c14e43820a580271ed0ff249e11e49234bdf89ba2f7a484c90922bd38e615982b720fd38deaf986a09c6b0b6c12483609c6306c41c74e2b8a5614dc32c4e27813226ccb3a4b8b9716243a711c5011c370e3c17c8a6c9c2f131c28043bfa512424415a921e876f0edc1df4e0b8b5610926fecdfd16a109b613696350b69381684d82b7232938067c38fb1056e3ff26ffc2b7251136c63a2869f0e4236c26fac099005137ae15b91c49bcb0a2c142924d1bbb417415a91729bb30a9c4f288ea9ba342f48de82b12479372e6318dc7a94230fa4dbc001136e08626e1c9bd2466234a6d8c7450d3e62fc6d84db5947a07f415a89d49b631c544694da380ce0f6479095d89b3b4f940338f4c9387270c6ce93e1056e24fa6cecfb9056e3e326ccd1c505163ee26cbd0292caa4c8a6c9c209094613342324d8d984630fc19b8c689b1348b46c482b52fb9362682882b320e936169578b612325349e0aa867a87372994693839b124e349c1b781a69a5f46744ea82b714790cbe0af867905e60cba233c48908cd349e15482a70a6a5dc268fc223152d342e46e86809a075de434046738ce6537a67ac1a1114d33ce04c9620852b11ec14a4cf1a7d21362659c01f054d2fa62d7808097b70814109819286f30de41c74bcd81320ab25c5c04703312dce399868c96ab1cd43958d7c9693156c2af981123a923d609d88f4967705a40944aff85e60e3a56bcbe909da137c5ed4acb8d760e3a54dd90b26ed2a661cd84250d8312e43604a958e42084c2504a6f8e2a29ba4f0c9e111d529ee48e869e94f326cc9d54a7786e6131cc0e437985f20de253ad2e9264529ce377856114e324bc2e84a658b562992537c5af0ce529b6363969494d7024c1be82a68ed70104b23876a94d3173c2e586728a83150429985d093cb005c4f24a67a6ee52f2532c3710551298e46b93f094c3431452fc6832191253e3a3894e94bb1d1ca274a5b80020f7a52cc95b04dd295e11881e4940b1b8c5024a55ae12117a1b6c71506da0caa529c05f04e9294685a838e947b28f47c583e92f8529360e9842c94970f7c8064a49a0524b4c1f49322948f19bc1a88314948b1cfc4434a4394fe0cd45504a41866a308a51fc51104e928b65169052947b428c85583e71f1128ee18f8424947311dc23d924a946f11dc23d91ce946b11dc4ab4a3392ae11eca0b46c18d820202518d52f0cea02024a9c72b12a528b682a83e320b9289625892330951288e36b958d1a0528862718d2a943b5e7c7c64a1989ba13a469748c39186137426f8ade942f089c5414a15924a24b2509c2ad0d3314d434c49c3938640a2508d3e11f19283e0558be6941b123c2534a0b88e211ec8604a0991ae281e08993f0940b1bb42124a0380ce40324ffc9ff08ee11e494549ffa50a11ec95a49fd88ea444a4fdc47b08f24b3a4fcc92707b927de4fb91251f4a0f9489549f793ee0fa41f18f9c93ef3e6c1f3911a8ce719dc339808093eb0aec074839f05420dbc124821893e70ab44f8c53d05ed16a62d4842493df5164b3549ed8eba0c3234cc53d0cf51a4e3498699084927ae8c5919707c646324f4d1c523420f8c8d549e79f7247141f491a093cb007c0b049e386de0264b5e49e186de08624efc6e10dd610924eec6950d3a10924edc48f084927661cf824912d1275e101821112d6064a24cc06509312756b7492c120120f8c80941fda46227540fe8fda93ab0f8c1f28fe093a712241ed49d1923a1a824e7c179030608624e6d0c52ef6429a4e5d843213915262c0854893932a645658ae711462bba4e3c091018127162be996c937326e42e849c382d244fa4e0d2bb256611e488b49bf8d0649124dec7150e161a824ddc22f100d26e648e850c936f12441ed49b5831605ec10c49b382fa063410c49b183520862410c7350cbe20824d7c0f901de08624d5c9ab20be153482e49ab8aa6156486849a78416084408d49a58a921bd24d1c5d7291d2686124938090471784411499f956e2ad419b8abe933b5b5c186499b93261e8a4cac6bf09a118d638b863510c9264e01a93cf0eca5612127ce83049d264695181c1212d263e2ae93cc931b2fbc5fa8bf91c262fb200dd3930035059615b816493170adc2cc8e52839316640e4497d92fa262c85b82b12471262e15982b720f1261e2d48408930b1334474437786ee0ab23bad7bf074d149635f84d6825b041c0e080350a4a1dd409645298116059222bc5550b320ee425a861910be14a440b875708ad260e0d98407013d26068289195038243724bfc40709a525f682a91b1056a45a24bcd17120b60ad48e641b5a4ae041488941b1836a06c401444998932555a4bac20329d9) (ReplayFast.packedGroup 6 0x17cc2f844cd91ba109426681ba8223111c081811127025a0c35299210cd619b43378653123a4df4718934916c21724006800f20f60f7c20c93731d6e2cf4520978b143a13a415b931ea70310749bec1112d0619b4335934320194dce16a931c94cf299c38d536d850209fc813520d851609fc906536b87d24b4a9b4cff727224ab29afc4472ca611041ee4111822237949af92ef8c2241ea718ce311b33366414392eea6bf04447dcc41d140711045014111888e04449a9858316c237f430894a1187a2c4c55287351f714d4e77d874905aa1844305907b14ca0ebc1bd842511d63f4624c8a1d2f160adc6cb4111883a04422f8c0df05a104460888edb0bd2184c5b0889f201a5bc47e882d1268615ec45685f0a68711041ec4111883a111c3a483872ca6040c77d860b08820dec1c4900d07ba0f6c29585372de24d0c75181109fa35bc410893b70cee0cb26f2c2c11db60dec1548fd1054d2bce6f28d8894ff2c6453f8af3163e655c58a5343808e03bc09a80bb00514d061609582a67f1094493867a92b7005c0dd895aa2eb261438849af801a62f2088c30d1e920bdc008801f022226bc0604d039a061d1c3164719888603fc0d341a3a0c2068c8ba432581f61c62165c3b1075e29946e7976d0596109419289e09a071d1c1d7888701f3045417b400183760002077c0471a0604fc07780f902154ce61608d888c930b943248edaa63b0dec15353178dde58a2324c0f105a1190e18586a48a4319242908642a5ef3de404f52f185aa5a32977c285204d4ba616882dea5cf0b14bc252e597ee2df4c4f8bf49bcb379413b52e38e365b34c3c52e189ce2b8a966c74705c9126e9b0871b093612742be96cca59319b4b4152c5888e4b06b8e8ff696c33fdc8c992ad07d2184494192af083a2d821d4c7f707514afe2dd860082bb3cec137968d04e20574c4d52a58b223fea949c5d929fd491e3a39246a4af3fe43678ffc9f7301c4a798fb9056e40a2611cc1f0b76308a923c74505c94916b288bdf077a2efa5efc3bd09d22f7a6f5d0c51bd64c8a895c53d2255490e96b9639239548f6ae08c60a46348c41ef4d138e5e557a688d41f3009343e2e682e48a9339dc2a447ef9a6a16ec64746b58fde22143f687e1247a344c35a8d1129a235c235ac5bb0d6a343a689cd1329a235d291eccaf29a2320a91cc55d265d48de81e8256a4634cec4934df59bea08620eec1dd03a60862917c4d708c91c4e39087130d3d3f4e0ed81d1043129be38e8a6e822b044408a4fc78bca16024abcfc712ae11e47e950bda17a2c4a8d8c7210e261a828d5d1b1235548b62b0892f0db61742908c4c9085947fe36e86bb130e10b24c2c9851f8542f6af78b18a1531cfc35045a9acfa42f485445a58b4a16a2204d5a1081147d60e09586a3df1b7c8ae4e9f910e28fa303c6071d3d40f601f903ca3af16ac1bb51b18b2642dc69b51aba16e30ea85ed67d1d7e11dc9954b45867e0ccc5a24a4194823b4262ccc59188a317cbb38c0c9e7f131c2164b2196423cfa83bc67729913dbe7b78b1b217a30ea7b7d0771edd2c865908c7306722c8a57fcaff061944f6968913d08f64c92744c0391d1140f601b803b2079143685a85810a19463601b8f18a2e752bc1c751718e2e0de685a8378a2d33284af78c88a2bb1c54385869ea2b311a49875155962a305c19a8c30989730ccaf78c4e967b312c59e8ce506722d3a899c5532db944ae29785d0a2434c7496783e325c9447e88f8b7c88c311845f38593171d447e5fe8c0311462fc288ecb8f18ce317c4518c2aa2372e446308c6926fe30b285ec34318c942de2c8858d187942a696e847925ad429e008940294d329a485a89dea1471cc43c85079af3a00d482c41278b9e049a16bc35d05ad239e11788e696ab1ceca3c497f8e662d520dbc1b712fd25a61cf896892cf054c4b35071888e040a288c2590a21418e2be8424a0ab086cab5504d8e665712810c4732a89404e07e8582a0231ccca3b4e53856e394a804c22f30e52cb6596984e9fb74b3c96a847922413f663b887b08cbb111c081865c86ab0d54672833b1a493d261b5830c9a775e6c3978d3a9bfb37f47a44fc9a3f23f227e9c46d146a4b327e8c535002e09ca7e5cc5318660d0c58b4dfd9bfa0cfc1a28d329e9330e46308343163137866298de11865045608a821898973d2458b4c199896310460c8e1318112cf619f833316792f0e3a286a0975f2f0c19d8bae98273094609833718593b467688b569483290458f4be99d6e2fa232fc21f2f4e5e4c32f8c1a9a1f56346874be998c62c646278c3902de2e3244dc7312a1a226a32ec65d17d13f26c018b829f8f505c51992c912ad3f160b9848900d13f0e089891a9f6b0f8c9584a31946210927cecb2916462cbcb878af49f3717a42bc4f8b861a0e0c17b4f8992b609ca590c33f06662c827c2c33f2bdd3daeaf78cb69ecf57bc5944583b04e160c906827b23893d8639b83a49ebb04ec09980289eb302240b24f5197e652845fe4f3186025fcc7984c7bb042324c1998c7a9e835a34c8f4e31a3264ab41448ff6840f00dc1034b2d9c62324c19f8b2c9c630d041a28b22835306a47184f3f97e62c2c19a8bee9e6f178c2f2875d12593c4e33c84a69e2309641388511980a144225cc5350a7a19ec25c4f09924e296a50dc3b91435))) (q (ReplayFast.packedGroup 6 0x292e6048c4f155264bc6204811a6f62042520c4e71ae526feafd92a690471cd4411497bafaa4a22301c4ed0c0520c66088c2f15663124c9a8c628d334a1c7f7828923151a3e2ac8da504ad17c67e597df169e0d14692456b91ae117a00dc5590036094a24bcc7b30a1120e3478c010b2232ea130c34b04c2095220aced1168a2902196c5111f110816afb909c83374adc1f48ffc8223125c503409580ce0cb203cc1110332190c0888415012a01e437086eb27de055411a820527a23c2420d900c80f3066c04a8111040a1054223807927de44acc25874b02a6055433d8a7107be158c80644158336120c172419b882a0e242238095022208dc0cd8151275e106c2f844158906040c0888237033605449d78095106206649e8838911ea15ac2f88563082a4bda2f8d84b149515ae21180948907184404ac111090604445b08094890b02ac5c6409594ce38c4088809505ca4fbc0a9848517fa30045ff8bf317de0cdca4e4485812a299c172848501f641ea242c0951db60aec074811114ce0b949f78153033238c42b585730be102565338e310222066408e809517fa30045ff8b7d0442121454e82d331b22fb2242d88310a21e2424283891805121611084ed0173510cb9e4095890a41ec0888237012a1214718869912f602e45c546998222066418583f3320a573415989be812b121483d8a6705be121408893af10620664ab480950d3226562f9985f0f551a665338448890b044411b819b02824ebc9d18e31033204749e8869917fa30045be8bef17f21cd41108661090a0b4c4a38a652252146ca308bfa890b198439a8b7d023a2a74b90912910a62fec41b8485089626541bf86bb19e126565be82210522047460184ed2ade5cf234cc111048e15ac9d793a314ce0814718819918460b4c4ca837f2eda0aa434c893e932b04440cc8e3114ce091c2b58c23088604440cc8e3114ce0c2c4ca8c61172231946238c690442175c2dd84ed0cad265608882470ad62652611c389061626546308b9118ca2ac4a738c68932b36144ca95cc8ad720c40cc856b012608d45c54a678882299a587c499087d299e53386a5161e04425b0c6a5161f0c2c0cc4a67961e2d845338e3120f63d425b0cb0f1db60b0415d8a67022238c40cc82ff28522c7c2f8cd85306e17c418594a1132a30f258fcbfd18022fccb9b8bee961f04447188447275e4e8c5088a6726a52a6e98f91c3056e430a533c4410222066441884470ad6182c20e8a671db63ee41684a67846e4ebc0cd8a619e424032524c08702c9084e9f4842c840b0814109819a94232ff45f78bf9153a1bec5fa49c38e2a19a432e456b848e011c0499605049215aa49fc3b114ca1092418c20328bd20bec808ab0890704e40cc416782ce3e1a23ed16d20ae0ad48df42a5854a0b420b3d09d05124142088c111099a270c35299210c6e194c3268e3117fa2c2c5ff8bf718061ce411384e92e22214c41b883114922fcc17280e323f22c840b383c526921074417804b142205a40919027226624fa0b3d00d079e11f40b4816727f2048c812901d09062df45fc8a9b1e1911f623e844b26c252f461a4a498d4a194c6018637070e2df441c973c938704444e18b2d1c6261224e1c4cd022238c45fe8b0b17fe300428287390b1a59ac9569027109e57fcb8e837b07120b4c5f88c0317da3cec2ec975d17f1206e2f987ab01be61b2266c111099a1d14c0a93dd110e4b145908447099a5a0c3358745302a4f7444386a50ca617dc08882d5070e09c4530837b0a8325345fe8951153a2df4601952317e113362238111099a2cb496044cd888e044416a8e312e3a2ff45858a9d2e2e30045f6966f0192506224dc73f1d3e192224acbfd25ca2ffa107c98504310446107841b092a04443528e310ca613346c2907b1bca0c041858a2913862c3c58d8b1f0b76483c188926e841f044410784950d4a0c0424d8a672019126ec9086a50ca63de4c258541302a3bec3248747201a3b14221843b25d1083e1078de5099a41ea107c49502221334352865326d2298418089cd149228a415b820f1845125640d841b092a126c806889f8886019a24dc4951bca044477d82df05ca0b1c164900d0e3652f424d867926ee0ebc1d89174892b206c0888efb26d212548068b61113e30d6221832c96c30e241c3912b30961c64221832d07ba003400c9629027e3d22196d6f107b23c842bd832c892b044440d936914c216c477d82df05ca0e241d7838706f6612c88e900d089210e421d82d10522202c4f1911b0432163424a92d1264a4c2c23783e1320926fe4df924094c35fbc9b6920d1f99206e0888e31099a41ec6c28de5103629847b7889f1bfa5bc4a508443187a30c4c2c8c3494c3206c266907b1df60b4c11c83b106f62994475976d1fa2109240dc4cd20f637941488d851c62044477d82df05ca0aec16283b1070e0e241bd85f11036446c4ca85651d452656c8282b714c1206e83d8de505be0aec2f889cd056e279a266c0fb0222206c20e82e5070e0ebc1bd83b105be0b241638de51df6403438d94bd26ee126c54d815f0cf21334388481b883a044417282df02063bec1d8838706f60ebcb29900d08925fac208842108760b4404988ad010a3a042128927002214b424c83df0432124c4ca81ba8be34c8c814920f238e39e440d82648b93) (q (ReplayFast.packedGroup 6 0x26142514b1faa36620a265c117099528467e091d305064582506c47508d24702505c35d28d91c8638a871d0e4228c24e3c34f28d91bde2e4871b0f55150623592c689333e04145905c86e30a1414591ca83c75084a20913508de449200ec6110039066e80a92f325860f9c96e4069979e02ac56c401d83c6066c22381031e6e1d1400e8079094a606cc3d990d1df6407476d82c306e21a844e8866b05463d4424c830d030605e4099813900d2113c1c2838e893319940088019022a0f7c37b8d2e86e3194c32685430b560dc44e7837781320dda1b8c5ab19d60dc4456838f0d9208bc27d81e483c700740b1819b0cfa078cc0d83a106961f743d087df100201e42238103070e17dc1c4837b0a8208dc16a8399094a3cdc3a292db09321a844de8669138e05e468593f511d63c5c13b8a2b0066068cb58847c938f0dec1cc89751a060c3224cc01d033601e42238103070e17dcc0d838906f6150411b82d507323cdc348830b127e33ac4ba85b9088226da201c28105163f3a0f1c61103c6606c20196b32d72272c15b8f5088070e1c00e81e3033601e4c0d860b05aa61ec223840302f208dc16a839907120dec4758f6e880701e425282370732040c0c9804d0492126449f8d8911fa100c50841e3938e077c00e89c7045e066c03c84a51df61d14675897503c6415c1d988ad1e11078e00e89c727ee05440a78ceb033601e42528efb0e8a0e2c0f1860b0766298cc7b84d31415271e00e819b00f21294223965308820f6c1d9449989320eca0cdc01d033604e44e34a0b8e920df491849c7803a066c411c22f2f99170650590a5215d0e6e2e08e4a86ab0d546f0419b8c22066c411839b138e10b4506801c873711041cd96f1012a27fe253900c8737066c26d89ff088e208c1c1981b073527fe0cd89c726d2182c1d98823003a3bec4ff842d141b0e0c9f4901c93ff283450248238712066a395c0172d790e6e1cd8eaf2f8a1454428878918265c2c72546cd89de2e320cdc611033517065d7834106662ed2000d231002e0064000439b892e20bc0558e4a8337271c2e0842d0c2611041f8839b0336606c7a8419b938e17043098441085a0fc41cd981b03350e6e4e3801d088e0b541cd981b10451706c0d84db0c2611042e097fb09b617040cdc19b138e27fc04a8d2e8b83271c00e844705aa0e6c6008a9d16fa300c5f68bfd17ea1cac10e85c1072e032428297670bc2557c429884f2f462fe444783cf07ce5bc44ea86cd0cc22fba1cdc23705aa2c7c6c6839b1e2e09dc1f4978d249936364ea82b723392c7e51e839b1e2e09dc1f4905d20fe0acc86843c384560f0a4ffc4471c9620bc58f8d8d015642f20cdc19b3036271c22389cb13fe11041d98095163e02ac6114a998d8e0e3a0cdc9c705aa606c54c8447085a11041f889470336208a54cc01d00f2606c11b82d50e92271c22385f70c16110428084a707660e6c247819b273a15024e3c611003a111c54c80472ad2271c047807917b73bec4e74a99803a25d47e89057003a2a64c0d86cb17b617dc96d911b233a27dc4ea93cd0f3e21ac2df859707063a0288dc44708821d04b29935f13f214d435e8e8095333f4400e89751532415e76d860b05a12a667e8981b088e00742208bdb2ca602843098a991b96415c85e96d7285142f6725882f306e0c4c1e188e583e2239282bc3b3115a27e280ecedb0c1630ba7e8c01d1f9b08dcbe64fcb89d213746bc46878e6a56cc39a86869f73055433841a78876069a7c4c72f114d3a8e6478cb7066e31da6fac38f05fe29b2665c24927ed255604b8954985f275c16842518a3e4e4c1284c279cfa1e7a604c0112b6d01a64b58133027601a46fa82d094ff02fc05d8248890305e446e9568889f0f7c52d801703750ece1d9844f0901292e23a86cf10212856245892a90634d2c9c145b993aa07f4159919c899b1b7c2a140e5888e040c2f185e514290076617874501ca28a4337801c81cb3bec0724415aabe321a072cc2f0b7203947628c2f088e040c79b86370ca6606c75b8a43082a2cf4274822b2bc21aac2a1807881cb184461782d501ca1d147c440e5985e111c0818f37099a0dec1c483870bee18dc2a1981b0d5629942a0837b07120e1c223844114fe3a8c0388277014220c4525941d171a332c09184ef01c9292e6048c270526292a2dcc5b9185e3b14617844702063cdc31b8653303601e42a186ab217a111c63d8dcb1896507461c8c1d0e62622a2dcc611099a0dec1c48c2f070e0b543a285b914493e2651284cc9edf111c2fb981b1b1215022dcc44702063cdc2fb8543303629942a0897b0b720fa42264f0d80e208aca0c966a9da33254af78cb89d8b1d14c7949c38cd6270a751cab3155a50745544a4394862a92705d6f1095136962cd868e99e33e8423d902a9023204444c4aa3955a2a3455988a3154531ee55295ef155927fe5528aad32222aca4fec9ff221227f488c4c49ac0a382c74043bf956e57bc55d43b3a50e0ecc7f7419b93960efc62482b50335312691583e91fad30d603887908b7316e495b4c2f89621332611cb8d2bde2e0a16dc21105b5304663195ef187d2a665fe8a9d17ea2df4ace8c0290630e241bd8830904730045f68bfd153a208c5fa45818b022a625c5cc3323f2313a5b0c21d150d2d16115822114f9299e8df847121d5) (ReplayFast.packedGroup 6 0x256a061c30702fe0d6476d8969069e0d740c48331088e030c9a089e301320dbc6799591071e4fa42cb86f50d961ca45b38e3d22d23d4424183292e8e52e4c194e3d888e2d9c47c8bbb06525d1c32f82b730652eee69b95ef09d62e0a5b3c44701c61c8c91d92391a6d23e669296850b1a2d9c1d28c331a4233945dd866111f1030e183817f06b23b6c4b480f1069e0d7477d81890662111c71e80c3059248348b49231075a44a2918c1890dd644a611a84a7083644a2906c71b1f87106c96540c38b620c1c198844705a2172420d90b514a244ac70d96f312ae030c90687229c7b0624183817f06b23b6c4b482bb046a03c41a7835d1df60cc422380e325ee45a47a893010e360b2471e83ad1c363f0c81581e30906102c91d4e3d8706308422380e30906600471e9231099648ec23c904521d222448a4530185a21c8c85a8e1b20554bde22382771bba0f9c4be871b05a2197c85a8dcb1a6e46acb87846094770b2451d52f3af222efa390c72109454836b428bb52ca101de13b8ddd12f2483403b52e59b6a125a29dc15131ee0f7c29d88fca5bb28f48ce81fd11222752166c2cd08494b5e2218f20a5ab09e48fd4f59a33a07f451e8f5913a94b2e8ce81fd056228f2963cb9516fa2e945d48def172d4ac6a5e82d10b925e3a8d7c9d5147a46bc0fe522d8e2a1c2c916509da56244540e0909ca37f46fc8b352c59bba09dc67fc3e712f92ece67f8bb309ce33e24f8c36913e25c8a961d2b11ff20f9c94852c187563b6a918d23123a5493692691d10aaa474a926c5530a9e15348ea523ba476432a91ec4d527d20ab436184d0a477472c9948529260148e6af791aa9a6f318461c8c5f1ec216345b3465f8b26164469b45b58b6a197cbca96e08b6b197cbe295ef235616d461e465f98c22e3461c8c5f0b1a197a71cd5ef247937769268e391bb948c68699665265d38e671c924ca42f0954ab89238a41b4e5c73c51bfa39609e4909501fab7e407a50bc5f92ded22de45b8a168b6b146cbd688531836223c2da4fc9916e3f241118acea377300c2768bfc8237084408d80d8a363139c2768c5ca2db45b4b8b8b1896c3086c5b05081856642027e4c8b7142e2d42566c72f0a35137e5668acf09be2b4a757cbfb17fa137c6014c8d98e647e463b4c8b86523f247574bb5abde2ed263fcc8b18e6323414b8c7e942f08ac50b4a719df629c24a9c9531551313604780e092a7254c5c34beb81562faa4a9cc5318aa254c62650638c225a82758c46d2501350e28285090a16350a366ceb10d9a318a50cd5ef143130de6e594a1186d3e36357976e9de743147c6828920b115e613885792676418a725cef31c95467e101821112d6065a85dc41f081e134a379d83b0de5402e5ec900b1f8b0dc481682871f75269e16889a712bd3cc6083846d0c3d28d6044808b2475043608698e0946728cc26d8a348a530adc29442a58e7251aa06bc0d70549293e0818447149d198e39786629d670d447984e27801a3f126c9c7151b25370e8d88dc292e31cd44b8445788d6115a3dcc4f90f712dc65b89836993f025c7134bdf8e7e3aca480c335120128ce1e28a32946b0f1451a4bd9993e2f7c5ec502bab7e0ef45d24d3d9186327c9dc80ab1a7a3564ace8d52a03f32e465784e717491486439852097c752bc35d95772d792f76815852f27e929065208be317d6137c5ee500b9d9a4a648ca922921360234127500189da328204fc2090422027a7cfd043219e11cc85d4f678112582c9ef829c849f00dc1274d79a5ce1092520ca4109da13846bc42db85b60caa466cb9b174a2e9c4668a8e941b2834800900b1de52c8e7b38b229a4b3494af78d5c83c7078c68882891f3d2d161138b449a6f35ecaf78d368e431c3439042fb80720bea548c22b152137866f0901ea1671fec40283f69f1f42cc86583e71f1d45d61a0833b158545b6b8b8b44a2b3016c2554d818e361eac6c050afa2764c842399308a0575a3c0d790ae9aff60fc81548c3918635fa740c1d7039a193a3b1ce810ec646a42a791a4a253255c107c48d0916083a7f2c05d2fd52ebe3868baf2aad0eb61d6874a9d233a446c64fcb87c63f92243c667090d3ac67588d8c9aff44a456c4a41948235fa271cfcb1afe138c6b951518442146a899cc6918c213b45c8512995d6138c571511b88be1d8285ec033007a3e5280ed01d135d42be9fa968f0a6e14922e1c58d0b850a7e3cd882b053d429681a827b242d3f56144827d1fa93606b46826f0af2017c21f493b92fe1cbc39c8d808beb17d421240d981b224ea83fc92f308e1092826c1150cc9408e38d8722980f17642eb8c069f5f46148a882831f5d40760ec81cf043117d628885f4813f027c0b950158aba586412b4f6f8ae23c622b5c4890ad53a063b1855d0aa64b72506ce81141a3dba805c2891bc1400680f8e810512392a7e8c8d727e93f3eade8c669de74c6477945418a8264da7b7d19f23513bce965846b25b93a068e791bb2345392e99592d708de4c426f0d023200211ac8054b738dee0b8a2a0cb7308ea15025b9d15925a9170e2e18b729b1b3bcc6274d0ba97a4032681cc31044e61c21e8cc1d1632317c61c814707a128865108d3497b32f942718bd8867b103c19e4c138b1e41325dad8531a7d2ebe38a871d14612616b46827114b215e42be82090416)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ac22383310cbe129c4a0838d0e960c1c17c80e30162102c91d86ed1bba37941629591084a196c2718779189665c4b4244e389c62864bca868d11f22882376ced122d2232477e40b1846a004c0f2820b088610b42b385a90dda02c46444a5d802605fc07881dc94930aec07484bb01ae1d7251ac32720ee537a4f1cbcd05a125a62b38a7a8b6b1564a5b8e2c802703f42da801300f116d607e8969083a110c20d840b060a0cc40098235088e562c0ca893102a60d741ac85b513c64b142b9901293c7111c07184831b2e3bcc4adc95b238926e622391710c9125a607e83ab12d1261e49383de92d30c141988013046a562c0ca815331b6111c2da8d0b2025256e29492fa890f1564926414d829a121a49dc287050a401a498c3db1b3e0f62488c08b3141197e8d5865f1c71240e4c3974e91f358d47b048f5a09a0c32474d0f7240e11c48fd48a79ac2610244fcd891bba0a041438910802703f4009482d97e62fdc5fe8bf917e22fec1168e468f73558c9bb476397ee2974650417982f213ac2748baa802703ec00947298dce1b74474419d9692067231ac82d26b917d663e833b197d05e665c84ef1749030e7d3828921d502c615d80e90912019c247863505a1004e00980f11df605e405889e3139d02c60bc801301620b4c1bd95148163004c76d82c5018608d40c9815530c24d040bc84470b463bec12384431e425f3425d80b11372173c4ce446198be528461d417988c23bec00980f102f217d44e7809925ce475c2a145f588c208d40bc80c330c2064c221801326821a442528efb1e4217d4169893f06f65db22facefb048e3b6c1628543097616ac3ae417988c23bec00980f10bea05e44e78729046a0b4c4f04729846a3bec0858099048e0dbc0dd87b9071d17d623080c3094a004c11a98610326053c2fa82d313e20c322fac2350326110c790824701c617d4026919d13aa28f452489028beb26f420c9881133914ee942851d2225118677d801301e2030c11a97cd094e042c4e7846105a60b0404c824706de0e3c0dd88f509f2389c91e44619df605e44f0440391f2064a03bc259180a24bc201401380ee111c009931701633bec34b869114e5004e03b8efb01e2030c00989cf01623b7c230427fa5b62eea058cedf033e0474058844300ce24ea058c6530cf6111c241844300ce606c24a401380ee030c11a819301e23bec2fa853b258a004c05841519f8a3b32058c5f5009a240c11a92c5032605540a88ceb30c2260c058827f3036296415d92dc8a770554026853a8beb08d40c98155029e582467580e30832102c22184d31e4202c4962827f201625a49dc95bf195d09fe6018bf717fa2df45fc93a717f502c611a86532f9901de03b827f113e106c07185f50ec628f40fe919d01124d64b0780b08beb01dc13f889f1f85100e37586e113be0b242fa427f888601dc03380e31eb201dc033840304fe030c071804b269214bc39484a5137a4b149fa8a348e5309fc06184a72c6e09fc02593490a5e3bec07889cf046a042c2538d930a56100c03b844701c609c416982c90e964b141078a34880701dc77d80f104fe030c2218259046a111c033840308c3038c7ac4403939e067c08e84191cee30841c482ff29be0c542539801041e1ca4962895b126101de03b80c308063bec078827f139e111c2218c8b0b62606c2308bf517fa2df45ff822130e1118613f8efb01e2273c0cf80c30936100c03b84431916606c223912b3096107c96583d92bfa123c25285b1023a3bec2238c3705a60ec41bd907f223a1aac2308e4b114e2e1a230c4611f9e1634a1f8c60986f37d465297c5186d32965b88d369917030c0cf811d127529766378c751bde329249dd81b0cf6300c5fb8bfd16fa13bc7c4467b84ee3c5c1f48ddc80ef030c24d84031df603c413f89cf0096110c20d841908164d2429585330cf60b4cc0d849b033e05e4071807701a64b140d98eaf12d101de1ec83dd094a013c08e807718024b1c5fb943d17f901de0b1844701c609dc6ee84611f9e229c2778979006201da453cc4f1b1a24ec453467bb036111c324892d0cf60d545b8839b092e5b54a2390b71bb9126eb78987b094d100e2238389216a192213fc0c3046a064c0aa8a5d25ae5f340a8814f30c203c4223892d137a126c20f984b22565b34221840f08364fc4168970912ae0ecc51e89f7183209fc0e08bd884ff100c816827f242529760618a5c991336d45b34a5d846a5f340c9815502a2053c6759861088e24b44de849b191263ec38d853714ba4fc41c784d50a024b147a88b6720563b341b893cb1f453226223823503265f34496814f30c23bec324874706f61994186449b9df60e2424d4bbba33a4d648d744d58d8e13525b3cca12942322251ac4190816134480f89699f1e48ec51a8207235a0f9c7dd493198ee323c65b88fd1261256ea5093bd2876322247eccb50b1a32da26ac4d5081a136247cc04d11f90dd604c811506ea27ca33dc67b18951bb69f481b908865ad233dc44717762d9a061c17f06b23b6c4b4819f046a03c41a7835d1df606241988447060e030c26d841f12b64d04162836f19e6322c1c785970a6a14f436586ed140a106433d820f091e23e468894b913a923e6692979511f1256e11a8359088e030c1a78efb1c460e0c85a86e30dda192451f801909f2) (ReplayFast.packedGroup 6 0x175c2ec8cce897b03f403c80fd0ac614ac221877f097a19b439244bd8a56158c07e85e30efe3b6c06a83510ac212f48ae87130886103c20f852f0a5a1fa4168872509ae33cc38c44d78942082426b81588fd31c6c806477f8886178c07e85630a56004c1b082f91b3a1c961ec900c8df30c140f2460581fa01e22f1c0fd0b870eac03c458f8e3a646c21f44bf8b92112203dc043097e01ea09ec13d009906b610581ad13c512fe0bb88e6874f111c0414027804e2e921a1c01305c9009e2e182fb15ea004c547822b06862eac56688550ede009c63e8ba68687009c5d382fb15ea004c547822b16fa0e9c1a18b9b05aa2e540648a4717525c8442a876f297d0d0e1d38b7d118257bc4278341107a0d0c5d443a796fa2e5c1c48b9b066657ba013c3a7004e2ea417d8af500262a3c115970510b61fdc5be982307122e6a1d3cbab004e2ea417d8af500262a3c5be858f30fa18f45cf402785f62bd40098a8f04565c1442d87f710aa1dbc42787e10bee009c5cb83a71736585446643a787120bec57a8013151e08acb82884f0fc221543b7885b0fee009c5cb8853106e2eac1bd8b990d5e0bec57a8bab0e8e08dc1ca883d0e7214145cc82d71742199ca708861079e17642eb8b95173a1eac1f883ff174656fcc9340278e720bec57a8013151e08ac013815306ae503417383a7046e1d1c44386ab06da2e641b282ff03e255d21d3c2fb15ea004c547986717350d0e17d8af5281a009c52286bd0d762e7c5cc8ba32f56137445798fd17410bee1a18ba7174a18145d5872f044e59ac42d87f705f62df446883a70bc62e5217dca8f00e22e943028bab0e5e0d0c5d3966b10aa21ec3b78853101a2df42c884bf2a9a1804a7983ef2402031417d46098e5e18243f44343974a18145d5872f2cd621543b78447151e01c41138b7d1f0a2e6c16a83428cff21540fa94928c0b2e943028b9b1f0a2df2302cb7d0c0a2a3c5d28b9f00de19fc5d484bf148e2e5c0a38f2506721dfcb8687d30df20c6412d82d5172912fe547806f174a089c5d38739310656c4a8d89430b22213c42a83cf172a2e74be9883d0ede1eac380954d07e20ffc0f88ba309ba12fa33fc3450c0a2a3c0378ba50e6a56b4304c1f52b2d18161c48ba5088e2e9c39c966b10b61fdc1138b9b16fa0e9e19f83a68bcb0524b8045e385a62e6a1a1d33d1729039611180710e6e0d0cc4695de804f009c3058ba6804f03945d485d32f8e21fc42b8027151e620c5d2402781ca2ea42c685d300262bd42f18b9b044a0d0c01345e381ca2ea42e997c710f2223c2c6873300262bd4b7e8b970f5a2df403a83452ab2235412c9807174103965d2891f01ca136c3028ba7191217942f187250e2e1c744928609310118163028af500262a3c387871d123e19fc65286a70d4212944898ba12b122e7233fc60515ea004c547822b0ba60cc41af8b9b0cfe2df2652c0e5191305e45cf40e58c0a2bd40098a8f0ba603945d38c892d5103963028af5194a2eac672873d17360d7c0724ce58c0a2bd40098a8f0bce2e7406585e9172a08ac2e9871d2ece3ca45d083cf2e7132963028af500262a3c2f38b9d019617a45ca822b0ba61cbcbd19767079e1f6c5d046058c0a2e92645c73929024042302cca5151e18140388ba70bce322c5ce8d13175532965be8447174e1ce42e9966b0b225a9a302c7390ba6620c4278855103e1dbc43d8605194a2e542f98b9d2abe0f9c7434ca5844e0324a804c8b974a089c48f84470bce178c2f28a8f173a032c6458ba9124a2df403780eb0ede215428a84db2ebd322e2238a8f0e6a557c0378b7c991316445be4c7d85aa2df45ca80c9297d30de39a872f197d301660287392e29301662f873318c1115e2b8845697f7462c6ff9090977b56446bc4bbba072411c1599036976b40f47444b49a50618c48c943d19d6e0f42366c6cd1b1929ee9a280e694c3020c03c4a5d88d2258a510c47707c1286601b8252936f136ca2e474b89221d2a33ac19128d901fe008801900fd109e02b80e0863f122433a411b8416046a13fc071164506a62218331088e0be4213834d01f64b0407880ff0cbe286402681a9071a0e0c13f93e5136e0c7a13fc6cb088e15cc033827e8353004c0d493e5095a44f496891c50b060f820d4c2bb01d20c7413481a904312866223865f0026038c20584b10dd9109e0098426936f4fa450c427f81c609fa18fd2c107560be44db42cd863e0b3250cc013088e038c25789d98cbe1bb24dcc4b1204d26de4dc82092a3d259e2d582aa92b713b464a48f98e0a5a72464c2b121fd22f600984a88ef32ef4979474b80ca0582376d32312b643122e1cba529422e6a2a4c013096114967b58c9289c719b47394403a386430c29492f884cf22f4c258524846b123450341ab8dea30842a441958ae2099a009cefb002502c61c58eda802703f407d8013027202c4c6d80b1002608d40ca897519d6295c20f8443083210344db81ab070e013411a986119d63b6c15d80e9080627649a082c5149106ae11a801301c624b41c38975037a3b6c7a289d5147a5f64201919d1bca20fc15b96dc832b0d74058c013046a02c4ac581952012110c20c8a60816308d4be683590026259c1988447060e110c32f8a5d016216c420d85a91a4a5a142e18bb50cc23392058c01306b208d452e81e51db6)) (q (ReplayFast.packedGroup 6 0xb047328eaf0d9a0c14c0d46039b96180c8d88b8c9d5f110c20f8e8b05821c8c732801305a62bec2d88c7d081e45cca1a8dcb2a1e3172745d2c10b460aaca8a8e651016004cbbc81c69ccb168c2d88e6519e6107c1cf823101aa086405e801301fa0b4c22185732fe6295c08e823100261be4c0d8c7d29420f42732c3812a291c4e223874714e61a822f1c5e3232d127e1c38712893b127c24e857b07b9391ec90934882f3009c0bc9001194d38e6117894a84ff09fc1df48c9a08a23248744e29a5aa46920add5ed02b5389e7439658975f4f74c0a85ae94670c340e39624895745042558bae94030adc31844ab8956412407b8041229628047239126895743b45009127146645342ab84ab228e03f471481c91c4e44ba714d0ed22960a1ca6391189c4f12ac519914d21da0adc8a58a01224e18c41f18957225a122421b9686895712ac206912e895728cc8a690ed056e2804893803f229612ac7439659085e5b42656c4372b4d28ce5198a01224e03f471c4a3394662ebe7d4914b1402389a519c1031402449c87684ab1c52108c8248a33225a01747f28449083e103c2179147225e022c5d7984b228239fc89c8cad096a42ca5d7c5cf0b962ebc4ef4a339d5e28065198a01081644ba500ca011f5243b4af5914d1d1638b43cd8805056e452c2a98e649d1728047d480fd1d7907260458e2d1d16072275eca011f5243b48a5827d22b243e2745c599056e233427385b49d0f154c40e88050f4a21a46ab859127092806500841b2299280620e9049229643b415b854d051239743cd88051d0d12ae5009127095638e67d483e9229528068a58a01220643b42558fa91c720f9cc68912c94032804519c41d20912806308914d0b3628cc15a90ed0c2245342558fa90bee2802519d14b09563ea414490ec895712ac02e912d1d5e57ac876914b0956016c87c827d00ba44b42b7804f0aa617dc8a68e8b209200dc72982b71e32166c2cc82bb14653a2e255805d225a107475744ab895644b45cf8eae9467440c4a3912e8957111c51984ab224d28ce2238ebd22823b34b8185f71d1643b472982b70b3218c489784373146569c1ed840d063e28ca766d14b21da0a1c88c867522813af6824804130893abe89383e322953a2e308914c9d13016c9ba4e47b08a0f8c8964e3d881a1eaa71cce3d1c72412271ed0f91c8e00c41418d570f3620142a98e3d229a389c743c40b225e39962cc808b119a16d41fd841909ce451a723ce3920920adc8a68e3d8836389a71cc41d1c4f0fa48934e23b1fe472a6ffd24f21a60ac48e94d9f8416080c0f24a5384220cac5294d8da97a1724c3492b08e4305cc3904ad795ae60926c1c4ed25c135e682b82e48c7f00e431f4d6188ee00f47b84d378026637223fcf8d08fd23a613c828711d1349616192c09a270d7c1a14d0ba70a022cb06490f8026040c35b890e9a0739947414ce59bba333e4be83e31e2d3296c0b8c4e99131644619420d841208344f04c7d8026111c63e8b128fa3156c32341b3836611922c3c61b048609743cc87d10b0d23d63a38399125a253c47a4c7d9876340c61c4bab8026119422f940900fe562a4f2c9e512a92ea630c8d82974f1cdc1a0968889034f74c0a8e9e81df12040774ba5a6f21e8c3b2879b100a00dc2cc808b07f652e405a84b31d791bee55c8c751942327437d8c969747080c10881968a4314843ff4ba180b62e7e022937496770a1459d4b9b8aba00c41428254972f271c9ff4b7d81fa6112340c279279909168c4824523c61a0413e92788d032e6c92e8ba1173e499434087a3100246245cd925d12c62e5c93d879b100a03f493c83e324e2498c02e954916fa441423b848924ea5a1c210842f2cb2423a5cfc6810f4620045cd925d0822423c206927524e22e7c93c4ba19fda0fa493c4b9b973610748474b9b972e49ec5cd91890ab21a043cf886b0f362014205841924ca49d40459355119a139cc504b9788362e5c211908e972f497434087a3100249e49388b97173f46242af93c107d211dc7f683e316fa01749314681a3121a048478e2d24f6106c515925c8d03462407d841d24ba157c462842324f60acc90e80930d024f348834b9ba312107484782b7083649ea339c043030e5e5a122d279048a0b0490e91890ce63fb45cd82b1173e423a240c18309012e6e8c486731fda0914160921d057639743cd882b10fa49941f4840b24b919ce5cd805b048a0b0490e82bb0ce52e6e02d927b172a4dd4021830c8ce74dd48c480411122423a122d279173651b493c82452d1a498c1f38fed299257a429585350ce606449384b9f87d2107492e4b9d802604c46044b9b9fda5a34b264481802612025cccdad0d492e5e20f9274972b03f48314b7da7d6441a0d3c1db034e3f4a587c0412c8e4dbc07988b295eb0104b238681011e1ea49d54a319462261a566d46d00392a3ea13966e82b3056488d4a458bc2540a4f1c04101ee22ca4edcbb50791273e3d585c90be6276ca5e4953846a08623fec7fd0791247ea9882d8922703644e748e7937a1bd246ac0952b75233601b8e8b143122be1088b0e8fd3254c5fb4725897a418c392477f87c24b3a392c4bd0c2214ac03c8083081e1124392823705be1eac73a984502aa010c0cb4725897a28ba38cd16722b646fa389c37b0375178e158922a89af) (q (ReplayFast.packedGroup 6 0x1c54360413f9df6010c35b8181027d2166be4858d11f120ce2a98f6e904b42b45a448219df608bc4d8401582a6005240fc33511351f1677d848910b11f0e0228b7c8f7f3bec009818d11651cce1ff843e8e5b11ec7d2471f85663b9a389c4750955196e76d805105bd18d62c98ba68c0707043be87670f4a22a4001806f131d17863d08873175117660e080028af3155c15a891f1dcd135e2599408888b0174aa44435820a04921ccc6272bf90d162449608826b11148774025804a006409a894a857b041c31a42af885a1104b5a42a5845219845d34239a15e11e4236930e82e33f6c4fd84772641057e03f846480a301441ad80fd00f2004c1cc815f2cba1c4a0afc05106b603f43a382d302be05c44a789bd1e22606a0b8c15f00a20d6c1bd80fd00f20e241c3874701f60b4c11c801307321a4418084a9033e4ddc579981b02f23c4452c8579098e05420afc05106b60dec07e807907120e1c33e80fb05a60e840af86370d220c2c366819f02e207ae6018bf117fa20e4013419faeda24fa0b8c67b1bba09dc6c4841912f239e43d087dd069605a45dd82b121f9057e028835b06f61d1c22180fb01fa0b4c11c80130732253c6e19233131a376496241419d3616ec3968876819f004c512405188860b4c009844702e2014466c8c0d199a2cdc66e8735044e164c03a8345055e53ec419969d079e050466b865b2ed501460b884430026111c0678d4d16f635ec632815f2a561f0c3e28783104a3c94a7494991a020f3c0288d6e82bf05c4067844719760a4c1bd8d14819f05c407e8447019e057c62f85930e65057e0678171088e1cd4b378853101a1eb40af848317fe01d41a283ef151e53e4b6c828e82bf033cb37884f103e214c4478783044e1cd40b8844301f603f41698013088e057c2c98c4518b253a41e7897100a2307a0afd66f109e4ecc429888f044e1cd4b7e819f068a057a0cfcc4518b2307c5998ed482bf59bc429888f0e6a1a34382884f27661eb403a8f912b5a0a3c0fa82b10579033e0b8844301e208e4009844707322c6c5ba8b5d0b2637bc28287350bc2033c5a0882116da19e40af8219033e07ac583822122a20eac30141eb81e20e6411c801302e2111c59582d30e3e2d2c4758293096249020b8c44301f603f4169801309ae24940b882a50bae61648088c8b10fe07ac1138221104a10d41e785d91bde004c1c38af900a22c022ecc2d300260e1c57b42a58b1a0a946368b3100ea59bc1a28f9116be304a152c8d1054a176459288752f924ecc0f58221057a2bf4149837d168d05c649284d70b1a110c07e801302e22d6c399c075068a39920b8c92509ae163439980fb01fa0b4c009901110f2223c0b88b3500ea0d14b7e8ffb069a33020b8d01110ea4ecc43f882510f2616406787bf29d254ac1e78171167e01445b54171911e1eb440687830b1a01d41a289491f220fbc147817105625b62492c4d70b1a1ccc22182d30026301cbe3887910fe20dc4478825124a310c58c8c0b2e0e5bf4a748c571d163072492c2d30886301cbe388752766004c07197c9044e3e5c4928b0d162a0df4be58b1089af110c07d80fd05a6004c22384d716722c746028c61188e300460782272cd64a4cbe9884f0b624ecc40f952b29d20a441f382769673164459c8b771a9232dc03a8f9116be605c43c880d28fe2d0c6b54b5f856e3ef25a1c0751a92336c43c88750f5a4ecc6148ed5166633f259cc59109ae1ce40e2887f10ea215c41293b32cd62ce45af80cf29d24e3ca4383cf168601445b74e8b879e0142732c3ab1ff50afe2ec82be98530ce412d828c97c714dc17a8274976b30847394b61879a14ac73f4b03803200449ba4983820a186ca2840218042260a56bc47708a907262ac81c8841b082c1064a958aae4e124cac0df1329044610081108a7f584c29f4a9192ce53522b1c4e90ac522be38e88ae92b30f145da48b7916e3f222f6c22116c10e7e2d1944881af17b406b40c1888e0e7a023c047018207560ea961312b129a61168afb00262a42331c5050cc5272636589c885b75b6c16d4a15942a298a49fc399127d1b6e36d91fe9307005c4c14607952a181a49ec4f917c50446108811086e30dc476449259616004c54e4743924a620232ec081080a1972301c84f2766216c1cb8793057e0504a9f45a9812a3d322b1c2272a39152e33f95ac8997132c21645499f3e1524255846d218115262358479207d12f6c1584bd21da11b48e044bd88d611e4871439f81fa0e7c2e18edb073e168c2e196110026091c1628079097a3de44ef8a69123a0d8225ec4bd073f15242b1854b1d160b4c162839f1cca0a4412385b10e7e1e3421286ab0d7a110c63e94a1171a317c3a18c288ac7152c74582c1058a0e7c07e85a90dc2158a2d4ce8b01fa0b04c0d8e8b05a6004c1cf854b048e29a41b0456393ba606a2a5c0fd083e39940098e8b05a60b0414885b10a961c8cbfb85630c0616a4a1a873b18c62e34bb98c29065e2fa2301c93d18ad158e0098afb0ac616a62218c7c8ac750d439d94a918c62e3458c87f12a1e5dcca888149106e317461486ff2ef9152e757841f1ef2158c2a58e8b05820b4c732880b0026038c75e8ad71606180c211840f06523dfc2c880750b52405c8038fa501164f040e092bc9d7b107c7328e8b05a6103c8b94eaf9d16) (ReplayFast.packedGroup 6 0x156c1fa881308de11d420f856d1e862dbc78a95fd09122dac29b85450c560f7c5ee85cd135e0f042534b6f87ca36b46db43f596be2d741fe8423088a37241fa847516dd0fd61fa8b6f883e37b2278c0fd1b0d0fd628585070a1214145b687fb0ffe1d3c4028827108e0fdc1fa845109e200142918de70d960f4c5b58dde96db258c6e64b5f96ba106c2118445083e3bd42ad98cd102637a25aec3fd0836103c21184451bc63bb47088b5d083e3cba5aec5070a0a22ec23a87fb0ffe209c423845109e63c9c0de8b5f1e160f946d5867316b92d7e5af847511761fec41384511e4e1b2c7958b6babfa122429b934322550ff620d840f08461114283850507fa2db4776847b16d52db62228423081e106c1fe8b6d0a9e2da45bd83fd16de2064c554b6f87fa2db42a78b69108e2dbc5d3c5070a0a62a21fec50b0a0e376c6f193670ff61f2440283fd07ee0fd46e980870b2e0ab41b183692b4a37525b6cdf3174e141c2828b6d1dda2dae20f93671e5e2dac3ff4ba788f62dee23c8b6f883e3be25b6cb6d0ab6204a5b6c5070a0a107cc5598c91df12dae0e098c696d311ec4094b638a0e14146d598cb1b6d2d7e2838505117611d4a3a4813b156204c9e04b5d8ab600e41e487fb100a62ac795484b8f4a212a5aacb551b220a2c72b4b55850e0a146de456d88ea11ec70e4445888a3dec5aa8dc5083615b25aac4451ef657ac7838b551cbe2d7479e841f08463db46fc98ab100a1fec5b48a5d099a3d3cc678f5e96bb11142078f7a96ab3c8c2228f7b2bd63c1c1f18f768aeb59649a68a94888b111472f456d9e0e0fa47bb44459eee15b478383e9088915b62b6841d1bf115b67bb82b7088a142c72e879b100a59642058f3c888b371407e8dc51eee15d46fc84451e0e10642058f6d1e7a072413e856c888b15d46fc8037056e142c2228f6d081a389c79e44458aea37e45aa87a31002480426683e31ebe11147914b558aea37e471682871dca19d47af456da2b23a62129c56f0a16142413e805504a615b41e945758aea104479e4575808203dc28585070a1216641fa88150f9661143fc8f23009e016c1e985751d312d2e4708c8e969301c411194f702d90aa635797b0833f0aa40cf88eb0a6a14f40a98d2688b703f4198981b01f6116c028801316424d0438d83311695116e5a480f1066201e422180670462004c25487b92b76116c0d7887696973f0c5794b4980260cc4b7884a900f12d1eb2091a896871a0c74b88ca968300ec9ab8256967308a4c314a1394262bda560ccd1158252846624ac1966e2b046688c6f1682330c1c38389175a2ce46694b41966e2b041be837f175a334c472c0ab11ca0f0a59cc0ab0c9518d61148634966f2cdc59c8c4f00262c5c112844718a252a43fa88c190ae230259cc447166e004c59c8b65167f3e146ad4b3980262cdc59f8b39067e52845b14b3f845a08945b14b39966e5e643f9887b0fea215c4608b55088634fa59bc013169e01442238d231a42089c2218d170bae3224be946578b76195a59acbbb056a0adc86c4b339082485a598d13f20820adc87240db802e564406d44b5a31e464425a9194964b47a483290ef23ce04b48f64b1d8ab215548cd4b15897a152415882b7162908e611c90af095611ac8984b1b92aa564258ad101249211b491f4a8f8dde2a3a588c0911cb12c3e7418d031c512c365878279050e4852048cb0d04f20a1c837408f811e024453c4b0fa3a20a048af4b0da0ba0a048254927841205f449341a99df606a24dacefb136903e677d80f896033bec75a490f9df6243a4f2cefb13c929e677d8a7895eb3bec57a4afd9df63a02077cefb01dd069e77d81a692ab3bec4aa4a319df628c24f1cefb13c5120677d848085973bec1654af99df62c3a4e7cefb139d2bde77d8bbc930f3bec4c342cd9df60b321bacefb06e908d677d823494773bec51d4a8f9df63baa107cefb041d29ce77d8fd094c73bec80e49859df626122b5cefb0ad5296e77d904c942b3bec50a4a599df63ee2000cefb0001113e77d844e82233bec088432d9df60cb251fcefb267d282677d8a62822b3bec08a41dd9df60772503cefb2459281677d8a0693f73bec7e9450d9df614322d2cefb0b4927e677d8e9e93c33bec53949df9df6277a4eecefb193d26ee77d89e093673bec78449b19df628124b8cefb14b51dae77d876a92cb3bec4d949539df627e24a4cefb147d1a4e77d8692927f3bec4ee49339df62962497cefb137524ae77d8964824f3bec09349279df624ca492cefb124d150e77d8542923f3bec497491b9df624aa489cefb123523ce77d88f291d73bec47546659df6199247ccefb2a5d19c677d867091bb3bec46e48d79df6235a311cefb0c45234e77d88d291673bec45948079df6201a3d4cefb0f511c9e77d87268c5b3bec31641139df6044a327cefb0c9d18be77d862e82173bec08544259df6109210ccefb04312346161978891530b24a48489b9df6282243bcefb12a521d61ff87aa8e27130c216465180ba1fe21decbd927720ef47078d588c9713b4110958f27625232266c4770e25088e11195008783004c26683c12151133600983c11df6643c266801302061944325886500260b7a360d40d0d820c044a746c1a81a0c04337835700262f0c1724137844a550a098cefb026204dc0e789128d6f)))) (q (q (ReplayFast.packedGroup 6 0xfc1118e251b8214fc7ad43fd888a04c40298ded08ea0bd401f8dcc87ef0fdc07d805309e10fde098805307ee014c22283fd0a3e11d407d8dec8a3f00cc22282f50386088c21ec4111e5d088e2ad822287fb014c1e080fb1bed0fde07d8dda866f11142ad83c90ffe211c0e198b11e863cbc78a88cb1ea50bd6222855b00a60f046fb8ded04471ff4c5841f78912353a0f0c3c1088a3d6c70c8f2b007a11ec0e1cebb315d04c602983c1088a10842068df71bb6378cc57881d100a1e943fd93671b922db4029844508de379c6f48dcd00a6111418281e11bae19cc5cd8d86821b266c4264053888a04342aa813100a600e4a3283c910261ffc42398b103863c9c2068f42838704c40298445021a155440985070a1214140e181f7081a38447958d531a9e13ec4d741f7807215541e487ff108e62c440187a510263cbc9bc81f683871114086813100a600e42aa83c90ffe211cc5888030f4a204c42681c303ee3cba0e1c445021a04c402981c331ae141427d98d3179e110422187811941070e01c85550792200c3d2884d0ffe211cc5881c303ef103472841c3807215541e487ff108e62c440985070a0a3cbc6a984f91abd014e098810d088a070c0fb840b0832014c08e82f480a7070c0fb841908163cbc11180531e550bd67228f2f1c2262c4425884c844707dc0e18131021a11141118f2708a220a442298b108323cba111c40b03ef070c776813131ae0ffcc6941c382621114086850b2cb2206442398b103863be428585070a0a34fc6a9844109f2356c6af85bb1941076622084431ab62b64a9c8c4e8387142cb2c8819108e62c420c8e5102cb142c0ec4131821a111428581650262070cc66851f1df1070e09881c302190766b2c96c91039070e0e184191de9070e383850b03da07ec37e8039038610347959659310e15d440e95390f4a231472641c3856e3932098c445021a155428589290386088c098840d1dda4d3c15b8e3a8263070c1118445021a1554285803928ca11ec0ec81f705ea10340988a7285eb3c3c70a83e51b5a36ba0fbc50b081a12241fb41d98a0e14242828d6d09f2359a0e7c50b0a125bd2098c44508f6070c1118929021e07dc2838505039e07640098189020604c409d80d917b61314b47850128121224252838905ea35cc6958cf9066e0eca0ecc1f7095212240ec41f78a16141c2828d4b09f235120ecc40d0f56076421f85e703ee42d42a341f783da07dc0fd850516f22d242218aea83b312c40f681f703f61414078843d07fa1cfc5bc8b4915d5073e3398187008607640e7864f1b29088e4948165088a088c08641c392520594222810d0386088e77c856d007251947a182230f1636da111c0fd04451e2e1f48f648447040c339818727562bf407641c3888a0594285850703e607b40fb850512e2088c5ad8d4509f62f2409181c30f161e0c0b680751885088e222810d02ca25c4383850703da07ec37e85050886110411184fb0f0b2b8c17dcd712a723172111c50516520bec09182230f0201c455d47818b7602ac57342fb85f616ec5f0422383e607b40fb81fb0a0a05b43c087850f121dbc0e18223152d2ca638387030a0a2dd40a08b28935f19cc2448dab07ca3c2a4b8c9710c7a1c1c28581ed03f61bf42828013094a2ba46a484411af654e463049718e0e07b40fd86fd0a1214142548d43002611045708d692a72315a494c165021a1064285851f9ca24de43cd88052cb2102c7974165888a04342aa850b0d9e11d4235847902ca014c778840b07ef39244b88f2682cb11d436785550a163bd42058e4d12e23caa029c10d088a1b3c26d85550142142c029816507ee37ec20589ae87ef142c2058e8f0a5e57f472089711e1505961e08ee9119610b2029c6cf09b615541fb8e3b0d9e0adc01b87070a1607b40fd850926f252e43cd879f0a46149c3a7886b202a0f4c28f800500a624a40b243f78816142c1fb8a739bf626be7088971856e4d3a1fbc50b0a123a3c296852f281252bc1fb8e451cae59649a7856f102a0ad43e58e3307a6228402a8e2e87ef142c01b82b7269e3cd41298e7b07ee0f9c6d543f781fa38fa086c3c1088a142c2838509021a3c0c7ad897108323da423584791e963894747840b0a5e3ce47b995fd01160fdc78f88150ade1f2c1e983e7009e4fac6e0497187823d6c0868f0312e23c7c2058f39135e10647b449af81160f04222850b0a0e13041fb8e251032012c3ab934908a214bcc5d497187823dcc7ad810d1e0610647b4897108163ce24b8c3c1088a142c2838505011613041fb8e2510321d5c423845109e60f9c7a581bd0ce63702260c08b0a16141cc538ba6821b0f047ad84450ab60f040868f1f09823d2c24488cb1e72204c5b484751c4a4fd47b4968f0a6e12a4262818312e1232e24484371a8513061e084450ab611bc40984511e721d5c20687ff11763da2086c039088a156c1e0810d1e9611bc7b18450821b0f041f28dc101fa11142ad88cb1ed2130423d8e25030e19ccaa48043021a076432744c18a0e14144098d5309823ce2465c3c1088a141c28288bb08ea1ffc42384f3037a07043398e248b9b0adc72e43fd91ae29cca04848b098610921e0c41b07822d742118ddb07fa3824c55881d0f4a3bfc71d8037119615161828ec287eb3bfc1f38da087832d7c5ae840f088a) (q (ReplayFast.packedGroup 6 0x136c20384c3098a075409883c500fa014c91b83c10f362014c558f3504a60fa47858dab087610e424489650a8612b2203c07d026200e402986370e06142c0f681fb0dfa391472d9887269e395c36a83e926b507ce0f98447046601f4285850508822f24133cad5015632620f9c23302620f140298451080e52c41ff8443085a040c2b08a0704ce55dc268820b2d7a189c467843f087a07cc249962914e21d1c1c741f38e0607cc28485051a1a2b846b489952ada335221ec5610dca172c4928080880f1144119807d0a1614145e48d4701562b540098b5b08b2103c203843d0b760ad46a598d303aa014c09186e91c063864b2e8af688b3142c282845100fa08cc5e480ab15aa004c5ad8131078a014c31b870303e61bf421686ef08b11146228850b0a0a110c64c44599a964154c69445182620f1402985090a0a114422483ff085a15846548a0709a2189c3778eef0ba219b43a3891e88a304c41e287070a16141464c8cb5191e2aec1ff842d0b6261aa21ec1d500fa38940e08f688467014c1198441087a11449a8887088a3014c21e86ef0b6208cc22086370e0e1c0c28386fd0a0a35c46ba86d3114a21ec74d8cae887b08cc22081bd02620f1428385090a0a10f420684fb09fe359c6b88d751aa61144238844503ee3dccc7283e309123c7a0fbc07d026200e42dd81f71e6a3c9c12998c4888b01f409880391eb61114795445183aa01f409880391c223894222c5bb03ed10f61198443088204c41e287070a0e07b40fd86fd0a0a10b41ff878487fb19b434b891b09450f4e0ea8131078a014c71298e508ba3d6c1a28f1f066f0f8c7b942338a0a142c2838d4503aa08cc2068d430262014c69f83371c3a11a470a8e1908ba0d1470682531c410cde282850b1a7e141c6a28d430262014c23b84711e863d4c22e83451e2a094c7b242338a0e14142858d45035e350c0ea8131078a014c31b870303da13f46a584fb085a5cd40f285b116b608cc3f18d19103e33ba14acda503f9075e0eb821884a70f8c098c07d0262014c205841b04a657cc0298edf052a0bd67088e2502ca37ea14ac419052a2d8c19b82f51ca2130472243379ed2130479c42f58a0e14140b285cd1e5e1e8c0e0884909e50a5602985652692004414a8f2f1ca205947b4429580a611b414a83370c4e4fc41e0848905ea0f9cc6f81651b550f0679581651eb50cde79381651e950bd678f81651e150a560298d911c9a39241f3862727e2122472042539e6a3dcc0b28e5682633bfc0988f031dea01f412987a1052a368471d8e2d050e19d476142958f42173471d42538eae0a5477681311e063bd417a8ef900fa0cdc6d080fd07823ba471d8253298e3b0a129c56f0a9a142c2848037056e0a1c6ab82530f361e8c738874f0eca38fc1e991f51c110f0609883f707810cde029850b07ce3ba421b98a3119639c4778828307fa38241838ec3012a0c0c19b8c16852b04c41f8829482633bd402985610c2204c4503975b0a8658a21fec46d08a50fde183805287830f0414ac07d052a3c0a1e0cec300a6142c2828437314602547388cef06020cde1888eac85eb0bd420f8f0285eb01f420682959dda059471d41f7b156171c73341e18c42042422c407d80fa37240eac30b00a504c6377805280fb37cc03e8ddf02620f8c6ed413180a657cc1f38d8680fb01f46c383e91bb6102c20d8de31b9a07546fb407d9bd201f46f680530a121414af98ddb08ee11543fd882708a607dc6f3407d80fa10646ed407d80fa11c46f38de91be6014c1f483e31b0e377c7f28489117e150c253407d8832376c01e840d1bc6107c0e18df680a7014c03e813103c210646f641e180a604c40f08dc9078237dc03e844508f263042058de283c304c402981e11bce0f046fb807d088a10647558dec83c301f402983c1026237dc22285070a0a37340f08d870832102c6f68de30d9e62bc6f488190ce6211c0de84f483c3014c098807d1be60f046fb840b1bc60756c57881d0f4a39e2098c41d00fb014c1e08445026201f40ea81e11bb63c0c77c84791c1238ec14a879b1736151214ac8050822088ec578eec83c3075403e81310782111423a846f0ada63347b48f431ca207843cd880507ca62bc78a88cb1e5d07865cd83051db1075603e8131088a07542ad803303c20ff414a83c90446200c3d28b9a852b04c40ea807d00660bd41e082951ed1088e22283c104460c1477041e18262075403e803305ea0f0422283f709e20f94413843d08a2104419b936703c23d2c40185890f4a3a4c72d827b131d13c60ea807d006611142ad87fb079110f61e084451e2a088c78f43fd8782111472882231cb50fde1e084451c3a088c71241d5888a0f0478181311df2630477680530822376a03ec13100a60f04222807d1bb63c0c77c81d53182104477641d580fa36840988ef900a6376c1fb844508f211ac77a8e0903aa3bc203ec3f7026211141fe807d08ea11bc2b698cd1b6e3d0c0ead5490ce6016402b81d480fb0ff409883c100fa3da4728803f052b070c21e407d87fa0f0422284f1007a088c6e083c1088a00f411183f71ee60104222803d0446040c1e083e31eb63c7c02e807d02c605f40c688dd0052040414a44f187ee0ff427883c1088a396c7268dfb1b2262c4aa48e3f10860174717874f039e3902278c3c1088a) (ReplayFast.packedGroup 6 0x40c0aa93ad27b2065c02e936f01d90a563948e1683575e040e24161996a528464840f7ae8e0acc482406194f65c8202fc061060e03dc20e805e81ef111c57c4061888e2be420e806100bf017c00e40618756018420e84210822182c07b84bb0c221d142b381ab02c224fc80641ab8c221d1422381030ace06ac1ae8edb09760cc42fb89c30b020be4182838f017e269c46b80810b2e16e44ea819b04fe27dc8ce8ed10d1e1b3c01e900482c3111c08187150d6e312207bc41d0822182c3a28611088e159c96082d5058e0b044e1842501ee1b0418e829481ef1d14308841d0ace10440308421088e182c96082c113861a7c21282c705aa0d740818305052a018c07b8c0902c212344ab85b916cd0a564fd8c090476086446e8373159606ea02fc6a90c22018420e8447020601e414a80bf0176077c665805e852b3794223965301de1fe42fb81d593ee467401d815b8b72275414a919c82331a844de866f1e21017e05d80bf088210742548acd088e040c0b989fb088e017c1638c4c80cb1cd40ad406183aa0d740ea841d08421104208811900c2019418483d713f64d7a184c4a908ba0c1c0ea41198ca2019c30887450bee11441ee856908a61a7c198867d06b60c2496d85831896279c08c942d1d2e39e2229c6110e8a3c044a983db0ca20cc403385f709121a6c1ad8edb05f222b418282d112ae269c1058c4b16ce00ac05f84d32e8e1c8c48283bd0566166c3658811301507562208067083a111c00e81d52d0e1294229445d888236c222cc60b0849114eb4199150039114638a866d130d112eaf986a4888b0eac17c88f6887b015c21f4413a1ca11ec8e444078ab2263c3678c2687ef5e6c346403180625f6a1e3c03b078d0fd625b8d8315ca138457543d388d611b425543c7931e1e8c9e7879b104e104c93584e726c90f069d580412f4a591c079864e8733156cc1e433781265652196c81b05bd0c8e5ed896500990c0e2478a3e85f7464c95592af2132072494b42738a2209ca17ac2c3054d0b3e24d893684cf0c8c2be827500321992129d345310508ce21c83d8838719240e18eda84470aec074886480f701ec76d405380a6218a0fdc053142d07de029953a83e7014c3ac41ed80a61e4a0f0c05310c103960728c8e83b30164a0d41cf859e0cb20e1ca3b06c105c67ed8171099a44ea0d3c9bd13f105962578a6082af0a247cc4119a006409423b8fa081ef02fc05d81db0c5e12a203ec1d1034d014e0b2807d00a607ec0b28053039e3c6a029c11902ae0fdc07b806b0a1607cc0e181d91eca3b747a38b5508d2014c79a84371881014e07b8edd1676388402988e306063ae20ecc1cf02ad070e0ab81c301ed04660ab80f70232070e1f48e56823303dc03583f7023238c42c4883e8233055c1fb80f702320fa476e411982ae03dc0298119068a07da08cc15701ee043c08c8a2b0f420fa43ee8f571c423ae42c4822302d2287c746415787ee03dc0298509038607640f98eff1c763b0c77c828903c23bc424483450b12118c73881571d5a0c4460d41e183b23bfc07b8e3b0512154c1fb8ec30466014c0ec8e091dfe03dc71d8e790f36209c0f081ec846705a4083846d2c01088e0f980530c4e12241a288cb08be006408b94891c560f7a0fbc3e91ead073e1f480f780a60c1c0fb816500fa014c28381cf1da6366c76380f703e6017420881d51db256ac765818d1c0e108c09884771dc23b3cb568452839f07dc0b28053039e36cc6d38d9116aa07cc6db8a2b0f4620044b18a5d08ee36bc1cc8d8a839f07dc119855100fa088c72680f7050e073c40e87a5279a2bd470c41cf80fa104479598af039d088e0b2807d0446094c29f8e0c84a708cc0b281f70446390403e88b90f462004129847708423c52129c1f708aa08ce0b2807d1e3619446de41f782ca01f402981c3046657cc7748e3b01ee01740ea81f72b56064440e8e091d861e9445c8efe846701f420e8da08447194403e41fb883a3ba20eac05d2f49073e2118f5a8387076477a416583aa076477a807d0822070c0ea81651012205c7ad98af1e5505960ea83e5039e05920f9c42100f9075603e81d50846076411141d5846607ec0ec81d51dfe3bb413381cf03e639c40c88ec304a638ea133c809102e62ba129c07d01ee38fc70488b90f3620140fb41d580fa08cc0fd83e31e6a62bc40a87cb039e0752119c23307c60f946de423383b20fd2111c3371e0507ee208807c83ef01f4211841104463c0a0f9c1cf1ce201f477f83e70fb236820f6c3031d59076620e807c83ab1aa474641c3884601f20b2c07d1b661aa4742413189125a1c21d87c480fb01f428385050a1635142218ae303da07ec38386fd08820bea03ec7070a1607b40fd86fd0a0a01f40ec8d3e80fb07cc20f840d03aa01f417a81c303e6107c2068131078a01f4c7284711e4e059472441c383e613e420f840d0466142c28485050896070c5eb8bc9179e2f941e9844117c207dc22241c380a607cc27c840d09b608cc03e8131007218dc383870303da07ec37e850504a6634c6af844308822b640348d5b2a7218c436a88a510f639140e188130aa217f2129c1f3083e10340ea807d05ea01f428585050246094c5ad801304cd094e098807d078e07cc27c841f081a136c38387030a0a110c220825301562bac0a08ae684a7))) (q (ReplayFast.packedGroup 6 0x42443089075212a148c09390510b3a023423a89630ff61ffc402887307f6241c2599097021e5eac232908322561b2c2814523a0ea42542ce808d2142424430893670ff620141fc842f2da2272a28fd0510ac2103c84a8611083e106c84d8a0721221bbcbad80470a8618a4b16908311c6425a28ed29507c64ada288d56510a5142e6488447156d142663b95ef18e5141e39898e921e10b6e53782da8a0b17844c74059830e010c02c8d94897f1a5c373962c8943163ca6f443d80ba10f2184c155061212821f9cea7068d0bee258804685b329a41898bbe808f14147fb804700b62e7c2828ff7008e016c3fc82fb0a0a3fdc02380fd05b20b7c16083f3244e0aec95792ad2506464c2af803f213240c4415879b10d2355c2c8871e85f7011c2828ff701fa28bc0a78a6085b3011c2208067251d011e2828ff7232603f425f92af0e12141c17d9283008e23142fb86130f3e21ac54a9297251e103421b805d08224aac4a990990c624cd416c84c92d6a489a17dd1930a0a3fdc07e8709097e0bea283d1930a0a3fdc07e8709097e361420e85072505011e2828ff701fa0b7c15d91eb255a15c48c98709097e4abc2ac8a6100fe4dbc284804302ee4dd4455804f008e42646c2918c8a1314147fb80fd05ca298411b91930e124ab425f810d1746124c4f188071b0a120c4129815248e226a25fc39f0c2212fc16f450781f6464c1f98da90842049c51092aa8a0b01ac03c42fb8832102c20e82fa89ff14ec28e8eb089fb51b403c41d790ea11220e6c1cd03ad13de01f90bc805f00f401d802e89eb041c3bd44f39e3a4fda278cb35177643ac158910089cb39bc4c744cd8d3a0eb208bc1172e750f4e1e9931b08f244da22bc23112950f1e1598da482bf20bc8ba815e810b3024042895e87230e2476d431fa3f2324a11fc39507220e4c66f4215819203aca37952c83f712949f841bf922a24220afcab115a20ccc56341359b723b9a086c10d026a10748284135883210740af8127021a03f48ac8b112136425c23683c72be604d20afc127021a03f48ac95eb2be604d40af81bf0f4221cc20e909b08f21b3c28190832f56118cb788214837f00ec5998af911d9057eaf5841d213d043607e91592bd601ac09380a1006a0434af981350832057c2ae83cd081614b429781bf256e47c43c392b313824abc94e884103822d843cd88cd0c3e4a543d38d89020259ec679944908ca0aec53c8a90837f049c01a82b7109a1e8c3b281bf1326399c23c9298837f049c426879f10d61e6c40282b70aba00d405081c1037e427476b91ed0e324a642b885990a52286cb2c93850b6a185c9cc85fb03f61da20afc4192bd64664205810d2be604d405080fd024e465c8ca8981231e11e4367808b079a14bc0af90a708ca12ccc5098a509ed057e1e6852f021a57cc05080fd2bd6057c5ea8c2117be2f4c2c98b8682bf5cd40af410dabe604320abc559056e2332086c15701fa456409a84190816049c11f92a308f2043211fc127006a0284083861908e608fc15b9535164a070484e857114364a6211fd195232e454c8c7823f08ad0436050899123220adc0864157824e57ac953841908164acc096929c826b055c7ff8419024e4ad409a840b253d04d6af592bb163a466c07e915908de04d20abd19b2572106495a81270aa60a24205929f026b107485081350382233209ad0a122460adc1cf92ba824f049c09a8419221104d609a9117083e049a09ac127026a108481d4135a22a0fa42728127026a103488641359f3203f488a859907c6442c86e81572cb210bc03381351dc6394a0abc0391d0d049e0ab9109222a049c1f48f98824f13c488584cd2076055c88484e5024e0c7c8884127824e13340ab842c863f437418f98a3026a18c218fd8a3063d13c60ab910907c644520abc4cd20764374889841b222e055c0e4840b2219055e88a84f302ad139686e82b709ea445a0b5d38302d640c2266c0fb083a442488a84cd09e23e62266d115008261141f1910a824f139426688a90c2213f412c84ff11be049cb1444ff8dca58a227eca0700b627e407e924689cb04d4af584e4899b379487d84cd084640ea266c41f22264374af5910905621334b1c44e5883e108c207903b221a437427284f585620e7c87d44e5a076022c88991090abe231431888cd0f361e7423489fd09ca20143a8910f0ac21bbcb1183fb2c5a43ec29191150cfa630c7bc431f9fca01742068437195a444c1ed831f08d2443a279d1170832444c205910d01fa456409a81c921b913c61f4910889df0aec32d4033807200cc01f8f8080fb59fc03e44e78e7a34ea270c6f31d6d130639f88e6896f1b7437384248527068414986d8895b1cdc9e144a38e6e032c59c449383fe553a237d1f3257111ae8ee827d24b111761409160873f0304517837b0c22168c20d80c1145e117420f8389225633cc1cf83af0432202c16f82c10b625af40078927303621dc85d838708d6255c47a87e888d72f6c580445d8c22030451785a30e4a01e42e8837f26de5af20a7c45300b608dc1eb819727fe053c29b83892e2638ac3a3848088a7016c3784451a496433c15891ce87af08dc0a9879685b300e42ab87a30f3e1d94400886b05b22264277963c80b3061c02b805914c50dce42788550fc21dbc9c68366863b38f422443098026) (q (ReplayFast.packedGroup 6 0x1f843fa87710fe21eb4af78ce1183a164c03986350bfe0a3c07386ff296900fe1d1834f06b20cc4009803f00a630540398ac280a7004c09c866100a62a945678ac911b2164c03687352d3a02cc0f481e7112a222c44688570fa61f843de851302960c6418b84db04f60bac1c68ad309be1abcb9a8367014259142de82b880a701cc61c822b18665a041c68c3e807f0e8c1a78359066200fc61c8ce70b261984029828d0f5e224c1db405387460d641a7803f19ce30e42c98d0500a60ba417c824c80a700fc1ac834f19ce30e45138d0500262b3c02981ef012e096419883a30b26092c11f866106b2096c2cb825d034a029212dc013055a2f349b788f30b0507be01f8359069e339c61c825b198e0e8c2c98d0500262b3c198822f0c2a0bac0f780f9049b49b40c88fea83df037c0f74053807e0d641a78ce71872096c66382590662004c56783a30b26092c11f8d050b92014c0f7c1ef1a31092e054824b01ce3f64147423f8b26093414787b10f5e1fac44997250ab61a2a0f7c0cb05d61ac40f7823f01d607a43ea423f8ed21f841b241ef83de079c18b8e552731014e01f835904b20d3c6738c3904b6331c2e48d19074619842c98a271a0a08fc19883ed034a097435985db071a5e6c02943ed86b200fc61c834f19ce341400983a30b2619845678331014b02941dbc38d07ed029644a8897111e1fac3b887b307da039c14780a5076e1acc2c4403f87460d3c1ac833100261cd42738aa515922b0c46c85930cc202ccb4e88951116225c0f481e70fd61f4c3f087b3062e0c64b92814b051e0bac2af803f2c8a004c1c6951715a5139e39a822b2abe216427388e119c6110467444e79876110461843a386ba0d64009837f07462b4403984e71a662b442bb9399128a346a273cd3300262b443b788552ba60e3427343a386fe0cc4af78ae904520e8c3fa8771118e25146a445898eda1f94a5980e682970ba40a583168b0361242c98524876b25e41da82b3056e41f22bbc22d04562b422bac437085911beae680468397076c0e5846f00f10bd620d854084cf1c3413342cb8f7e51b2012c011004908d616082ca8043003c010410f92b2043a119c5770465025e04b82f4806300fc018420d83fe0832105c20b046908061088200822318ac088456d86b623d22b4d0710cb915561e289da89ab06e426a4551961a1e1a29fc27d106512860a98a34841f083c44d446f81ea1daa1bac0f515f108d60ff83748403080411a432785e60c9a1b6c36d057a11ec587402b8c2200ac218445d92ae2cda015cb95005651b21e1c3bd0e310db623783c3050e117215ec127057a0a1c14090d6857b43a413c90f68057184400982df15f20ec40be818702c614fcaf5841f0892103c1cf85c90dee037c2f9843f0942273c36098450b1218b42d0836d0dc21b241c3802b12ae12cc45385511bfe374415e88c88aa305e4921454d8a86196229fc53f0c1a1b942a3d12b0a7e1a5c3728eee8a7f184429f869113c114fe3088a8f0b3e21c2234c53f2286449423491348a7f616c23b993a8a4739d428fd4bd003914661d58d88878739848e9437f98c2300428f837f226631a45c8851918ca111c55883c32b1e07c43c788508a330dfc634851f172212d4600437f9802147c5c8852306fe319428f8b910a32525c558451986fe319428f8b910a7e216c28c453f8fee52ac0288c3c8a770cc403c437f888e2ac428f8b91180202ac2208c472a8e1dbc3f987690196567c61e837f185a03cc29d451f870e30f429f851f18d1151616282ad0d72109229fc38b294230f229dc2d5181d148e2758c528a3f314c9058c608a0700dc7b344b5844213b42dd86570e0250fa1fdcfcd09610fe60258b0082d309dc6c4816909e10f261d58e1a839702ec4d0822f03962e7448743b5a19a0ac4924432b8e2a0bfc19543998cca0c32149c66b1f8d00ce01993591f6600b482941d98e7e1e34212417782ee0762120c959021e10641e48f7f12b2043c1cc83cd0a6657cc14989bd0a5a090429587430a5e00ac20583b5094a5c241de8e3900b60e641da8f7f12b2043c20583cd0a5e57cc14989bd094a5c24299852d048214ac3a183c9077a06340f2849b1e910f261e4803b006e410a1e4d05b006a439a1dad46d1efd0e66bce803b20f10a4e5058f7e8483256420d810fa07a414c01a90de81e74ecc3f0829280ef005c00680f301ea591c3274009801201dc185912280ef3624004841b1c9e0fec2818077056248a42f1804711761ffc439847505621844120810f22561b2c3e8410f85620e64912840f2446238c0874399abfa0f8c91042418c36043e17f921a80ef0fec8b280891b12103c8c7859d0a06465430880090836393c1cc91910616448c45d87fb100a0fe4217855b04820ed40878615225618ac375885d00ee454c2b885e2873300e42348907100a1fec1cc83c8821f043c185912308ca22ec259980c8013002420d8d888013049c28183fb1c9e00242af82b12452070423b93c110061df425a91230c0662dc0c28fd6896b049c158922903820c0425a921a8013140c1fd8009060226048ca8e4f024e45dc25ac1051ac20e662a885e28013393c1fd8503232a459400481271b12448c1cc88890ff645dc402840f231e588c25997ab0969140e20f8d8887f7362420f8d890836147c207909b2142) (ReplayFast.packedGroup 6 0x27eca0780df158108066b18b3715b608acaeb83a910b5079e59f80a483b32cdc3ad41cf845659ac33f89ee838739b4593413d88760732097c489044d02f605e906281d301744c340d3942a132418d40bd888e107c05e80ff01e20c1c182841b08ba034c07484cd041d03a605e80510182004c22386eb0dc2070a069c171166d02f605e80511db60b2415d80d314a20d8c223870f0e3a27842e9801328da030419885b10836107c0748123025e2fcc7828591120a1c8c1949007206a0a6c3da88ba81d3111c20f841b017a014476d82c92ffa1c3c38e89e10ba60cc42d880e9014a04bc63e40e9802651b406089050e460ca4158980b142211d459b40d3888e02f4009946d0462107c2cf841b0e1e1c744f087170cb60aec16480e9071a44ac2e8840f0e4a53041828025027a115c78e845d08ce034a05ec0bd085610a4223870f0e3a27840288a51039e42d4182912b2de611720e7c0510e2e03041bc41c39db60aec07481d9038506d62f68b451a3d066e25e82b70a910496092807500e62a12092caa900e22c5a08bc74703cd04062af82b726f22d043d180070eca5492001c03d0efa1e94001843508f6045c122810123020c1c0238f5524d904060cd877d000611ec01e8435022e0914092810108e20c5c3d2811d036a0acc0158345078a4b6c0e78a2b0cea11ac3408f5523bd073e8c283e322f506d608082b30c4e5824c8482010916073c8c192731eaa19d40da41cf89861314a36818d032225940e78a530a5612fa159d26722fe3d5433a925483371df4001803d086a045c238819b0631078e183801c83371df4001803d024a040423d8435022e09143d2819b068a0cd20cdcfe9230239e49364117860200f43be8125000e000c238847b062e1e943b3811d078a0e8c0cd802b025a045c688931526f210842e0411788f60e8c015812d03c60e949bc847b005604b415997ab0c6603f41bb84c5022e433c19b8a3886ef118c24482cb00820dda1d2c463091211ec8d983e323a5078ebd583a308f658eca928a3720c2131402082ca83371e943be8003074611c423d83c5033647042318489168d066e3d2877d00060e8c23d811d078a28ac0f184630912066a1d1c47b23920e8c17c804687470f1408e8f5522790dde85c83e321a50d0e07a8336866b0cd47e58fea866b0f941f4925e86333f9c1f49266862f11dc001430f95ee4ba2173c0132cb9029623080a5070e2e3a052cc5118be13ac1738aaf043a25dc4b9851510a21e24187837b071230ac0528c66861f31441878c5e847f0d7411f430f89d65fd2174c13907750b9e173805118750b9ea508c5e85730e2417242a5a5d658ecaf29124839716ac1bb408586be0b7c3a38103008201dcb2382cb090260540e58084851f0974096428d894257a212ec1a3056e4202127c747246504b68ea812d173e093a0d9c219022606ca127d32725be51b40b18187031a12ac127812926364cbc1f192f51cfe122429b968708762812127d32728da064495d8287265d04b6993867528da04b412e805b2432017497a8057264e058c4b2841d049d04b612e805b2432017497a8057264e51b40b1819112ca4aec13c812d049f4aec13c84ab033a4b7c9e681290f364c6c3d388db061e0c4412286331e9104b6205825d0956435414681c109b6006400b9307011604b4127931b05620f34928852d0a5e5644679922e851b1064996425d9b5a4c9a12dc46f0d4a0dfa126c559303d092e7ca847b1f81089e1ec83db0a6e62ca0f7c499050e0a147c8416f8fc61c6a091c16f1656048c6558cb502c207bc65e8ca31d4a18f4648837b190a20e412d4161849a0974013816102de2cac65a82270e5e563c276884f10a21f843c488850496068435795dd1072228ca469519113a4d8c30d86452c664e0a12ec38702c105be00982e502de096e1c3802682df05bc126ccbd03df0e240b0416f996a563c42d87f7268e3244009824d1579048e65a8ca30246009c0b79447192105be1c4816e824705bc1c5812306862caa0b7ccbd02de009c39781231656004c55e822b0a36216c3fb9347049a32420b7c1231656004c0f78abc824732d40918bff1f0a0e1c6484123804e096c65e81231922097463c833502de328a12ec25d1976096c091826db24a0e3a12ec25b197a009c0918c912eea328a091ccb51946009c12d8cbd09da086c2b1812310a21e24a21824a84b7009c12d8cb519465dfc8fb8331066a3214b8f8c7884b70e24648424d935a26a4a91824b86f6321211fc73f0ca61a8a0f7c0e3309907a68528a1083cf247435341a5876a13c423b8f1682972a345bf8b89170229145c240b997fa136cbfc838917ee009c5fe8c032b1e21443c4884f0fc2214c41b8051153a08844a6895102962c2c11b80b9023a0dec5f886af0bbe5774bda942305ce0dfc239940d1cd22fbc3078bf88173088426d80b88297009c601958f10a21e2411084db024602e2059c44117e90296276952301565232036d1b70512406a029cfa10512439201fc34f06ba0d641988013007e61242c0805300da2aec55f826d156901b6af78cb7054a31da029cab718e62d2c649403f87020d3c1988013074600fc39b8053074a1fc444795ef155a2b142c9883480a700fc1d1834f066208a4b1887f1111e57bc02986610c6a313cbaa838d18c5014e11496310fda))))) (q (q (q (ReplayFast.packedGroup 6 0x1440338f010c91051e05b8053002612c4a89800f25ce56442a140b7816e038c0568419083a106c22180fd0026111c0a3816909e20ed412e80510d9e11e4112838d04722d445828b7516b6268c2c684c116ed08e6a508b4e844b2de4a508b56828f02dc07180ad0832107407e8447044a0b4c11c8a5703960b040a3981b040f081c0524239883a089416980b701c602b420c841b133a39dc0a3870b0d76564400f891303362cda0a3c4190836014c0098146844b02dc0298419083a106c028820d14ae2994009899d028f620425840d5861a071c65989f0816f111c32d80fd0836107420c80ad00a6038c00980b704721a7407f80d508862cdc0cd812f041e0b1496240e381c601447a840e3888e048c029801300a2038c19880b704720d4459181610a12051c48096f9191d038e02880ad083a102c07e801301c608940b08fb11f0e14a47f94225802601440298b2d1642116c33783151d662bfa0b0c0751645014e02983070c09014e30280fd08320894025823908364574c408051015a107420580e3166e1bb40b0840308f21b3c0298dca847303f420d81a8844b08949a4852b0c0a03f4a8980ad08321074205841b0886038c8ae988106a208e4336974925c6520c20185830d9908e620584190c0a544c9a48b3722ba14bc52a830504710896302805106621074205841b088e038c4ec42078b76372a0b0d2ff239214a486440ad815a02be22180510026111c0528c7d29422c64621822530a902b6056841b01fa02bc819828523a102be07e841b015a0a1c1458fbe815b0144056867d088e197c056867d0836004c2589322815b02b40288447014a110c0098161015e31f4c1697990bae1fd44608c4282c32c64a4e8b12815f089463e40ad80a21074205841b01fa111c0719747015a40cc7c98fbf2032022c103857304ed02b607e841b08865d1c03380ad2cae4742056c41b083a0a6c07e9747015e102c0718289265e4c0c2ae808b02c206f46f28ddd0159058620d8289083a03f4ba380510026111c57d865b058237740b0429ba0be0a2486842538026111cbf341618026111c0b08601110210cc78240af883603f41298ffd256e02bc1449198815f106c12992b72332106c20e909f01fa3ff401680e31dbe049c20c92b30382102c94e808b015d030e061914884a7004c05b8edf0832107420d80fd227e471c863931f20524c8c0e08289002602dc20d9323083a431c07191c708164bf40458edf01fa3dfc057c0af0eca1e8c420422d856e09dc6f28f82844f16342c8837e840315ccc0d41f7801e2bda0dfc909037e245a0fac00906de4fa209ec13d03ea3b6c06a8139095212440e641f580a204f618281390962491c25484911efa04f4305872724663b7c00e832b0e3504f609e8448839f01c40e7410982120bc20f7c0f51b51079eb2d88a107025de2044d33b0a99002e044800b2061070e7da929082cf07bc0b341b5861a0decb12416d80fe22cc9b781ba829b100421f41498b5a18ea054c229045a2aea053c4ff024d00be01790de810b0e840428b4f03ce029c6508071070e01a40ec80e70ee221fc05483891abd02a62dd8ca4814f02140ec83a1169e0e1c0f38125036a620c42a876f01d607d40ec81e7310621543b7808507422d3c1c3835b0152052456080a70e72039ca7d80ab170e0ce45d8896f079e075c3dc40a7836a2fdc0e1988310a621543c1880d0ede21ec07580e703ea0314063816d004e265c4cc80a7023e1d342c898170ff648041f74149836a0324c4188550ede0532054c1e7074202145a78387036a07640548ac1040207dc0a442018e722c7c5c3414997ee1ce458f40a983ce076439c83a1010a2d3c1c381b50e8e0aec054802717ee32740e18999132e0524c4198312abe214c42788550672325c3c187e10ede31d42f9816d01d60dec4438121023e07c406280c719021aac3aa875306ca0d9c3e687b705de149c14e40a983ce076439c83a1010a2d3c1c381b50e8e07dc49a8939170e2f2c0378149310660c4aaf8853109e215419c8bc70f061f843b78bb10be605b407580e706f6221c0f880c5018e02a45db86ab1e6604141b241f783ce0764a4b81e7070e0e840428b4f03b20e243668253278d079e55c838715262b641c48adf096a07620dbc39f0011053609280ea8283175c0a04085870e076404282370e8e2a4c16f8389179e1ce43608bb1072a009c5ea85bb294e136c1de814d176e0b5c3578bcb0cce07dc2e985d7178e037c1ff889b0dee06dcac884d0829b52bca5883f1082e2f1a042c2df071206f40f38ca715be07646af9497077a02ac11086c119ee31541af814d00f2053c0428b10829b357c0ec84a503ae35441e7814c83cf1b040ec82df0576089c0f382010d5e0684ac784b5287e192c9bf884f10a2265c4cc8c750b6616dc81887e10f12221433187b72bb61754175885e844f07645fb84b5189d079e0ec81e704032b64650821d0b7602ac3b941e783b212d41bd8c8083b3079c0ec8d6283cf2cdc15c41d983b22f440918b3715b623946ad41d9966e2b6c1c38d23045207646b1873103ce2d946ad820109b6514c42d87f72985079e1c381e71a45080610083871a4508066ad873d02722cdc56d81d90402089c6aa8d412e6a032c05094da844f07646ad873d02722cdc56d8a4f04023554b9a80a114fe) (q (ReplayFast.packedGroup 6 0x8bc22385350b5a10b422081d32b4e22cc1d3844711a2259494741998c2237743088cce8323323c55d8791193105ce0818e3502e609240b241718e8a38da0acc8312061051e1608dce8283087c99b41378baa1eea08dc13909e5042e3ca94a3273103e680792ed07d264ca078c139104503a6212848f01d103768c280f1084602f406e841f23061b2c8bb904f0dde091434184750a4222ea06ec0dd048a106c20f80f922f211d48c140f981f2184489580dd048a153c20d841f081e108c0719179230645f48279163278216743fd88051b76588c26b917e81f3037405e830c81e3106c8bc40e3817a0e7a06ec0250c221124217841b22f2103c8be841f230615843088f7922c639ac40287fb15ae0c2c86d40d19a26004e00981030892106c20e840b01c603c407c80d101ba3d7207cc419030e129476f89bd1d1e14bcb84813909820ef40a8892d0a56042c5ed843f089e0dbc1bd83b51ea103c676f86a481c703c4009840b089203e4071811b2be604da08dc4a5023652f40098449087203e420580e3032622bcb3f830d0d2e14ac9a4800f00260c3a08dc0f90026112420580e3020610fc2f585ef13d9038e25284190026040c4ba8045079a57cc08d852f01c503e617f80f881ff157428240f981fe03e41ae86a481f30bf407c40ff8602102c009841908921294231841d01fe04dc0a381411e3a0d74bd4414789a60d7467541418816004c22480ff02820d7c1ab88f32ed22dca0a0c0ff0026112409b840b0326004c22488af259a1a8209bc40b094a06441e6892d0a5610fc21e83de81ff004c22480dd01be084469b8b9f032503f62ae824c81f7166434740f98aca0f340cc40f188960662071c9bd14a9033e21094ae8183129c02340af856e2e92056c02505c5027e04f80ad015e0a2489e40af99e2400a04fc09f0cea43cc057857f172d02be04f867521e6016c4e286750ec205c44e395e927fe0b1c29b8159098a26d4a36409f813e02bc06080cf04fa44f2067c27d04f619d480340c184b20db2057c09f04fa09ec12c836d227a19d439681e8813f02bc0568675013e0a0c8d280ad0cea027c141825903d202b433a809f050611ec87440afa8ae049a056c4132341027e1258fb28107020c03f81fa81372574004405385422bda012c025060e026a012c053004a42d407e80bd13be0b9c03c4053813603f418281a9004a1cfc04f805323de138c22188d32019026e009802501fa01e404f84b080a31a0c1bf4025888e02b404d8d7d004a2f840098b75043601446988731266e1fc43c180a5067e01d42f28d69015e04dc1368cfa815f004c2238b75014a01d419f802517c2086c07e8d7b0b265ecc2568ffb0c6e047405e81a8815b026c01280510026111c22180ad015e175c05b85910fde1a24a478b04816f2ff42dd8c62815f038c64c40ad8886004c57d80ad0e764cdca4287f30bae21ecc0b8c42815b03f40098c39177e323c5a8859100ea02b4060841f205a0e3c21180b7305d02b661c801316a201d42c880fd2065026e02880ad004a03c405784b509da50d422380131a5a111c07880ad004a02bc25a84ed286a0294129809b2b1e214c3c18f2519d2110c0678d070e5e03f407c8d29117a14ecc1840f985e629b43639377065e64941d682cc815f111ca508bc10b7602ba056c025002601446e380ad01f22c247c28bc481f300940288dc700262bec22388b50a36215442d887b0fee52ac2c881c50bae110c68e40f181e2300c07c8051192903e60098f85165d03c60128027088e048cac784ed10b61fdc9a3805117e6110c6438591042d033e451958f10a21e24276970b056a4dfa05bd4af081e37d470d8168815f004c57d8443015e02dc25a98711a3902dec388c86815f61c45dc40ad888e528469c409b8026111c5838b7528262d4a012c09b00a20e340128447028d026e0578025804a014404d80fd088e080204dc45b004a03ec028809b01fa06f40298013088e00240b080091ffa3fbc7c38fd70cb600e42cd82bb1ecd026e07e8013088e0304004812302c24a92012cb3701fa02f4182830703520d444a0844301f60e1c1c0838d08b608c40298013088e009404d85091da22c8c0b097271202323a04dc0530026111c05680b701362de205bc013088e47e45a68b530b22175c0d540ad888e02b48fc88b52cd6214c4288783110a02dc51185bb1e4a33a205bcf2519d902b60298447013634d46a586d11af9026e04d82a91a320504698409b8e6243d423f86b5052213c423d8f16804b136c78e802512ae10b432d809b0811027e07f8a47015a0e2439f90b50ca6014c0098447013e1c544de86bd017a59cc324865b048e151428689550922279204fd0b5015a03c407f838d148e027c39f8653127e1094334838301f20c341c18a47071242d43298013088e0474052864907a2030439c94a109822e0c61284db19e902b639f8653002602b405e8a24815b03fc07d8a47013e0e2439f865301fa004c38d84a9144a261419882c1258a612204fd0b5013e014c59b86950e7e194c07e80f101fe083c4d88a0c813f1cfc32980ce80a703f400984470816107420c80ad00a602dc0258e8f0a5a14cc254805101e203fc1fc838d039a082404f86f903ce606c0a3c2071ea1038e6a385bb1a9502de20e841b088603f422380e3016e544c0068147258a) (ReplayFast.packedGroup 6 0xe0436081390e8a040c79b866500f657cc186407b874e0e043a2844700fe1b040818f370cca0e1c2208139045e39a40288015037a01ec0cb968305d2044427d86fb215a5f84416407b838a111c0818f37097618443a2936f074e058c02885f704820c344f692db0d223d442d28af70aa22c4415e8b0f020215e4685916a802b0e1c22381030c22016c4548edb058e0e9c5f1801502fa25944108919035e011403d87450d820e34c8681a7011209d203dc447070e014412c806b00f60244c2495ef156e324c2c985112e41024665b8c8f17fa1cdc2c980a90ee901ee1c3805100d60e3422384411ea201ec61b94a1082a2ada03dccb70682323a00ac3a7045e0e1c76d84470206016c03d8197002a63ec2be9683008e06ac24b4051819a024402840cd819a0e9c223818702ee0604c7786a480a301448748375019a09043088ddd0e8a19f41d38163088e4dbcac892e715ee19a407f80830a8646f48e9924d204103fe06681c50d4a57cc4f440cd80a20dd41d38611019a05f40c68ddd12aa4dcc04883a703a6033402883750c2206a40d5818d030e37740ca817d0b4e2c6c223815f1db60b0c1868613026103360288091238901461d380cd00a203fc223807f26de074c09640ff888e01fc9b786110272010c0c088b3041a0dbc0dd82d501fd04b618681c713e5014609680cd06ea06ac0d48611113e0144147412d819a0dd40d583a70c22111c36081c5125a1f6c5e186a5137a1104334817d031a061c096804508320f34205988114aa14b4b848141027e2c541da8d3d03ca06b460c413f92aa04fca2489f50559050644f8cf3059504b609683a7019a1a940c3818d02fa2f0c33484410d82111c09f82c31e92259209fc955084e26ea066c0cd038a111c9b7810301223cdc32a83cd025a56442a189e8819b111c03f936f06ea06ac1d38611027e41ecaf980cd1db61d240f39703308a03a4c8e8965093e29dc267842c819b57cc308844726de17a416a8d790b92033436d81e70e8203a209fc0910616111c9b781d306ea06ac0d483a70c22564409f85e905aa057c16186130262124c0a0839b015641620a0d36f070224bc5094131abe603a44b28a2d19e602ac0a48a4d073504b61ba81c50331033630881e72e06184c21d862327161962048c37503520e9c308823d03a602440668553050e04b418584f1166205f40c695f30b4e2c6c087854310821e940c6817d12aa04c409fd31d1db504c61bf8291088e01ac16a82c302be2dc44b2858529425c841158cf306de258461283730b2e1ac43cc412d83520334143809103a60dd43088447025a12ac278830d01aa071c34185e900fe0dfc3a28664825b06a40668375074e18440c386a5050e096c1bf82b714bd03360488375074e111c08186111bba033409c818702ee060418581330d4a255409f836f0376067c07fc38f01e71d041c240cda08a0adc8a4409183a60dd40d581a9074e058c308811d01220adc2a880cd1bba03cc1809277020a57cc96d81f52c0103ce308830d01aa082c161896504b503360d5861101220adc2a882b1007604740e981a90bee154c066812d0d062d0c07f8571241228cc8ed40cd835222e43ce87510f421f743d193cf0f361f243d385530356184404882b70aa2074c1d381630bee0c0407985710b2a1a1406695f303ea0f8492d40f38c220adc2a8816323c2398caf981f48123074c1ba81ab03520e9c0b18611012203cc83781bf028241b40c695f320ce0f8c0949069026241aa0a0c11d20e628cc34180ff20d503ce3088375135606a40d580910076074c1d385f7028215c45a180f306024354864825d032b05f40c6820b06d2025c10c40f3823a0c34af980f2828318441ba81d3074e37740a0820b06d2025c4b290c4828318441ba89ab035206ac04893cd0f421f743d193cf0f361f2401d811d074e058c18695f301e642348558105086a0c441a48a2107e60bb2079d3cd0f3a1d443d087dd0f464f3c3cd87c90f4e058c2fb85710b2a1a14066908b210a06341f18129210e04c484440cd8076041421a831104c606541768347019a03cc3f6814083eb184496d803b02c6111c15b8551279a1e8c3d093cf0fba080493b81f52429080615b81630c22080490791fd031a0f8c094920302624822100c2b70076058c308844703ea49bc92d818d07c604a4930813124d107d621a831101560d1ca238ac483cf57cc67241d3874e054c0d5817503521844a65832703a6067c298942906020bfc386867706ea111c081936f055a14b40f3822f031a2bfc4d28419216227a4bf082b704b5079e1d38153035650a417f849b032d067e16a8237033d074e30881ab074e0dd424d907a839b4dbcaca41ab80b61fe42239159088e06ac02d82c126de59a20d5c6111e2e37741f1897d0882019a0d4c375001206ac308820503522fecbff89eb07c60adc94a41a98352043476f8b9883530e9c223936f0882184c0d482d5046e067c213820d0556201c1ce84b883531844223936f00fe06a476d82c303a60734679836f03ea14b40dd83cd09f210b20e6c1ab039a0e9a0e9c1ab03520e9c1c7836f039b25943d4810d251d06ae0d586111b1107161d3991508825a0c252968683575c0c1d3804702fa063458d861301d106a600481ab0a5a0f340d441ab874e51246798965008d06a63088009074e))) (q (ReplayFast.packedGroup 6 0x136220849c805b184c22c4001805a1844105802b015a038c211841b081e107c0cb82e501fe000405e824b077a4b2c24483d509a20a3c3858013144900b617280ad0496184405e800105d20b9401580bd005a0fec148402d8c22082c000802d07aa0132016c2e50962060c308820b026604ec06c8177000205540b180ad049644ac0d9802d114e108c20f819701fe16c4a398069219500b60158423017a065c07180090836107c4788de11c9600b43418450805b00b414580ff04a6162c1f494a104c2468a0bbc2e50962065c056824b0c22082c0158423017a038c004841b083e03fc00081d901f212241ea843b12ae23c46f08e4b17b604ec1f481b125b205dc3418a0e832f0b940568001017a065c252824b056628920fcc221043a07320cbc2e5015a092c07f81790c2216c40cb8ca111fa32dc65c863d083e4caa0cbc123044e51ca07fc611070e04fa056c38904a1013630880ff0cb50006056861122560002009c13b00990006175845f017a00ac0008079015a092a000c02b052202b41758611017a065c25384a90e8e0e1c1bd82370a020ef4000801301f1065e20d8231005602b405e80c11b320bac0cb822f03f2107c17a41f9852200ac05682eb03f209fc20f82d884ff09fc4f3807107c2400a0cbc501077a065a118c291015a0bac3088387010a140417a41978a820b62056c6e10dd6065c2e785cb0c220e241c180ad0be603fc6c6872b053900c6118803085d7184432d82eb032e0ffc49e899485d71844895841f017a00ac03c824b094e26f4207970885b31dfc8e1403194d200c416c42e9849e04fa173cd8d0cb508be05e8139045e00acbe642e5817a00ac03c41978c22082a015c61105ce00ac05e820b081e1c94148975b075e0ec421e8a71115e0b94378819685cf184410582e70dc21bac2e585cf01fe17cc02e829c85cf184432d42e5805602f427e42e38b1a51ca147c3ff051d0b86c8b9882849718442a341778c2216c4125817681ff17cc06f80fe845318944de421183761314265414d869e0442040c081042205320f6c397019207b210cc8ef22c9077630885f7205e3eec1e38fde8303077410c97510a0100c61148180805f13dc018802e8263299c8d34025804a04c2072c02501c903fe01280fe82db009437d4083804a020a08bc02502d9040e0818116810b0094042414b804a052a0d9c10303650b6e08182da85bf040c4b442d9804a0b620b5c02502d50b5e012831c83af00940eb42d3804a0fd2167c02506590b3601283c082cb00940b24069804a01a215cc02511a10ace0129246824b009409241b1820606c2155c0251af1012601280488553040c39042a182063d7214ec10314610a6e012842685230094517428f82063bda141c02522d909fe01288c284f7009455140d9820603620afc02502bd09ce0128a4284db009463d4263820629fa12dc025077d094e01293e284a30094687424d804a594a125c025139109260818606848f00949b7423b8206274211cc1030eb908c6012831281db040c0764225804a5c7210fc1031241086e08186be842f009445942118206233a106c0252d41038601280e0841700942244207804a08ea101c025150908060128a888053040c01441f5804a2a720f3c025155507960128a9e83ab009455041d3804a2a920e6c0251575071e0128a80837f009455b41af804a2afa0d6c0251569020608180808357009455341a9804a2a2a0d3c02515b9068e0128aac833f00945434199804a2aca0cac02515e106460128a7c8303009454b417d804a2bb20bbc02515dd05ce0128a82820700940814149877a14041da40079006001cb674141804a040c48e9915029904fe01282e4826329ac1704129838a147a03fc611088e04c429194bd0a6e00741d3805d094e03040b1937525a64c8c907807f00860a048e393f1227e04a498641318c22129c53a40f78882025205fc37f0d0602ee0d1825d0f8d02c621086cb0c2202c49ca88ad088210741ba80bb003a019c30885f7076646744ea81fd0b7209441e38285050e5b9a05dc7410c22111c08180b1083a4e542b389a506ea104402f8441115a39dc61083850bee0cc49608305075602ec7e38d791b1a080cbf8958b0ad6255c5b38c4b01ee5d1c3918a113016219c27b8a4a817718442fb806703a902c622380bb26de02c49eb40bb8dbe111c05f80b101761d0420e801d2ca609ca05fc0bb258102c605880bb860e17a420e82d500be11042238131003a019c163813f017602fc0b989fa827f04c403c801d088e594c604813f0e2a1aecc849800827f1d042128f13129104c622380150399039645b8525077e2c8c13f80e50a9659ba096c41d1f0d04460a980152f51040611b84a50cda0c2207fc611067903d614d8f92819b0ef4280872281531de4b28409189ca149c203408f8d721b141c7408981ea023caca407b81ea2bd200ac05100f600541c38089074e04e41178091059e3a8a048c07b070e01440448cb7191e1cdc223806b08820642044c3a7088e014403d80890bee0e1c2858015027208bcaf782cf133d0226028807b070e022424b807b074e08bc09c80152de2129c49b408980f60e9c028822b002a0e1c03585252bde022439a97210a620e04aaf8855190e1dbc40d80eb019231aa044c5252bde31cc470984880f7017c223807f074e) (q (ReplayFast.packedGroup 6 0xe6261802c804b019cbc382d0800f38149594003800a0f14064803d004a001c00283c50c224b6c0648b03024e00e42aa88030006260409686308073049c1e2804713fa029c23b83450385000e09380c928da058c0018004800f00141e2861125b60324a3681630072016c03393750086049c0e1825f038211dc2aa80070c7d00d62208611004a00141e2842d006a019c1e286110bee00e44f5803b01f6147201ac0c9000a0f1401a8127007b010c6d68b7d251d00e601c8e94806b0094002811d007a00d40208005019201747f281c5009d00d630885f7006a4664754918e809f0f742bd83c5008e274cae584b71c5501061e2861104be27ac01d80af0a3900ee94d83e3251900d630885f70c6215447548128804b0dd40644005821a0324002927f006a42440208001251200948c59235250e01ec5be812724fa00ec35491e5161e01546ab853f0f3e0aec43596030cb500d608680012512462c01b80351bca487c0b08de5243e0004944804f231500d600280c9021a0004944927f0b3200948c5923523ca2c3c50c815703ea394c3cd821d0bee1e9c402865b2cb20aecb3d890c800b04342088005243e00d40009289243e462c8488037009f196c2fb83c6806b00049448411212205848c54005ace204340648001251200948c59235250e022c2089091006e013c021812726f21e8c3b28035243e25744a391e5161e0aec2b88f19000a10349b89284806b462c208909100024a240278043024e4de43d187650069013e208909124a600049448025231648d4943808d0f361e8c3cf882b10d6013c587895d2d32487cc7a828c809f06843b287a70822424405a8127009e487c01ac035036d013e2089091006e25744a391e505763c64b3d804f24fa10dc750820a816b1f242089091016a0aec4a3921f0b360c2c94588b1036d02d601b8891243e25749f4809d23ca0d8c78c8109009e03b4940408d80024a248c5819b1c59022e08680c9004a462c91a927f0116424405a921f011a095c01d816a811b02340869091019200049448025231648d43cd879f100a03ac4358421004e4a146c798a082d701ec09340eb821a03240128015105621f415d82dc816b494c012918b246a07bc1a18127037a04145a081630599022e08680c900024a2493f85990772494c012918b246a4a1c11e8ec1006e022c0b5921f03921e6c3d1879f100a1d944359659122202d4b3393850b8a032c356821d01d617ec2fc890d0ed207842b7861d10b907268c58e2d1bca2c3a0b5c10d23160004944923526f21e6c3cf882b10d605aa0dbc40d250906862b78b7d24f9066e7448b0e804b009421181b6804b462c91a8bfb12f601040f780930686108409381bd002a076c03b8de5250a00940148b0f0586044c7989280825b2c440e08718821b03240868dad008d04a68f3918f04fa4a6a064c1291fde032420d8ffc81933ec4096814303363e1c7eb80c902c30aec44840c99fae06840948fef01923b7c09340c982523fbc064840b1fe503260d08ffb0b620584096863730365a347f8856f04b2066c7c38f75053e166c01b8f75112214a450d94b9078e1e8c06486b10bf61d9415f803528b61f020d0cfff03363e1c01b85b102c204a47f784190816495c6848ff2833704a420e8fee82c304a47f7841d1c0104b60948fef025a04a47f7841908163fe40e48ff28287379441f4035838200d46df4129825200047fe4129878a050c7d8812902c1050e0a181df01de01e20b0c3c51f0e3ec400e981b1c5a1e6c1d9880502c2082a0a1c3c50b62050c2268de50b62050c0cd8e0082873ec40938fef03423e1c0a18129303628020d0cfb11fde049c2108cc91ff1066e7f78ffb303601e40cd80ef027a0f8c7f8419b9f62049c51084211ff1058621784372cb23fca0a1cfef08f611c423b80471ffe3fd47fc83b30912030445f82330a8504a67c381290bee37947eb84ef112104a67c38fef1f6204a46f28fd6825300e41e340c787ae13f2051c4b109f9002e276933110a222143c4884f0fc2216c39783930dae57740d0948d0d5e4dfc05186d50c36050c0f6800b03e502f615b902926d637aa056c653015a01a43528e7309c6282c335900d07b2110409f40ad80d2194c35280bd1ce61064610400b818e002a047c20b08161eaa034c069011e02b41c6802707060e240008653148e3d4409484c106620d740b08b230a12096c480972d191d04a600086530e7e136c4d8866d070a31fca508ca9190631dc14b8cae815b0e24110408f811e01a2054c0ad1e2d023e1c4838d0002194c39f808f040e51b4254965d045e02c41c885e9084a26c45e186bb060a02a4092848d16364b12092c19b07a645149898473265902a62b5849116362c52047c389027e08fc1ae80010ca602c402884c1083204a400e8de51b6901a60008653045e02c4118839100d20d7411f86c10982014420c81291b6a4d0400e4069a8da08bc058838307120e3400085e9148e1c9c0928b3d0dc6023c35d8c4b04ee2284391832901525284034423187122d9a117c389027d0886305813e82ef1c5c0bb40e38c22038a080c35f020107662d8848683671c7413341b18c224e5206ec0dd230d065e00089b6826b0ad409a41778e2a0a5209dc303084903fe1fe987881c7086c2b440d98c220aba038c0710c1102b6278847b0175) (ReplayFast.packedGroup 6 0x3c8ce808d13aa28f4112898b015d003e0388037071200ec3088edf2a261064120800d001e1b34b3480b080c701c403480790e8a00dc16a80ad02321a442208087071200ec308860b005a379457981790952054403187b909862352056c037070e01c4c0d803707121d1400e8419010e0a4c03c803b0c221b347c7860b01d603fc3938a25048208a449185ab258a02b2075c03708820b542ee86c1131a052c05581ab03aa079c70981e480e3021c01b838928da091c00a805105aa1774360844105362634af4860b00e203ac0c3896502f205b438c836d02ee150a075c2930d4a0e24308837b047203ec1538405175d03360bc8718810f07140438069006e0e243a2803b0c22007422082d51b863b7cc0d82410832182c03c85432a26003c49886cd12ce1294058c3b5015b08940ee4087a5e200da034c387006d018e1378271001a14aca898062809710641da403780d23b6c15d8015037a012c220803b0c2200dcba380f500ce37944ea92c508161064020822520323f8c7df859d0a0500de0348381002a0e34025860b088200dc0438582806f1d140348edb057600540de804b088200ec30880671bca02b4962840b0832010411280b102ce03fc01b82411f5a219c7b340378bee156401b810b01d502c601d8611258a0c1c18282410199021e76d82bb007617dcc0d832906620d741a8830705f20c1449f80b101b207641208159120a56449f48087020a0adc5918ed10a125c9c08d41059f5e3e547db8fab1f7a04141dc85990ae2161a085c5f7006e156409a40cd807617dc0ec80cd2dde03ae6858fdc819b00ec2fb8135078e3e02056c03b0c2217dc96d803313aa28f409a81fc80df00ec30885f70066056a034c441019a019c056804b00d201bc6f280eb021300c40138109039a326465c8c8f00e6042a084d4a112b6042208dc1cd193231dc65c8c8f00e6032c199954a8213528428a88550ede321ca6781be81d700ec3088051258901be1a8835d009602b433a833100d211040668067007618446f292c501623e741e4901f1da23234b93806e816301cc03a80b12bde067a066c0ad00d2182c02580eb021202b4c0d893f019a18443a283851531042607580ad0096182c3a2946d160619d40c384a530f628245e18669021203ec26a83988213061c7c540fb8a020f0a075c0ad0096182c220874500761844329869b0a861a44c0d81c51c6e091c14989030a861b0c11c40ad809603ac2c180ad140603ae076860b01d61034581946d0e8a282c96493dd01f6282426c81ff041263ba07dc6530a0103ae075804b0c161d1407680fb14164f7207dc8870d26143c38c40ed94161a92075c0ad0e8a00ec30884db085a03b407582df080a0ef2075c0eb00961d14305830727ba221c28787e681d702b422080eb00ce078c6d840ed8ca62ed2075d00d015b1d1422086110816106407580ad1b62457434f98bf0dea19a4b529709077902b618380ac81d7282c056c07900e303eca364041802a0102025c0ad083218440258653310201a48f7404b815a10643a28441007618440768dcb0096005407580411ea201c407f92c51e3a37940ba827322aa138406593a50e5e3c34589404b8c16372c056844101da1064025946d1d8a1b3408492c912625a92084c6cd0c6e00c42a184a90d561f8caf08be881ff3b7cc79404b8e8a02b422080ed01f603fc76f804b1b861a940c18edb007618444eb8f51071e27d496240ff815a110430580ed0e8a03ec36680311b96106420598db19d603fc31b86232a26150c00886ab03f657842698c390a0e317207fc44101da02b407d98db094a24c401d8611133a4b147a840fb974201140b8987b1c8e0b2ca898669030e3d22076c33106ba01c2031c7450c4600ec308827104de14d400680170032018c15480ff0e261192056c0ad141603b2056c0fb066202b41ae844100e301c460840fb888200ec308801d00ce37946da8f5081f30234c2440ed80a23d42038c0712bde1cc46218b19186a068a038cc39162601c40e940eb8e8a110401d80671b860074a898edf083224c40078d9f0cda2bdc15540d994223f540f440cf8142033c62184a31871033e39a91f928aa032c618406f991e073464c8cb900de428a036c06d260902d601c87b88163074c03a8172815f07d45fa821517d902860e991f90345023601d86111a5d022e01d92ee80fb00ec04593e880770dd401d4015a8da00fc00a405f815e3a4201dc03b075601f201dc44100be1074046803b00fa0d8480682f91b3a368a046c03b00be12c201dc03b0882107403e803f069e0eac80683050e365334155824d0c26024cac88952807701f4210841d075600fc018834f06ba02c4050808d071e00ec05a80af05a6290492280610b265e9c5d940b5a04603e2046c07d02fe063c46e81890882108420e803f07560cc404680f9060e1f3c00689d312ae2e2a046c07d007e02c4366407d80be02341c3841d003a02343088edb058202d4067807d0b71033e5968111092d01f603c841d003a01f404640b580f2107400e808d076601f62bf807c815f01cc169408d811a0b54126807901de107400e826f06a612c2046c07901de18442fb8edb083a110400e802f00ce0b040ad408b8372103406c405586de23ca027c5b9083a4b12020c03f007a098c08d403d807e5ea201dc411019d)))) (q (q (ReplayFast.packedGroup 6 0xec055916f212604bcb364013801e0dfc5f7802717fa2fdcc24866103f20e2428b8c02801b182c3098441002200ec308842d003a628c138826f02ba3c442958535001a005c06982a88013589cc0d4003806e006c00784b1029a004400980c10cf2126c01d8de5004a1ee4016800900064b0c35d8178806f004400980f70022003c0608679016a0512018c0510005006e0098011001e030422085a88027003c00d84a7002600442208095003600c4028803728da1b2c3088039174257cc6108e1e807300ec30885f713d242c474e8a74806f1b2c008800f007617dc20c84a700fe27a474e90b08063006c00784a7002201e200dc0130882004404a8679005a1aec3dc40138022003c00981110882025400d84b10b51006e1c3800f1bfa0054257900d083217c4b528d9909d2316a009c011001e006c009946d00620b5425082ff094e031a018c01300221104028806b0212018a009c0250026006c007841913fd006e009801101ee004433c87b9007256ea009c011002600c4b8f801b05aa0e3a018c01100260144a36800f0a7200c40bc84a7224100c6008805100d6018c5d080cc80370044a3684a105e6054c7a08b03048e00ec30896f11e7656ec5d0805b1d12110410880e10645004e009801a804b004407b401b8022003c00d82f32e3e0594a1497cf29be379447d401b802201e401d86110032110404a92c51bca126c70540198bee009c6018bf117fa25440fa894d2a45004e0098011303600ec3088de515e605e2009c1510023003c00d83ab06c200fc0098edb0022091c5818ba103162e7c02280570556085c183805d13ea00c40dd4011801e006c1d58361007e0c1c0088031071e0f24012801880631844079401980360044182800f07560d849ea80130d8e5b7a008c3ab0062003c00d8361007e004c01d861100220e0c20c8037004a006201bc00f00360eac1b0803f0076184413b805f07690096692805480330ef454d40118756003c00d8361007e00c41c787410d9600ec1828f7f05f20c1c76d82bb02c6004c3088419036200641bf803701fa09543d0879f10e621ac00880251a4a072c479804d0956390c122404d8c2217dcc0786470a4e16fc93740258c2203f401d8f7f04aa1e84439879b0f4e17dc05d84f104ee0ed46ee804f301e0244132871b23c10046009841908820c1418383ab00623b6c2f4803b0c2204944898011003e4d24ac8852b004a013a01bc307002610640d8840b08821d04365803b060a3dfc17c83ab00623b6c2f4800f00360d840b18611249a01340348037024a244c5ac801f025e564402740378c22019c01b40698076184405d8d25039623cc8e44037807617dc06e80370b3239f43bb40678772090c30d8983301e43a487588830b0a35da026c04d236d0066009840b08320eac007801b06c200fc018838f0d9600ec1828f7f05f20c1c0b1861100ce493400c806d009b46d4870804d22f9019e01d861100ce5d1c0a3827705123772033c03b0c2208b415b82890652051c6ee401980261064365803b060a3dfc17c8307001e006c1d5836102c6184492680190186473406e91d5009b11e44c14019860e18449268013083206c43a086cb060a0be41d580311db617a4007801b06c2058c01d85f70b3216fc437886d279e21cc0268067024a244c008801f00324d24ac8852b04ea1d7a033d80f006d013601d861104ba4d0406c4037a306436c2ec904e8063003c00d83ab06c200fc1989849088200c2009c3ab066200dc0098067009a6122033c013006e01ac031808b006e01ac031800f00360d841bf8edb007e0cc416189b500761844220807d085a136c05080cf01562e348fc8b82809b00ec30889e7017a2732009c0371db617a4007801b06c20cc401d86110cea61240098741088203e433d82c311e6072c09d88f911a5004e01d800f00360d8433a8013066200dcc24818f1db600fc0334037801e006c1b0803f066200ec0268675031e004c01b844100623b6c1b0803b00cf184433d82c300bb27d41c74037801e006c1b0804d031e05fc33a803f066200ec3088741088200c433d805d12aa0e0c5094031806214942c98037191e5e9c63b405d8e8200ec308808d0cf6123c4aa8af6809b3b6c2f4800f00360d84026805d201a1c6c2c1405d860a1d04220803f00360cc430882471606062c0bd8307013e0e0c1c281170376244c00689b5093a0ae4045816c809b3b6c2f4800f00360d84309806702aa01348068671329e062c02e8bab001e006c1b081550492626c76d85e90ce200ec30880e3080a0b0c0c0842c80bb18441838566809b003c00d83611db6184c0338155088200ec308871b0b06091c0c5805d2b4e01344a9853500d224ac90840698882003c00d83310076065cac8808b023600dc18f40678882019c01d90b113d21104007801b06c200fc3088a75056e0422033c3db11a6036c1ec401b88820d3c4e3834d0662003c01d86110036379403392c501c9006e4e3803b060a3dfc0078441069e0be418386110bee11142578da3201a160c50e978b1b2e35fc20c82b700365a92001c06b0882000a031c00f06fe07d45fe87352abe02ca01bd5ef04b60a64643400f806e0eac01b82d500e21d140568119001e08dc3608933061633aa007c0690e8a00dc16a80ad023211040388087007618442fb80630506) (q (ReplayFast.packedGroup 6 0x10400f8b03005e0d0c109402f875600040d280770112087c5d78102803f136c0038021008219341c38655001e194c1d587470742000400c800d28da091c58183750446058c0808a090482007c014889f15ee1a443f3401f80024b6c00c8551137e0984098400f8042000496d80070ca60ebc1d5874707420064006802f303601e4348800f15ee0b0c02982c5003e02644aa809d01ae0c042a18623041e1b2451484d309b60e1c524874b02c600b601496c304c25aca014c03f0b7602dc02a81988047006400a85c9001900861d783ab000e1d1c000892d137a093c350894f0cd219ac2b3830d04760dac4d980150102100406f80d50b5d001e0038008801f006400d40078756006400680070716028c09c837d01e2091c58180150b92206c15685310a7a0bdcb15830c800f0dfc00c838930360dfc0008019048e15449eb8b11001e16ec003401b8b92005200cc0091bca000400c802d0036003483d82c7076251b45d0824716062594216849f098e273c00a401b8036170c004401b80120eac00d80210cfa0fea010c009075e0ec41d58021001a0b241638023041e01e2011c021005a0064000800907620ebc00682c9058e083c08983ab003651b45d080c7107610b4011850e804301bc01080191bca000400d84f100f600241d08029009201fc1a587df0fba4f3c3d0804b048e4cca025c12b020e0212024c0191bca000400483ab048e2bca014c02100323794000801b00120e1c024804b08fa00a4120805e80973794000801900f60a1c6ee402980323794000801b09e200241d581070052200c3be804b025500a600682c900323794000801b09e200241bd83af07620eac034826904d6021c18680bb022a06cc38893670052109424f8f170796086a043c0191bca000400d84f100120eac01683011bba2bcc22a8f170aca011416d4069801a0b2400c8de50002006c278800906f60ebc1d883ab14b60c346ee8af308aa01a2024c02100323794000801b09e201ec00483a1009201fc1a587df0fba1e8427a808588fa55c491f82b1217d01fe00c8de50002006c00483ab0097058ca3681688093006c00c824106fd008600c8de50002006c278807b00120e8402480bb00fe008478b92db021e11c423e8261030a19ea010c0191bca000402480bb00fe377400d84f100f600241d0802106961f743d088b908fa11b4025407f8002379400c8ddd003613c403d800907560a1c579847d08e201a6af98f16809300646f28001003618dc05484191629008600483ab00363794000801902c637c40b4401b80120bfc1828de5000200641c4838700920034163801b04d205249bb8021054212a2024c02d1b02005200dc07900b6053c320401980120dec11a841d0846006c1c380890b7200241bd8235003205bc001401b8d5201a200cc009001a006c036837b05920b1c00c83b1075e0c340d98425022a1994190871103a209ac46e8049093e086c2118566805b103c208800912ba01fc206840b034a3774020802c80ff114c207895d0822102c33d407d80f2016c240407b8a320022038c3ff002901be163800c80db0c141c380ef00f601e2034c01900f1019e161800c8027004c101819f00ca06441c4944702e5004e0328191033e071c00984b5035101961c3800880174cc442887890456002c090944280c701cc07340518b260142008c3890011003e00780ab0021017e6ae81a717a623941c48d6480bb453c47f821880af4fcc2348287014d0156a4b8b9280a3089c01f400380060b9a027c003011d013600180d08083000c042403f8006029201ec003024500ee00182d68073000c0eb403780060b3a01ac003086100c60018494805b000c45340258006120a00ec00312fd006e00183248033000cb5140178006083200ac0030415004e00182008023000c0be400f80062f9a006c0030cb50026001813e800f32fc5f581948007000c008800f000e0024035946d048e014403180130882184c305800d092e0b5411b95e90ec60a6c3f38b0f030e083c15e88e908e2455c14091bc80271064003400d8022103401a4009800e000c008800f00120b5403c84b1094e275c0aa803d001a02e4009934108320072009c2d5000600ec30882ab1bba09dc38d8cfe801b0044001800f00761844c0d871b26822bcc24b841907650026008800f0076184403c8edb0962129c11b83fb06f60554475830b0012362457980bf1bb90026007801100f212c476d84a702aa0dec11b88eb070e001c00180b93036002438d806e800f000c008800f0076184400980790962129c0208155001a001c76d8009071208dc1bd86cd11d60ed400c4007801e0044009807909620104003800300760b5424b835516e2057c1cd94470156059c220837f1862032c032400d801e00440098079094e001c001803b0c2210b400e800d3146257416a92e480270044028801500d6001c001800f00c6125c1c482d502f257a438c4007802200c4008800f05f601040098027000e01e406480c1000600ecc0d837102ce3e6c38d817903821d041c4812714b23b6c185813312d62f6c6c981b08027001c00180110076184400980092672606a009c01100761844216809b0039001e0018011001e0bec02080790026032401d86111b12001c10286cd07060e249f48441189609b41f38c230022003c17d80410d9a) (ReplayFast.packedGroup 5 0x2e032801b00120044017803f17fa009c0fa894d12a2300c8dd8739039e047c005973c805f006c585402984320174143827923b1008e0148023004251b401740218012007603280290036008400e803f004e2ff40fc8858803b00cc0108065005200c46d6801c8067008403280290046006c1d58ffb00e600f401381f910b20732018c359008d0086198803100f200cc01b838900620cc42539637004100de019838900620d4c010c02906760194011801b001a009c0d68c770bea01cc4b684ed004240b2019c031066208dcbe680650052008c00d83890616300c0bc8bf701724a82018c0650052008c00d80330086061c2298b7d2fc20dec01b8030806701ac03280290046006c019838906f600ec1eb8048807700a40328033003b0e24581824700d6008c000801b07624f5c01e800d004e07e400e81cd28ce326406f85f312ca127c399807101d21f0c79f401d804e07e401e801d00d64544be995b110a61c141e7880d0d0e5c941e28039007656fc75f924280930cec01e800d004e06b463b8c710bea262402482bb00c25b4c9bf86af1e5a16dc31c8136809300f40d6987d18ed00ce1bd80650052003412393d7007e01ac011801b0576009c05c8bf103ea2ff40fc8e232e0a5f4c03088550e0221ec1b988910c01004e0398075002500be00d8225137100a6006801b007a006c017822706fe006c65b81af0e725f4cb82802900e6250c3808853109e21541e782e11936203441e876f10f61eac01c81f1018a0fbc031981707e232c42ab87d71216137431f402f996e08ac0d7402d92761a6200fc001003d00a603995b080430f3c01d401b801a003e00483ab0032006c007802109f9003e16180070cfa00b40078029075e0ec4036837b012633ac1a98807142500a6007801930360004014804f1a5d00a600380230002005401f83cf086e00bc1e2842d09b60e241bd83870052434413d82e3090900be01f802307d6203c406885510f24afc1c4803f18c6620c0cc402d80f20dd40038023000237aa011c67d00a1003e032800e8043585c003400f93ba564416282c3001251b458183b112ca03a41b780390375001e0048023001e0c2c010800f00da0eac003874700021a8435285670cd219aca08842d00b2001c1d586a50e8e000435086690cd600842b39411001e01b45128163085a136c00a823b033a0e8400c8033001a606c151881b027a0e240164021801e0ebc1d580070e8e013407f400f875e0eac0038023001e0c341b480970ad9003e0118021001e0eac003874700f21a440fb951280430ebc003800f009a51b200fc5750029003e0078007004200041bd8655070e))) (q (ReplayFast.packedGroup 4 0x3c0f54015802e003415d801f000a050c00a401f8012003415d838706f60e240078c03004e2fc488f8bfd0c9622449bf401d802e107400f8009075e002c0268022802b00140b3801d002a032200fc00d05760014c0d81671bca007a008c2f905fe0c0400483af06f60044011401f803a0054086401d800a0a1c1428fe1112240ca008c009001a24b42b68067058e004200ac00502ce0a2495b889124550046002883f185e002a003c02d000b001400f8187061603b40114005805200240088005001600ac00e400580360014004801f02c6004415287a10fba00741d0867d070e0d2c0448046800b007c010801100024b6c08782550f421f7400f816300d619f4360800700120e841c387470696001409383e11992011c01780150172070a017c127036a4aa200fc011001500567f280e9002a10ec00f817712c900ae0228e47031a0132014d46d06ba008a008c0350052003416383b11152016ca3683590022091c74482a100562594011805b17c60d644fc8083008229dc02b402b80fa008a014d46d06b200ac00883750aa22c441d8800d057622440118029048e643416282c315ee050400a4011a8da0dd403583c52bd60114004823706b20e1c1bd8005050e09e45d08551162200349bc82bb0f362244402802927d2481448884b3022d) (q (ReplayFast.packedGroup 3 0x240018387000a606c00384a5297a0032003c011007900160048027001602e48dd8237009a001c00783e90009000e00483870e8e51b40c3802b048e2c0c25280132c120104348801715ee1404001801e802700243a3894f0d4219a4b89401180261644008400d801a0062010c3050c850036027800c803f00e4006401da33e0032000c00123710066000919c802f00049f9401580024712008c0011f79003e0008fba800f00048d14005a39600060008005002e01e4004800d07620ebc00e801500da003cc0d800700320b241639639041e108402b400f80220024036830d0c6e0dec1d78005001a002c0c982630712) (ReplayFast.packedGroup 1 0x241d5801b000613f400e8001004a0052000c009046e60543a38101009a226c02080210001000e00483890046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37665 : (runProg 6 (evenMask 217) (s37665,get4 s37665 0) p37665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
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
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h82 h84 h86 h88 h90 h94 h100 h102 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37665 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z6842,(R u1 Z4 1)⟩,⟨(R u79 Z743 79),Z4472,(R Z7367 u116 116),(R u79 Z743 79)⟩,⟨(R u102 Z1900 102),(R (R Z5206 u84 84) u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6108,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3832,Z6945,(R (R Z191 u84 84) u100 100)⟩,⟨Z979,(R Z4735 u86 86),Z7646,Z979⟩,⟨Z2203,(R (R Z5356 u86 86) u106 106),Z2203,Z2203⟩,⟨Z3082,Z6272,Z3082,Z3082⟩⟩,⟨⟨Z406,Z4062,Z7080,Z406⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4915,(R Z7812 u116 116),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5650,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),(R Z6560 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z602,(R Z4252 u84 84),(R (R Z7222 u44 44) u82 82),Z602⟩,⟨(R u94 (R u90 Z1532 90) 94),(R Z5060 u84 84),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R Z2645 u116 116),Z5872,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3433,(R Z6714 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,(R Z6871 u116 116),(R u65 Z29 65)⟩,⟨(R u15 Z762 15),Z4534,Z7425,(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5245 u84 84),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2932 49),(R Z6159 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,Z3875,Z6981,Z247⟩,⟨Z1063,(R Z4771 u84 84),(R Z7673 u44 44),Z1063⟩,⟨Z2240,(R (R (R Z5399 u86 86) u106 106) u112 112),Z2240,Z2240⟩,⟨(R Z3119 u116 116),Z6316,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z470,(R Z4128 u86 86),(R Z7132 u44 44),Z470⟩,⟨Z1381,(R Z4939 u86 86),(R Z7845 u44 44),Z1381⟩,⟨(R u49 Z2511 49),(R (R Z5734 u106 106) u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),Z6596,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4294 u86 86),(R (R Z7252 u44 44) u82 82),(R u15 Z621 15)⟩,⟨Z1606,(R Z5082 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2731 113),Z5991,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3493,(R Z6743 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R Z6896 u44 44),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4644,(R (R Z7480 u44 44) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5285 u84 84) u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z2987 u26 26),(R Z6199 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z294 u86 86),Z3976,Z7026,(R Z294 u86 86)⟩,⟨(R u88 Z1156 88),(R Z4806 u106 106),Z7739,(R u88 Z1156 88)⟩,⟨Z2326,(R Z5439 u112 112),Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z6453,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,Z4172,(R Z7166 u44 44),Z512⟩,⟨Z1412,Z4988,Z1412,Z1412⟩,⟨(R u113 Z2536 113),(R Z5820 u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R Z6656 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z689,Z4338,(R Z7282 u82 82),Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5145,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2776 u38 38),Z6023,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3538,(R Z6763 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R Z6916 u82 82),(R u65 Z127 65)⟩,⟨Z937,(R Z4694 u112 112),Z7603,Z937⟩,⟨(R Z2131 u106 106),(R (R Z5308 u84 84) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6232 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z349,(R Z4022 u106 106),(R Z7045 u82 82),Z349⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4890 u112 112),(R Z7782 u44 44),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2352,(R Z5594 u112 112),Z2352,Z2352⟩,⟨(R u94 Z3212 94),Z6487,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z562,(R Z4211 u84 84),(R Z7187 u82 82),Z562⟩,⟨(R Z1445 u84 84),(R Z5037 u106 106),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2572 113),(R Z5850 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,(R Z6688 u44 44),Z3372,Z3372⟩⟩,⟨⟨(R u94 Z716 94),Z4424,Z7330,(R u94 Z716 94)⟩,⟨Z1817,(R Z5187 u112 112),Z1817,Z1817⟩,⟨(R u63 Z2826 63),Z6068,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3589,(R Z6790 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z6846,(R u1 Z15 1)⟩,⟨(R u79 Z747 79),Z4496,Z7386,(R u79 Z747 79)⟩,⟨Z1923,(R (R Z5215 u84 84) u106 106),Z1923,Z1923⟩,⟨(R u88 Z2889 88),Z6131,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z200 1),Z3854,Z6965,(R u1 Z200 1)⟩,⟨Z986,Z4748,Z7650,Z986⟩,⟨Z2217,(R (R Z5366 u86 86) u106 106),Z2217,Z2217⟩,⟨(R Z3094 u44 44),Z6278,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4092,Z7108,(R u1 Z426 1)⟩,⟨(R u90 Z1330 90),Z4920,(R Z7833 u44 44),(R u90 Z1330 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5661,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z6568,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z607,(R Z4263 u86 86),(R Z7226 u82 82),Z607⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5067 u84 84),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2658,Z5956,Z2658,Z2658⟩,⟨Z3452,Z6721,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3701,(R Z6876 u44 44),(R u65 Z34 65)⟩,⟨(R u15 Z766 15),(R Z4540 u112 112),Z7430,(R u15 Z766 15)⟩,⟨(R u102 Z1969 102),(R (R Z5254 u84 84) u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2947 113),Z6166,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z259,Z3879,Z6997,Z259⟩,⟨(R Z1071 u86 86),(R (R Z4777 u84 84) u106 106),Z7677,(R Z1071 u86 86)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R Z5404 u86 86) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨(R Z3123 u116 116),(R Z6338 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z482 u26 26),Z4140,Z7141,(R Z482 u26 26)⟩,⟨Z1389,(R (R Z4948 u86 86) u112 112),(R Z7849 u116 116),Z1389⟩,⟨(R u49 Z2524 49),Z5740,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z6608,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z645 79),(R Z4301 u86 86),(R Z7256 u82 82),(R u79 Z645 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5086 u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2743 113),Z5996,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3500,Z6747,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3747,Z6900,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4656 u106 106),Z7484,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5291 u84 84),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R Z2991 u26 26),(R Z6211 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3986 u86 86),(R Z7030 u44 44),(R u15 Z308 15)⟩,⟨(R u88 Z1162 88),Z4838,Z7755,(R u88 Z1162 88)⟩,⟨Z2338,Z5462,Z2338,Z2338⟩,⟨Z3175,Z6460,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z519 15),Z4186,(R Z7170 u116 116),(R u15 Z519 15)⟩,⟨(R Z1418 u26 26),(R Z4995 u106 106),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2540 113),(R Z5833 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3299 127),(R Z6664 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4346,(R (R Z7286 u44 44) u82 82),(R Z697 u30 30)⟩,⟨(R Z1737 u38 38),(R Z5168 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2782 102),Z6031,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3553,Z6770,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z139,Z3810,Z6923,Z139⟩,⟨Z960,Z4706,Z7621,Z960⟩,⟨Z2141,(R Z5312 u84 84),Z2141,Z2141⟩,⟨(R u127 Z3045 127),Z6244,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4032,(R (R Z7050 u82 82) u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨Z1247,(R Z4899 u112 112),(R Z7789 u44 44),Z1247⟩,⟨Z2360,Z5605,Z2360,Z2360⟩,⟨(R u94 Z3216 94),Z6535,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z579,(R (R Z4226 u84 84) u106 106),(R Z7193 u82 82),Z579⟩,⟨(R u94 Z1478 94),(R Z5041 u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2594,(R Z5857 u112 112),Z2594,Z2594⟩,⟨Z3392,Z6695,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z727 15),Z4440,Z7337,(R u15 Z727 15)⟩,⟨(R u36 Z1834 36),Z5191,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2841 127),(R Z6083 u44 44),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3596,(R Z6813 u44 44),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R Z6853 u116 116),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z4508,(R Z7391 u44 44),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5221 u84 84),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6139,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z225 65),Z3861,Z6972,(R u65 Z225 65)⟩,⟨Z1023,Z4757,Z7656,Z1023⟩,⟨Z2224,(R Z5370 u86 86),Z2224,Z2224⟩,⟨Z3100,Z6286,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z446 65),Z4100,(R Z7113 u44 44),(R u65 Z446 65)⟩,⟨Z1343,(R Z4925 u84 84),(R Z7837 u116 116),Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5702 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),Z6580,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z611,(R Z4272 u86 86),(R Z7232 u82 82),Z611⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5071 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u36 Z2666 36),(R Z5963 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3458,(R Z6728 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,Z6880,(R u1 Z38 1)⟩,⟨(R u79 Z786 79),Z4550,Z7444,(R u79 Z786 79)⟩,⟨Z1989,(R Z5260 u84 84),Z1989,Z1989⟩,⟨(R u113 Z2956 113),(R Z6172 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3884,(R Z7004 u44 44),(R Z270 u38 38)⟩,⟨Z1082,(R Z4782 u84 84),(R Z7682 u116 116),Z1082⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R Z5410 u86 86),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3137 63),Z6416,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z486,Z4148,(R Z7158 u44 44),Z486⟩,⟨Z1394,Z4958,Z1394,Z1394⟩,⟨(R u113 Z2528 113),(R Z5747 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z6616,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4310 u86 86),(R Z7263 u82 82),(R u79 Z656 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5120 u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2753,Z6008,Z2753,Z2753⟩,⟨Z3514,(R Z6752 u82 82),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z6905 u82 82),(R u1 Z91 1)⟩,⟨(R Z886 u26 26),(R Z4664 u106 106),Z7488,(R Z886 u26 26)⟩,⟨Z2104,(R (R Z5295 u84 84) u106 106),Z2104,Z2104⟩,⟨Z3002,(R Z6219 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z328 79),Z4000,(R Z7034 u116 116),(R u79 Z328 79)⟩,⟨Z1181,Z4857,(R (R Z7760 u44 44) u116 116),Z1181⟩,⟨Z2342,(R (R Z5490 u106 106) u112 112),Z2342,Z2342⟩,⟨Z3198,(R Z6474 u44 44),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4191 u84 84) u86 86),(R Z7175 u82 82),(R u79 Z543 79)⟩,⟨(R u90 Z1424 90),(R Z5008 u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2544 49),(R Z5842 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,Z6672,Z3320,Z3320⟩⟩,⟨⟨(R u94 Z705 94),(R Z4356 u112 112),(R (R Z7290 u82 82) u116 116),(R u94 Z705 94)⟩,⟨(R u36 Z1770 36),(R Z5175 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2801 u86 86),Z6040,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3561,(R Z6776 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3817,Z6930,(R u36 Z159 36)⟩,⟨(R Z965 u84 84),(R Z4716 u112 112),(R Z7626 u44 44),(R Z965 u84 84)⟩,⟨Z2145,(R Z5340 u86 86),Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z6255,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4044,Z7058,(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1260 u26 26),Z4903,(R Z7794 u116 116),(R Z1260 u26 26)⟩,⟨(R Z2369 u38 38),(R Z5633 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u94 Z3222 94),Z6547,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4240 u84 84) u112 112),(R Z7198 u82 82),(R Z589 u44 44)⟩,⟨(R u94 Z1482 94),(R Z5047 u112 112),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2598 49),(R Z5863 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,(R Z6702 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z732 15),(R Z4454 u112 112),Z7341,(R u15 Z732 15)⟩,⟨Z1871,(R (R Z5196 u84 84) u86 86),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z6090 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3616,Z6820,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,Z6861,(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z4524,Z7397,(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5240 u84 84) u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2920 49),(R Z6151 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R Z6977 u44 44),(R u65 Z237 65)⟩,⟨Z1038,Z4765,Z7663,Z1038⟩,⟨Z2235,(R (R Z5393 u86 86) u112 112),Z2235,Z2235⟩,⟨Z3110,Z6291,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z452 65),Z4116,Z7117,(R u65 Z452 65)⟩,⟨Z1366,(R (R Z4933 u84 84) u112 112),(R Z7841 u116 116),Z1366⟩,⟨(R Z2478 u40 40),(R Z5728 u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3255 127),(R Z6590 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z615,(R (R Z4287 u86 86) u106 106),(R Z7236 u82 82),Z615⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5076 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2706 49),Z5972,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,Z6736,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,Z6886,(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z4628,Z7459,(R u79 Z792 79)⟩,⟨(R u104 Z2009 104),(R (R Z5264 u84 84) u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2966,(R Z6188 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u102 Z277 102),(R Z3946 u106 106),Z7008,(R u102 Z277 102)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z4792 u86 86) u106 106),(R Z7686 u116 116),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2304,(R (R Z5414 u86 86) u112 112),Z2304,Z2304⟩,⟨(R u127 Z3152 127),(R Z6439 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4163 u106 106),Z7162,(R u90 Z497 90)⟩,⟨Z1402,Z4964,Z1402,Z1402⟩,⟨(R u113 Z2532 113),Z5751,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),Z6623,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4322,(R (R Z7278 u44 44) u82 82),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5140,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2766,Z6016,Z2766,Z2766⟩,⟨Z3524,(R (R Z6759 u44 44) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R (R Z6912 u44 44) u82 82),(R u65 Z116 65)⟩,⟨Z917,(R Z4680 u112 112),(R Z7575 u116 116),Z917⟩,⟨Z2109,(R Z5300 u84 84),Z2109,Z2109⟩,⟨(R Z3012 u106 106),(R (R Z6224 u82 82) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4007,(R Z7038 u82 82),(R u79 Z341 79)⟩,⟨(R u88 Z1228 88),(R (R Z4885 u106 106) u112 112),Z7765,(R u88 Z1228 88)⟩,⟨Z2347,(R Z5503 u112 112),Z2347,Z2347⟩,⟨(R Z3202 u30 30),Z6479,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4202 u84 84),(R (R Z7183 u44 44) u82 82),(R u79 Z551 79)⟩,⟨(R u90 Z1432 90),(R Z5029 u106 106),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2548 49),(R Z5846 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,(R (R Z6680 u44 44) u116 116),Z3325,Z3325⟩⟩,⟨⟨Z710,Z4364,(R Z7304 u116 116),Z710⟩,⟨(R Z1812 u100 100),(R Z5183 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2815 63),Z6056,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3578,Z6783,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z172,Z3828,Z6937,Z172⟩,⟨Z972,Z4728,(R Z7631 u116 116),Z972⟩,⟨Z2155,(R Z5349 u86 86),Z2155,Z2155⟩,⟨(R u127 Z3063 127),Z6262,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4054 u84 84),Z7067,(R u88 Z393 88)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4908,(R Z7808 u44 44),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u102 Z2382 102),(R Z5643 u112 112),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3233 63),Z6555,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z595,(R Z4244 u84 84),(R Z7217 u82 82),Z595⟩,⟨Z1499,(R Z5053 u112 112),Z1499,Z1499⟩,⟨(R u113 Z2633 113),Z5868,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,(R Z6708 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z738 15),Z4464,(R Z7357 u44 44),(R u15 Z738 15)⟩,⟨(R Z1894 u38 38),(R (R Z5202 u84 84) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2860,Z6099,Z2860,Z2860⟩,⟨Z3620,Z6825,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R Z6843 u44 44),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),Z4484,Z7368,(R u79 Z744 79)⟩,⟨(R u102 Z1901 102),(R (R Z5207 u84 84) u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6111,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3842,Z6959,(R (R Z192 u84 84) u100 100)⟩,⟨Z980,Z4740,(R Z7647 u44 44),Z980⟩,⟨(R Z2211 u44 44),(R (R Z5359 u86 86) u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3086,(R Z6274 u44 44),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z408 1),Z4064,Z7081,(R u1 Z408 1)⟩,⟨(R u90 Z1324 90),Z4916,(R Z7815 u116 116),(R u90 Z1324 90)⟩,⟨Z2401,Z5658,Z2401,Z2401⟩,⟨(R u63 Z3239 63),Z6563,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z604,(R Z4254 u86 86),(R Z7223 u82 82),Z604⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5062 u84 84),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2652,Z5890,Z2652,Z2652⟩,⟨Z3434,Z6715,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,Z6873,(R u65 Z30 65)⟩,⟨(R u15 Z763 15),Z4536,Z7426,(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5246 u84 84),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2940 113),(R Z6160 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z249,Z3876,Z6992,Z249⟩,⟨Z1064,(R Z4772 u84 84),Z7674,Z1064⟩,⟨Z2241,(R (R Z5400 u86 86) u106 106),Z2241,Z2241⟩,⟨Z3120,Z6320,Z3120,Z3120⟩⟩,⟨⟨Z472,Z4130,Z7133,Z472⟩,⟨Z1382,(R Z4941 u86 86),(R (R Z7846 u44 44) u116 116),Z1382⟩,⟨(R u49 Z2514 49),(R Z5735 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),Z6599,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4296 u86 86),(R Z7253 u82 82),(R u15 Z622 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5083 u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2733 113),Z5992,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3495,Z6744,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,Z6897,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4648,(R Z7481 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5288 u84 84) u112 112),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2988 u26 26),(R Z6200 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z300,Z3978,(R Z7027 u44 44),Z300⟩,⟨(R u88 Z1158 88),Z4827,Z7740,(R u88 Z1158 88)⟩,⟨Z2327,(R Z5447 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z6455,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4174 u112 112),(R Z7167 u116 116),(R u15 Z513 15)⟩,⟨Z1413,Z4989,Z1413,Z1413⟩,⟨(R u113 Z2537 113),(R Z5824 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),Z6659,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4340,(R (R Z7283 u44 44) u82 82),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5146,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2777 u38 38),Z6024,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3539,Z6764,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,Z6917,(R u65 Z128 65)⟩,⟨Z939,(R Z4696 u112 112),Z7604,Z939⟩,⟨(R Z2133 u106 106),(R (R Z5309 u84 84) u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3031 63),Z6234,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z353,(R Z4024 u106 106),(R Z7047 u82 82),Z353⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4894 u112 112),Z7786,(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2354,Z5600,Z2354,Z2354⟩,⟨(R u94 Z3213 94),Z6488,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z565,(R Z4212 u84 84),(R Z7189 u82 82),Z565⟩,⟨Z1447,(R (R Z5038 u106 106) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2573 113),(R Z5851 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,(R Z6690 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u94 Z717 94),Z4426,Z7331,(R u94 Z717 94)⟩,⟨(R u36 Z1821 36),(R Z5188 u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2834 127),Z6071,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3591,Z6791,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z6847,(R u1 Z18 1)⟩,⟨(R u79 Z748 79),(R Z4498 u112 112),Z7387,(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5218 u84 84) u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6132,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3858,(R Z6966 u44 44),(R u1 Z201 1)⟩,⟨Z990,Z4750,Z7651,Z990⟩,⟨Z2218,(R Z5367 u86 86),Z2218,Z2218⟩,⟨(R Z3095 u44 44),(R Z6282 u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4094 u106 106),Z7109,(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R Z4921 u84 84) u86 86),(R (R Z7834 u44 44) u116 116),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5689 u106 106) u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z6571,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z608,(R Z4266 u86 86),(R Z7228 u82 82),Z608⟩,⟨(R u94 Z1542 94),(R Z5068 u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u36 Z2659 36),Z5959,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3454,Z6722,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3703,(R Z6877 u44 44),Z35⟩,⟨(R u15 Z767 15),Z4544,(R Z7431 u116 116),(R u15 Z767 15)⟩,⟨(R u102 Z1970 102),(R Z5255 u84 84),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2952 113),Z6168,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z261,Z3880,(R Z6998 u116 116),Z261⟩,⟨(R Z1072 u86 86),(R Z4778 u84 84),(R Z7678 u44 44),(R Z1072 u86 86)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5405 u86 86),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3124,Z6344,Z3124,Z3124⟩⟩,⟨⟨(R Z483 u26 26),Z4142,(R Z7142 u116 116),(R Z483 u26 26)⟩,⟨Z1390,(R Z4949 u86 86),(R Z7850 u116 116),Z1390⟩,⟨(R u113 Z2525 113),(R Z5743 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z6611 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4302 u86 86),(R (R Z7260 u44 44) u82 82),(R u79 Z646 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5087 u86 86),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2744 113),Z5999,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3506,(R Z6748 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R Z6901 u82 82),(R u65 Z70 65)⟩,⟨Z876,(R (R Z4658 u106 106) u112 112),Z7485,Z876⟩,⟨Z2083,(R (R Z5292 u84 84) u106 106),Z2083,Z2083⟩,⟨Z2992,(R Z6212 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z309 15),Z3990,(R Z7031 u116 116),(R u15 Z309 15)⟩,⟨Z1167,Z4846,(R Z7756 u116 116),Z1167⟩,⟨Z2339,(R Z5484 u112 112),Z2339,Z2339⟩,⟨Z3177,Z6463,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z524 15),Z4188,(R Z7171 u116 116),(R u15 Z524 15)⟩,⟨(R Z1420 u26 26),Z4999,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2541,(R Z5834 u112 112),Z2541,Z2541⟩,⟨(R Z3316 u112 112),Z6667,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z702,Z4348,(R (R Z7287 u82 82) u116 116),Z702⟩,⟨(R u102 Z1757 102),(R Z5172 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u102 Z2787 102),Z6032,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3555,Z6773,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z141,Z3813,Z6926,Z141⟩,⟨Z961,Z4708,Z7622,Z961⟩,⟨Z2142,(R Z5316 u86 86),Z2142,Z2142⟩,⟨(R u127 Z3049 127),Z6246,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4034 u112 112),(R Z7051 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1248,(R Z4900 u112 112),(R Z7790 u44 44),Z1248⟩,⟨Z2361,Z5606,Z2361,Z2361⟩,⟨(R u94 Z3218 94),Z6536,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z586,(R Z4232 u84 84),(R Z7194 u82 82),Z586⟩,⟨(R u94 Z1479 94),(R Z5043 u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2595 49),(R Z5858 u112 112),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3393,Z6696,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z728 15),(R Z4444 u106 106),(R Z7338 u44 44),(R u15 Z728 15)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z5192,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u127 Z2846 127),(R Z6084 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3613,(R Z6815 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z6854,(R u65 Z22 65)⟩,⟨(R u79 Z752 79),Z4510,(R Z7392 u116 116),(R u79 Z752 79)⟩,⟨(R u102 Z1955 102),(R Z5235 u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6140,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u65 Z226 65),Z3862,Z6973,(R u65 Z226 65)⟩,⟨Z1025,(R Z4761 u106 106),(R Z7657 u116 116),Z1025⟩,⟨Z2229,(R Z5371 u86 86),Z2229,Z2229⟩,⟨Z3101,Z6287,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z447 65),(R Z4106 u112 112),Z7114,(R u65 Z447 65)⟩,⟨Z1350,(R Z4926 u84 84),Z7838,Z1350⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5704 u112 112),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3252 127),(R Z6584 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z612,(R Z4282 u86 86),(R (R Z7233 u44 44) u82 82),Z612⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5072 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2667 36),(R Z5964 u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3460,Z6729,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R Z6881 u116 116),(R u1 Z39 1)⟩,⟨(R u79 Z787 79),Z4552,(R Z7450 u116 116),(R u79 Z787 79)⟩,⟨(R Z2001 u40 40),(R (R Z5261 u84 84) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6175 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3885,Z7005,(R Z271 u38 38)⟩,⟨Z1083,(R Z4783 u84 84),Z7683,Z1083⟩,⟨Z2295,(R Z5411 u86 86),Z2295,Z2295⟩,⟨(R u63 Z3139 63),Z6428,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u90 Z488 90),Z4160,Z7159,(R u90 Z488 90)⟩,⟨Z1399,(R Z4959 u106 106),Z1399,Z1399⟩,⟨(R u113 Z2529 113),(R Z5748 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z6618 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4312 u86 86),(R Z7264 u82 82),(R u79 Z657 79)⟩,⟨Z1659,(R Z5123 u112 112),Z1659,Z1659⟩,⟨Z2755,(R Z6011 u44 44),Z2755,Z2755⟩,⟨Z3515,(R Z6754 u82 82),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,(R Z6907 u82 82),(R u1 Z92 1)⟩,⟨Z887,(R Z4668 u106 106),Z7568,Z887⟩,⟨Z2105,(R (R Z5296 u84 84) u106 106),Z2105,Z2105⟩,⟨(R u90 Z3004 90),(R Z6220 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4002,(R Z7035 u116 116),(R u79 Z331 79)⟩,⟨(R u88 Z1216 88),Z4858,(R Z7761 u44 44),(R u88 Z1216 88)⟩,⟨Z2343,(R Z5493 u106 106),Z2343,Z2343⟩,⟨(R Z3199 u30 30),(R Z6475 u44 44),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4192 u84 84) u86 86),(R Z7176 u82 82),(R u79 Z544 79)⟩,⟨Z1426,Z5009,Z1426,Z1426⟩,⟨(R u49 Z2545 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3321,(R Z6675 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u94 Z707 94),Z4358,(R (R Z7291 u82 82) u116 116),(R u94 Z707 94)⟩,⟨Z1791,(R Z5176 u106 106),Z1791,Z1791⟩,⟨Z2806,Z6043,Z2806,Z2806⟩,⟨Z3572,Z6777,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3823,Z6931,(R u36 Z160 36)⟩,⟨(R Z966 u84 84),(R Z4718 u112 112),(R Z7627 u116 116),(R Z966 u84 84)⟩,⟨Z2146,(R Z5341 u86 86),Z2146,Z2146⟩,⟨(R u127 Z3057 127),Z6256,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z390,Z4046,Z7062,Z390⟩,⟨(R u90 Z1262 90),(R Z4904 u84 84),(R Z7795 u116 116),(R u90 Z1262 90)⟩,⟨(R Z2370 u38 38),(R (R Z5634 u106 106) u112 112),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u94 Z3223 94),Z6548,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4241 u84 84),(R (R Z7199 u82 82) u116 116),(R Z590 u44 44)⟩,⟨(R u94 Z1483 94),Z5050,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2609 49),(R Z5864 u112 112),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3399,(R Z6703 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z734 15),(R Z4456 u112 112),Z7342,(R u15 Z734 15)⟩,⟨Z1885,(R (R Z5197 u84 84) u86 86),Z1885,Z1885⟩,⟨(R u127 Z2852 127),(R Z6091 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3617,Z6821,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,Z6862,(R u65 Z26 65)⟩,⟨(R u15 Z759 15),(R Z4528 u106 106),Z7411,(R u15 Z759 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5241 u84 84),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2921 49),(R Z6152 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3868,Z6978,(R u65 Z238 65)⟩,⟨Z1044,Z4767,(R Z7664 u116 116),Z1044⟩,⟨Z2236,(R Z5395 u86 86),Z2236,Z2236⟩,⟨Z3113,Z6292,Z3113,Z3113⟩⟩,⟨⟨Z455,Z4120,Z7128,Z455⟩,⟨Z1369,(R Z4934 u84 84),Z7842,Z1369⟩,⟨(R (R Z2479 u40 40) u44 44),Z5730,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3256 127),(R Z6591 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z616,(R (R Z4288 u86 86) u106 106),(R Z7237 u82 82),Z616⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5077 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2707 49),Z5983,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3488,Z6738,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,Z6889,(R u1 Z43 1)⟩,⟨(R Z810 u112 112),Z4632,Z7464,(R Z810 u112 112)⟩,⟨(R u104 Z2010 104),(R Z5265 u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2976,(R Z6195 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u102 Z282 102),Z3950,Z7023,(R u102 Z282 102)⟩,⟨Z1129,(R (R Z4795 u86 86) u112 112),Z7687,Z1129⟩,⟨Z2313,(R Z5415 u86 86),Z2313,Z2313⟩,⟨(R u127 Z3153 127),(R Z6440 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4164 u106 106),(R Z7163 u44 44),(R u90 Z499 90)⟩,⟨Z1403,Z4980,Z1403,Z1403⟩,⟨(R u113 Z2533 113),Z5752,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),Z6624,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,Z4324,(R Z7279 u82 82),Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5141 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,(R Z6018 u116 116),Z2768,Z2768⟩,⟨Z3525,(R Z6760 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R Z6913 u82 82),(R u65 Z117 65)⟩,⟨Z922,Z4684,Z7595,Z922⟩,⟨Z2121,(R Z5302 u84 84),Z2121,Z2121⟩,⟨Z3018,(R Z6227 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),Z4008,(R Z7040 u82 82),(R u79 Z343 79)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4886 u106 106),(R Z7766 u116 116),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2348,(R Z5504 u112 112),Z2348,Z2348⟩,⟨Z3208,Z6480,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),(R Z4204 u84 84),(R Z7184 u82 82),(R u79 Z555 79)⟩,⟨(R u90 Z1433 90),(R Z5032 u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2549 49),(R (R Z5847 u106 106) u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,(R Z6683 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u94 Z711 94),Z4366,Z7305,(R u94 Z711 94)⟩,⟨(R Z1813 u100 100),Z5184,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2820 63),Z6063,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3582,Z6784,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3829,(R Z6941 u44 44),(R Z188 u84 84)⟩,⟨Z973,Z4732,Z7632,Z973⟩,⟨Z2156,(R Z5350 u86 86),Z2156,Z2156⟩,⟨Z3068,Z6263,Z3068,Z3068⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4056 u84 84),Z7070,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1317 90),Z4910,(R (R Z7809 u44 44) u116 116),(R u90 Z1317 90)⟩,⟨(R u102 Z2383 102),(R Z5647 u112 112),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3234 63),Z6556,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z599,(R Z4246 u84 84),(R Z7218 u82 82),Z599⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5054,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2634 113),(R Z5869 u112 112),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,Z6711,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z739 15),Z4466,(R Z7359 u116 116),(R u15 Z739 15)⟩,⟨(R Z1896 u38 38),(R (R Z5203 u84 84) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2870,(R Z6103 u82 82),Z2870,Z2870⟩,⟨Z3632,(R Z6826 u116 116),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,Z6844,(R u1 Z8 1)⟩,⟨(R u79 Z745 79),(R Z4488 u106 106),(R Z7374 u116 116),(R u79 Z745 79)⟩,⟨(R u102 Z1905 102),(R Z5211 u84 84),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6112,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3847,Z6961,(R (R Z193 u84 84) u100 100)⟩,⟨Z984,(R Z4744 u106 106),Z7648,Z984⟩,⟨(R Z2212 u44 44),(R Z5360 u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3089,(R Z6275 u44 44),Z3089,Z3089⟩⟩,⟨⟨(R u1 Z414 1),Z4078,Z7101,(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z4917 u112 112),(R Z7816 u116 116),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5659 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),Z6564,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z605,(R Z4256 u86 86),(R (R Z7224 u82 82) u116 116),Z605⟩,⟨(R u94 Z1536 94),(R Z5065 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u36 Z2655 36),Z5918,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3436,Z6716,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,(R Z6874 u44 44),(R u65 Z31 65)⟩,⟨(R u15 Z764 15),(R Z4538 u112 112),Z7428,(R u15 Z764 15)⟩,⟨(R u102 Z1967 102),(R Z5247 u84 84),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2943 113),Z6163,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z250,Z3877,Z6995,Z250⟩,⟨Z1065,(R Z4773 u84 84),(R Z7675 u116 116),Z1065⟩,⟨Z2278,(R (R Z5401 u86 86) u106 106),Z2278,Z2278⟩,⟨(R Z3121 u116 116),Z6328,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z480 u26 26),Z4132,(R Z7134 u116 116),(R Z480 u26 26)⟩,⟨Z1387,(R Z4944 u86 86),(R (R Z7847 u44 44) u116 116),Z1387⟩,⟨(R u49 Z2515 49),(R Z5736 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z6600,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4298 u86 86) u112 112),(R (R Z7254 u82 82) u116 116),(R u15 Z632 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5084 u86 86) u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2738 113),Z5994,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3496,(R Z6745 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3745,(R Z6898 u116 116),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4652 u106 106),(R Z7482 u44 44),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2066 104),(R Z5289 u84 84),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2989 u26 26),(R Z6203 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3982 u84 84),(R (R Z7028 u44 44) u116 116),(R u15 Z302 15)⟩,⟨(R u88 Z1159 88),(R Z4834 u112 112),Z7747,(R u88 Z1159 88)⟩,⟨Z2328,(R Z5457 u106 106),Z2328,Z2328⟩,⟨(R u127 Z3165 127),Z6456,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4176 u112 112),Z7168,(R u15 Z517 15)⟩,⟨Z1414,Z4990,Z1414,Z1414⟩,⟨(R u113 Z2538 113),(R Z5828 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),Z6660,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4342 u106 106),(R (R (R Z7284 u44 44) u82 82) u116 116),(R Z695 u30 30)⟩,⟨Z1712,Z5147,Z1712,Z1712⟩,⟨(R Z2778 u38 38),Z6027,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3542,Z6767,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,Z6920,(R u65 Z129 65)⟩,⟨Z940,Z4700,Z7611,Z940⟩,⟨(R Z2134 u106 106),(R Z5310 u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3036 63),Z6236,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4028,(R (R Z7048 u44 44) u82 82),(R Z374 u24 24)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4897,(R Z7787 u44 44),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2355,(R Z5601 u106 106),Z2355,Z2355⟩,⟨Z3214,Z6491,Z3214,Z3214⟩⟩,⟨⟨Z567,(R Z4222 u84 84),(R Z7190 u82 82),Z567⟩,⟨(R Z1470 u30 30),(R Z5039 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2575 113),(R Z5852 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3378,(R Z6691 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z719,Z4428,Z7333,Z719⟩,⟨(R u36 Z1822 36),(R Z5189 u112 112),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2837 127),Z6072,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3593,Z6809,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R Z6851 u44 44),(R u65 Z19 65)⟩,⟨(R u79 Z749 79),(R Z4500 u112 112),(R (R Z7389 u44 44) u116 116),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5219 u84 84),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u104 Z2899 104),Z6135,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u1 Z213 1),Z3859,(R Z6968 u116 116),(R u1 Z213 1)⟩,⟨(R Z995 u24 24),(R Z4751 u84 84),Z7652,(R Z995 u24 24)⟩,⟨Z2219,(R Z5368 u86 86),Z2219,Z2219⟩,⟨(R Z3096 u44 44),(R Z6283 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4096 u106 106),Z7110,(R u65 Z437 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z4922 u84 84),(R Z7835 u44 44),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5694 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),Z6572,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z609,(R Z4268 u86 86),(R Z7229 u82 82),Z609⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R Z5069 u84 84) u112 112),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u36 Z2664 36),Z5960,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3455,(R Z6726 u44 44),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,(R Z6878 u116 116),(R u1 Z36 1)⟩,⟨(R u15 Z768 15),Z4546,Z7432,(R u15 Z768 15)⟩,⟨(R u102 Z1975 102),(R Z5256 u84 84),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2953 113),(R Z6170 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z268,Z3881,Z6999,Z268⟩,⟨(R Z1074 u86 86),(R (R Z4780 u84 84) u112 112),(R (R Z7679 u44 44) u116 116),(R Z1074 u86 86)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5406 u86 86),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u63 Z3127 63),Z6411,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4144,Z7144,(R Z484 u26 26)⟩,⟨Z1392,(R Z4950 u86 86),Z7851,Z1392⟩,⟨(R u113 Z2526 113),Z5744,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z6612 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4303 u86 86),(R Z7261 u82 82),(R u79 Z647 79)⟩,⟨(R u94 Z1645 94),(R Z5095 u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2745 113),Z6000,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3510,(R Z6749 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3756,(R Z6902 u82 82),(R Z87 u82 82)⟩,⟨Z877,(R (R Z4660 u106 106) u112 112),(R Z7486 u116 116),Z877⟩,⟨Z2084,(R (R Z5293 u84 84) u106 106),Z2084,Z2084⟩,⟨(R u90 Z2995 90),(R (R Z6215 u44 44) u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z317 15),Z3992,Z7032,(R u15 Z317 15)⟩,⟨Z1168,Z4854,Z7758,Z1168⟩,⟨Z2340,Z5485,Z2340,Z2340⟩,⟨Z3182,Z6464,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4189 u84 84) u86 86),Z7172,(R u15 Z531 15)⟩,⟨(R u90 Z1421 90),Z5004,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2542 49),Z5835,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,Z6668,Z3317,Z3317⟩⟩,⟨⟨(R u94 Z703 94),Z4352,(R Z7288 u82 82),(R u94 Z703 94)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5173 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u102 Z2793 102),(R Z6035 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3559,(R Z6774 u44 44),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3814,(R Z6927 u44 44),(R u36 Z157 36)⟩,⟨Z962,(R Z4710 u112 112),(R (R Z7624 u44 44) u116 116),Z962⟩,⟨Z2143,(R Z5319 u86 86),Z2143,Z2143⟩,⟨(R u127 Z3050 127),Z6248,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4036 u112 112),(R Z7052 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1256 u26 26),Z4901,(R Z7791 u116 116),(R Z1256 u26 26)⟩,⟨Z2364,Z5607,Z2364,Z2364⟩,⟨(R u94 Z3219 94),Z6539,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4236 u84 84),(R Z7196 u82 82),(R Z587 u44 44)⟩,⟨(R u94 Z1480 94),Z5044,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2596 49),(R Z5859 u112 112),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3394,Z6699,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z730 15),Z4450,Z7339,(R u15 Z730 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R Z5193 u84 84) u86 86),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u127 Z2847 127),Z6087,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3614,Z6817,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z6855,(R u65 Z23 65)⟩,⟨(R u79 Z753 79),Z4512,(R Z7395 u116 116),(R u79 Z753 79)⟩,⟨(R u102 Z1956 102),(R Z5236 u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2912,Z6147,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z227 65),Z3863,Z6974,(R u65 Z227 65)⟩,⟨Z1031,Z4763,Z7658,Z1031⟩,⟨Z2230,(R Z5372 u86 86),Z2230,Z2230⟩,⟨Z3107,Z6288,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z449 65),(R Z4108 u112 112),(R Z7115 u116 116),(R u65 Z449 65)⟩,⟨Z1356,(R Z4929 u84 84),Z7839,Z1356⟩,⟨(R (R Z2476 u40 40) u44 44),Z5705,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),Z6587,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z613,(R Z4284 u86 86),(R Z7234 u82 82),Z613⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5073 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2669,Z5966,Z2669,Z2669⟩,⟨Z3462,(R Z6731 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R Z6882 u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z789 79),(R Z4622 u106 106),Z7451,(R u79 Z789 79)⟩,⟨(R Z2002 u40 40),(R Z5262 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2961,(R Z6176 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z272 u38 38),Z3886,(R Z7006 u116 116),(R Z272 u38 38)⟩,⟨Z1086,(R Z4786 u86 86),Z7684,Z1086⟩,⟨Z2300,(R (R Z5412 u86 86) u112 112),Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z6432 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4161 u106 106),(R Z7160 u116 116),(R u90 Z491 90)⟩,⟨Z1400,(R Z4962 u112 112),Z1400,Z1400⟩,⟨(R u113 Z2530 113),(R Z5749 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),(R Z6619 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4318,(R Z7268 u82 82),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5125,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2757,(R Z6012 u44 44),Z2757,Z2757⟩,⟨Z3517,(R Z6755 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R Z6908 u82 82),(R u1 Z104 1)⟩,⟨(R Z888 u26 26),(R Z4672 u106 106),Z7572,(R Z888 u26 26)⟩,⟨Z2107,(R (R Z5297 u84 84) u106 106),Z2107,Z2107⟩,⟨(R u90 Z3006 90),(R (R Z6222 u82 82) u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4004,Z7036,(R u79 Z334 79)⟩,⟨(R u88 Z1217 88),(R Z4879 u112 112),(R Z7762 u44 44),(R u88 Z1217 88)⟩,⟨Z2344,(R Z5495 u112 112),Z2344,Z2344⟩,⟨(R Z3200 u30 30),(R Z6476 u44 44),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4194 u84 84),(R Z7178 u82 82),(R u79 Z545 79)⟩,⟨Z1427,Z5010,Z1427,Z1427⟩,⟨(R u49 Z2546 49),(R Z5844 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3323,(R Z6676 u44 44),Z3323,Z3323⟩⟩,⟨⟨Z708,Z4360,(R Z7292 u82 82),Z708⟩,⟨Z1809,(R Z5177 u106 106),Z1809,Z1809⟩,⟨(R u63 Z2811 63),Z6051,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3574,Z6778,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3826,Z6934,(R u36 Z161 36)⟩,⟨(R Z967 u84 84),(R Z4720 u112 112),Z7629,(R Z967 u84 84)⟩,⟨Z2153,(R (R Z5345 u86 86) u106 106),Z2153,Z2153⟩,⟨(R u127 Z3061 127),Z6258,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4048,(R Z7063 u44 44),(R u88 Z391 88)⟩,⟨(R u90 Z1265 90),(R Z4905 u86 86),Z7796,(R u90 Z1265 90)⟩,⟨(R Z2372 u38 38),(R Z5636 u106 106),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3224,(R Z6551 u44 44),Z3224,Z3224⟩⟩,⟨⟨(R Z591 u44 44),(R Z4242 u84 84),(R Z7201 u82 82),(R Z591 u44 44)⟩,⟨Z1490,(R Z5051 u112 112),Z1490,Z1490⟩,⟨(R u49 Z2610 49),(R Z5865 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R Z6704 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z735 15),Z4460,Z7353,(R u15 Z735 15)⟩,⟨(R Z1892 u38 38),(R (R Z5200 u84 84) u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2855,(R Z6092 u116 116),Z2855,Z2855⟩,⟨Z3618,Z6823,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R Z6869 u44 44),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),Z4530,Z7422,(R u15 Z760 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5243 u84 84) u112 112),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2927 49),Z6155,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R Z6979 u116 116),(R u65 Z239 65)⟩,⟨Z1046,(R (R Z4768 u84 84) u86 86),Z7665,Z1046⟩,⟨Z2237,(R (R Z5397 u86 86) u106 106),Z2237,Z2237⟩,⟨Z3116,Z6304,Z3116,Z3116⟩⟩,⟨⟨Z459,(R Z4122 u84 84),Z7129,Z459⟩,⟨Z1375,(R Z4935 u84 84),(R (R Z7843 u44 44) u116 116),Z1375⟩,⟨(R u49 Z2509 49),Z5731,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R Z6592 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z617,(R Z4290 u86 86),(R Z7248 u82 82),Z617⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5080 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2719 49),Z5984,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3489,Z6739,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z6891,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4634 u112 112),(R Z7476 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2013 104),(R Z5266 u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2977,(R Z6196 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u102 Z288 102),Z3954,(R Z7024 u116 116),(R u102 Z288 102)⟩,⟨(R Z1153 u24 24),(R Z4796 u86 86),(R Z7736 u44 44),(R Z1153 u24 24)⟩,⟨Z2318,(R Z5416 u86 86),Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z6444,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4168,(R (R Z7164 u44 44) u116 116),(R u90 Z502 90)⟩,⟨Z1404,(R Z4984 u106 106),Z1404,Z1404⟩,⟨(R u113 Z2534 113),(R Z5818 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),Z6627,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z671,Z4326,(R (R Z7280 u82 82) u116 116),Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5143,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2771,(R Z6019 u116 116),Z2771,Z2771⟩,⟨Z3528,(R (R Z6761 u82 82) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R (R Z6914 u82 82) u116 116),(R u65 Z118 65)⟩,⟨Z925,Z4688,Z7596,Z925⟩,⟨Z2122,(R (R Z5303 u84 84) u112 112),Z2122,Z2122⟩,⟨(R u63 Z3023 63),(R Z6228 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4018,(R Z7041 u82 82),(R u79 Z344 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4887 u106 106),(R Z7767 u116 116),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2349,Z5506,Z2349,Z2349⟩,⟨Z3209,(R Z6483 u116 116),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),(R Z4208 u84 84),(R (R Z7185 u82 82) u116 116),(R u79 Z556 79)⟩,⟨(R u90 Z1436 90),Z5033,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2550 49),(R (R Z5848 u106 106) u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3328,(R Z6684 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u94 Z713 94),Z4368,Z7320,(R u94 Z713 94)⟩,⟨(R Z1814 u100 100),Z5185,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2823 63),Z6064,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3585,Z6785,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3830,Z6942,(R Z189 u100 100)⟩,⟨Z974,Z4733,Z7643,Z974⟩,⟨(R Z2159 u44 44),(R Z5351 u86 86),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3071,Z6264,Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4058 u86 86),Z7078,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1318 90),Z4913,(R Z7810 u44 44),(R u90 Z1318 90)⟩,⟨Z2384,(R Z5648 u112 112),Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R Z6558 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z600,(R Z4248 u84 84),(R Z7219 u82 82),Z600⟩,⟨(R u94 Z1529 94),(R (R Z5057 u84 84) u86 86),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2635 113),(R Z5870 u112 112),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,Z6712,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z741 15),Z4468,Z7360,(R u15 Z741 15)⟩,⟨Z1897,(R (R (R Z5204 u84 84) u86 86) u112 112),Z1897,Z1897⟩,⟨(R Z2880 u40 40),(R Z6104 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3635,Z6827,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z6845 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z746 79),Z4492,(R Z7385 u116 116),(R u79 Z746 79)⟩,⟨(R u102 Z1906 102),(R Z5214 u84 84),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6123,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z194,Z3848,Z6962,Z194⟩,⟨Z985,(R Z4747 u112 112),(R Z7649 u116 116),Z985⟩,⟨(R Z2214 u44 44),(R Z5365 u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3092 u44 44),(R Z6276 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4080,Z7106,(R u1 Z415 1)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4918,Z7817,(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5660,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),Z6567,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z606,(R Z4262 u86 86),(R Z7225 u82 82),Z606⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z5066 u84 84) u106 106),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u36 Z2657 36),Z5955,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3437,Z6719,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,(R (R Z6875 u44 44) u116 116),(R u65 Z32 65)⟩,⟨(R u15 Z765 15),(R Z4539 u112 112),(R Z7429 u44 44),(R u15 Z765 15)⟩,⟨(R u102 Z1968 102),(R (R Z5251 u84 84) u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2946 113),Z6164,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z258,Z3878,(R Z6996 u44 44),Z258⟩,⟨(R Z1070 u86 86),(R Z4776 u84 84),Z7676,(R Z1070 u86 86)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R Z5402 u86 86) u106 106),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R Z3122 u116 116),Z6336,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z481,Z4138,Z7136,Z481⟩,⟨Z1388,(R (R Z4945 u86 86) u106 106),(R Z7848 u44 44),Z1388⟩,⟨(R u49 Z2518 49),(R Z5737 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z6607,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4300 u86 86) u112 112),(R Z7255 u82 82),(R u15 Z634 15)⟩,⟨(R Z1629 u30 30),(R Z5085 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2739 113),Z5995,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3498,Z6746,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,Z6899,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4654 u106 106),(R Z7483 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5290 u84 84),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2990 u26 26),(R Z6204 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3984 u84 84),(R Z7029 u44 44),(R u15 Z305 15)⟩,⟨(R u88 Z1161 88),Z4836,(R Z7754 u44 44),(R u88 Z1161 88)⟩,⟨Z2331,(R Z5460 u112 112),Z2331,Z2331⟩,⟨(R u127 Z3166 127),Z6459,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4184,Z7169,(R u15 Z518 15)⟩,⟨(R Z1415 u26 26),Z4994,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2539 113),(R Z5832 u112 112),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3297 127),(R Z6663 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4344 u106 106),(R (R Z7285 u44 44) u82 82),(R Z696 u30 30)⟩,⟨(R u36 Z1726 36),(R Z5165 u106 106),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2779 u38 38),Z6028,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3543,Z6769,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,Z6922,(R u65 Z130 65)⟩,⟨Z941,Z4704,(R Z7620 u116 116),Z941⟩,⟨Z2135,(R Z5311 u84 84),Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z6242,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4030,(R Z7049 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1235,(R Z4898 u112 112),(R (R Z7788 u44 44) u116 116),Z1235⟩,⟨Z2358,(R Z5604 u112 112),Z2358,Z2358⟩,⟨Z3215,Z6534,Z3215,Z3215⟩⟩,⟨⟨Z568,(R Z4224 u84 84),(R Z7192 u82 82),Z568⟩,⟨(R Z1471 u30 30),(R Z5040 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z5853 u112 112),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3380,(R Z6692 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z726 15),Z4438,Z7335,(R u15 Z726 15)⟩,⟨(R u36 Z1828 36),Z5190,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2840 127),Z6079,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3595,Z6812,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,Z6852,(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z4504,(R Z7390 u44 44),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5220 u84 84),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u88 Z2900 88),Z6136,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,Z6970,(R u65 Z221 65)⟩,⟨(R Z996 u24 24),(R Z4752 u86 86),(R Z7655 u44 44),(R Z996 u24 24)⟩,⟨Z2223,(R (R Z5369 u86 86) u112 112),Z2223,Z2223⟩,⟨(R Z3097 u44 44),(R Z6284 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4098,Z7112,(R u65 Z441 65)⟩,⟨Z1341,(R Z4924 u84 84),(R Z7836 u44 44),Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5698 u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),Z6579,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z610,(R Z4270 u86 86),(R Z7230 u82 82),Z610⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5070 u84 84),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2665,(R Z5962 u82 82),Z2665,Z2665⟩,⟨Z3456,Z6727,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z6879,(R u1 Z37 1)⟩,⟨(R u79 Z785 79),Z4548,Z7433,(R u79 Z785 79)⟩,⟨Z1977,(R Z5257 u84 84),Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z6171 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3883,Z7000,(R Z269 u38 38)⟩,⟨Z1075,(R Z4781 u84 84),(R Z7680 u44 44),Z1075⟩,⟨(R (R Z2293 u100 100) u112 112),(R (R Z5408 u86 86) u112 112),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R u63 Z3128 63),Z6412,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4146,Z7151,(R Z485 u26 26)⟩,⟨Z1393,(R Z4951 u86 86),(R Z7852 u116 116),Z1393⟩,⟨(R u113 Z2527 113),Z5746,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z6615,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4306 u86 86),(R (R Z7262 u82 82) u116 116),(R u79 Z648 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5116,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2750,Z6007,Z2750,Z2750⟩,⟨Z3512,(R Z6751 u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z6904 u82 82),Z88⟩,⟨(R Z885 u26 26),(R Z4662 u106 106),(R Z7487 u116 116),(R Z885 u26 26)⟩,⟨Z2089,(R (R (R Z5294 u84 84) u106 106) u112 112),Z2089,Z2089⟩,⟨(R u90 Z2998 90),(R (R Z6216 u44 44) u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z320 15),Z3998,Z7033,(R u15 Z320 15)⟩,⟨Z1174,(R Z4855 u112 112),(R Z7759 u44 44),Z1174⟩,⟨Z2341,Z5486,Z2341,Z2341⟩,⟨Z3194,Z6471,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4190 u84 84) u86 86),(R Z7173 u82 82),(R u79 Z539 79)⟩,⟨(R u90 Z1423 90),(R Z5005 u106 106),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2543 49),(R (R Z5839 u106 106) u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z6671,Z3318,Z3318⟩⟩,⟨⟨Z704,(R Z4354 u112 112),(R Z7289 u82 82),Z704⟩,⟨Z1765,(R (R Z5174 u106 106) u112 112),Z1765,Z1765⟩,⟨(R u102 Z2796 102),Z6038,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3560,Z6775,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z158,Z3816,(R Z6929 u116 116),Z158⟩,⟨(R Z964 u84 84),(R Z4712 u112 112),(R Z7625 u44 44),(R Z964 u84 84)⟩,⟨Z2144,(R (R Z5320 u86 86) u106 106),Z2144,Z2144⟩,⟨(R u127 Z3051 127),Z6254,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4040,Z7056,(R u88 Z382 88)⟩,⟨(R Z1259 u26 26),Z4902,Z7793,(R Z1259 u26 26)⟩,⟨Z2367,(R Z5628 u112 112),Z2367,Z2367⟩,⟨(R u94 Z3221 94),Z6540,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4238 u84 84) u112 112),(R (R Z7197 u44 44) u82 82),(R Z588 u44 44)⟩,⟨(R u94 Z1481 94),Z5045,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2597 49),Z5860,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z6700,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z731 15),Z4452,(R Z7340 u116 116),(R u15 Z731 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R Z5195 u84 84) u86 86),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u127 Z2849 127),Z6088,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3615,Z6819,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R Z6860 u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z4522,(R Z7396 u116 116),(R u79 Z755 79)⟩,⟨(R u102 Z1960 102),(R Z5239 u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2914 49),Z6148,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,Z6976,(R u65 Z232 65)⟩,⟨Z1032,(R Z4764 u112 112),(R Z7662 u44 44),Z1032⟩,⟨Z2231,(R (R Z5390 u86 86) u106 106),Z2231,Z2231⟩,⟨Z3109,Z6290,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z450 65),Z4112,Z7116,(R u65 Z450 65)⟩,⟨Z1364,(R (R Z4930 u84 84) u106 106),(R Z7840 u116 116),Z1364⟩,⟨(R Z2477 u44 44),(R Z5725 u106 106),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3254 127),Z6588,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z614,(R (R Z4285 u86 86) u106 106),(R (R Z7235 u82 82) u116 116),Z614⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5075 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,Z5968,Z2700,Z2700⟩,⟨Z3465,Z6733,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R Z6884 u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z790 79),(R Z4624 u106 106),(R Z7458 u116 116),(R u79 Z790 79)⟩,⟨(R u104 Z2004 104),(R Z5263 u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2965,(R Z6184 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z273 u38 38),Z3915,Z7007,(R Z273 u38 38)⟩,⟨Z1095,(R Z4788 u86 86),(R Z7685 u116 116),Z1095⟩,⟨Z2303,(R (R Z5413 u86 86) u112 112),Z2303,Z2303⟩,⟨(R u127 Z3151 127),Z6436,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z496,(R Z4162 u106 106),Z7161,Z496⟩,⟨Z1401,Z4963,Z1401,Z1401⟩,⟨(R u113 Z2531 113),Z5750,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z6620 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4320,(R Z7271 u82 82),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5131 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2764,Z6015,Z2764,Z2764⟩,⟨Z3521,(R Z6756 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R Z6911 u82 82),(R u65 Z115 65)⟩,⟨(R Z889 u26 26),Z4676,Z7574,(R Z889 u26 26)⟩,⟨Z2108,(R (R Z5299 u84 84) u112 112),Z2108,Z2108⟩,⟨(R u90 Z3009 90),(R (R Z6223 u82 82) u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z340 79),Z4006,(R Z7037 u82 82),(R u79 Z340 79)⟩,⟨(R u88 Z1218 88),(R Z4884 u106 106),(R Z7763 u116 116),(R u88 Z1218 88)⟩,⟨Z2345,Z5496,Z2345,Z2345⟩,⟨(R Z3201 u30 30),Z6477,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4196 u84 84),(R Z7182 u82 82),(R u79 Z550 79)⟩,⟨Z1430,Z5011,Z1430,Z1430⟩,⟨(R u49 Z2547 49),(R Z5845 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,(R (R Z6679 u44 44) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u94 Z709 94),Z4362,Z7295,(R u94 Z709 94)⟩,⟨Z1811,(R Z5179 u112 112),Z1811,Z1811⟩,⟨(R u63 Z2814 63),Z6055,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3575,Z6781,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z162,Z3827,Z6936,Z162⟩,⟨Z969,Z4724,(R Z7630 u116 116),Z969⟩,⟨Z2154,(R (R Z5348 u86 86) u112 112),Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z6260,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4052,(R Z7065 u116 116),(R u104 Z392 104)⟩,⟨Z1287,Z4906,Z7807,Z1287⟩,⟨(R Z2373 u38 38),(R Z5637 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3232 63),(R Z6552 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z593,(R Z4243 u84 84),(R Z7215 u82 82),Z593⟩,⟨Z1493,(R Z5052 u112 112),Z1493,Z1493⟩,⟨(R u113 Z2632 113),Z5867,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3415,(R Z6707 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z737 15),Z4462,Z7356,(R u15 Z737 15)⟩,⟨(R Z1893 u38 38),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2859,Z6095,Z2859,Z2859⟩,⟨Z3619,(R Z6824 u44 44),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,Z6870,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),Z4532,Z7424,(R u15 Z761 15)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5244 u84 84),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2929 49),Z6156,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z244,Z3874,Z6980,Z244⟩,⟨Z1048,(R Z4769 u84 84),Z7666,Z1048⟩,⟨Z2238,(R (R Z5398 u86 86) u106 106),Z2238,Z2238⟩,⟨(R Z3118 u116 116),Z6312,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z460,(R Z4126 u86 86),Z7131,Z460⟩,⟨Z1376,(R Z4936 u84 84),(R Z7844 u44 44),Z1376⟩,⟨(R u49 Z2510 49),(R Z5733 u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),Z6595,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z618,(R Z4292 u86 86),(R Z7251 u82 82),Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5081 u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2727 113),Z5990,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3491,Z6742,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z6895,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4636 u112 112),Z7477,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2029,(R Z5267 u84 84),Z2029,Z2029⟩,⟨Z2986,(R Z6198 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u102 Z291 102),Z3966,Z7025,(R u102 Z291 102)⟩,⟨(R Z1154 u24 24),(R Z4797 u86 86),Z7737,(R Z1154 u24 24)⟩,⟨Z2319,(R Z5417 u86 86),Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z6448,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4170,(R Z7165 u44 44),(R Z507 u106 106)⟩,⟨Z1411,(R Z4987 u112 112),Z1411,Z1411⟩,⟨(R u113 Z2535 113),(R (R Z5819 u106 106) u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),Z6628,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z682,Z4328,(R Z7281 u82 82),Z682⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5144 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2774 u38 38),(R Z6020 u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3536,(R Z6762 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,(R Z6915 u82 82),(R u65 Z126 65)⟩,⟨Z926,Z4692,(R Z7602 u116 116),Z926⟩,⟨(R Z2130 u106 106),(R (R Z5307 u84 84) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6231 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4020,(R Z7043 u82 82),(R u79 Z346 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4888 u106 106),Z7768,(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2351,Z5587,Z2351,Z2351⟩,⟨(R u94 Z3210 94),(R Z6484 u116 116),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4210 u84 84),(R Z7186 u82 82),(R u79 Z557 79)⟩,⟨Z1439,Z5034,Z1439,Z1439⟩,⟨(R u49 Z2551 49),(R (R Z5849 u106 106) u112 112),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3352,(R Z6687 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u94 Z714 94),Z4422,(R Z7329 u116 116),(R u94 Z714 94)⟩,⟨(R Z1815 u100 100),Z5186,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2824 63),Z6067,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3586,Z6789,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3831,(R Z6943 u116 116),(R (R Z190 u84 84) u100 100)⟩,⟨Z978,(R Z4734 u84 84),Z7644,Z978⟩,⟨(R Z2162 u44 44),(R Z5352 u86 86),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3080,Z6270,Z3080,Z3080⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4060 u86 86),(R Z7079 u116 116),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4914 u106 106),(R Z7811 u44 44),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u102 Z2394 102),(R Z5649 u112 112),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3237 63),(R Z6559 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z601,(R Z4250 u84 84),(R Z7221 u82 82),Z601⟩,⟨(R u94 Z1530 94),(R Z5058 u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2636 113),(R Z5871 u112 112),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3432,Z6713,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z742 79),Z4470,Z7361,(R u79 Z742 79)⟩,⟨(R u102 Z1899 102),(R (R Z5205 u84 84) u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2881 u24 24),Z6106,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3637,Z6828,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37665 ok37665)
