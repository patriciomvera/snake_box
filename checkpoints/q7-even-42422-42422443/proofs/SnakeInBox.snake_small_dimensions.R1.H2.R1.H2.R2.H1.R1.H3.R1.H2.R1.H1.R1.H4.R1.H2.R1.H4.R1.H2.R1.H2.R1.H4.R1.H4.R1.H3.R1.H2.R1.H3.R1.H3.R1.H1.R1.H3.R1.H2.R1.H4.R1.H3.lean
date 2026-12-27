import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s35322 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 1098986069003108388) (lf 57349)) (node (lf 352291) (lf 7600761199080276983824) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 8043681236124437119030) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 122610043633734) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033385995) (lf 1080971122617221136) (lf 7748479281151949111338) (lf 5033385995)) (node (lf 131954281660560) (lf 900805692213133336) (lf 131954281660560) (lf 131954281660560)) (node (lf 16644776136) (lf 1080977167783460942) (lf 16644776136) (lf 16644776136)) (node (lf 141304224719085) (lf 945832893064970252) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013707411) (lf 131952334995500) (lf 129756868476984) (lf 12013707411)) (node (lf 1548349) (lf 927827290380140572) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 891817739512496148) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 1062926485121990668) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 1080971125838446656) (lf 9002956974950468698186) (lf 86322065875085)) (node (lf 113812943986823) (lf 900822184887795756) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175177957) (lf 134155384815654) (lf 16175177957) (lf 16175177957)) (node (lf 3359035) (lf 9002956945263654748180) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3424633) (lf 129756868476964) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 6715398548333900709904) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 102158438002440724053245970) (lf 864793388674187322) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 70926621122665) (lf 1099000918181838922) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 24740957888517) (lf 109964249595928) (lf 990885383489945642) (lf 24740957888517)) (node (lf 16443220147) (lf 138546786959384) (lf 16443220147) (lf 16443220147)) (node (lf 120410684874907) (lf 9298239994716249522262) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056891) (lf 7231889365801174908940) (lf 1056891) (lf 1056891))) (node (node (lf 85771907383428) (lf 963877534318641198) (lf 909830485801779260) (lf 85771907383428)) (node (lf 139100906021021) (lf 7084387479601361141788) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676933) (lf 105014769303588) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 81367618863124) (lf 3326229) (lf 3326229))) (node (node (lf 6936696433977169445004) (lf 1080977171206242382) (lf 9003074072938827055186) (lf 6936696433977169445004)) (node (lf 119310502125765) (lf 113255335444524) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911023) (lf 1004410480989077554) (lf 16040911023) (lf 16040911023)) (node (lf 3260741) (lf 111055640772644) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1155205) (lf 3441023) (lf 118759872757798) (lf 1155205)) (node (lf 24741897609229) (lf 9297996761853464100880) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 8043681241621995257920) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 134155385634932) (lf 8389615707) (lf 8389615707))) (node (node (lf 3154239499) (lf 837759151358033948) (lf 9002920932959310135346) (lf 3154239499)) (node (lf 93696104730989123407757334) (lf 900825483422728216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 122604942196748) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023663) (lf 118756651499532) (lf 2023663) (lf 2023663))) (node (node (lf 10330428900450345598996) (lf 981891933365026870) (lf 8707755023276515573828) (lf 10330428900450345598996)) (node (lf 11806208975238779568160) (lf 8855337961075482624028) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196222757368004680) (lf 14967046180) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178789) (lf 990873288056438804) (lf 3178789) (lf 3178789))) (node (node (lf 1319063) (lf 981902379597906006) (lf 1319063) (lf 1319063)) (node (lf 15772377291) (lf 819750795330633774) (lf 15772377291) (lf 15772377291)) (node (lf 8255332435) (lf 122610311200824) (lf 8255332435) (lf 8255332435)) (node (lf 3277139) (lf 97860293378084) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355835527) (lf 819744752043212816) (lf 134154915053606) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 8855364976076177129488) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415303) (lf 7896134315027861192776) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 6567707499954620760076) (lf 2072701) (lf 2072701))) (node (node (lf 2214731789) (lf 95668450738220) (lf 1062957271447273528) (lf 2214731789)) (node (lf 94902964506261946789871642) (lf 1080977167783411736) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942187) (lf 1062954524816015372) (lf 942187) (lf 942187)) (node (lf 1056833) (lf 9002893890470824935436) (lf 1056833) (lf 1056833))) (node (node (lf 12550627467) (lf 981891933633462330) (lf 990899677141106756) (lf 12550627467)) (node (lf 1613893) (lf 819750793317302316) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 107764957872166) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 8117450179329202356244) (lf 3359023) (lf 3359023))) (node (node (lf 2214830097) (lf 819734300642705424) (lf 2214830097) (lf 2214830097)) (node (lf 129755929673868) (lf 1135002771931168814) (lf 129755929673868) (lf 129755929673868)) (node (lf 13724936103172250681444) (lf 909834889686761540) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3473761) (lf 6979780644) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548869) (lf 3285391) (lf 108858631045156) (lf 548869)) (node (lf 1315075282931302404) (lf 9297861653864642740240) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 925775) (lf 8043708257722201391158) (lf 925775) (lf 925775)) (node (lf 16712130791) (lf 122608834904134) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403029131) (lf 1135014318145765392) (lf 8707709972986590625834) (lf 10403029131)) (node (lf 11289920815357227327522) (lf 1080949679992307736) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51133398278171) (lf 8855419053356566134862) (lf 51133398278171) (lf 51133398278171)) (node (lf 141304224653501) (lf 1062926485121433612) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12013756563) (lf 138549404860460) (lf 129749620686904) (lf 12013756563)) (node (lf 33539064438813) (lf 1116978477548273692) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 1004418175557320724) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 801722100888141844) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 927851487487967304) (lf 990902975675990090) (lf 121506572230797)) (node (lf 127008023109831) (lf 1135009369000722476) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 882810541734133802) (lf 1957999) (lf 1957999)) (node (lf 3506491) (lf 1098997066267262996) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335435) (lf 3187075) (lf 1098999263142838308) (lf 1335435)) (node (lf 32438747488267) (lf 783705505637187600) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410953375891) (lf 9298023806540972556346) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872496543863466164280) (lf 1004423677276291154) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9887652997285959254020) (lf 117660831105048) (lf 1098971775352242218) (lf 9887652997285959254020)) (node (lf 16376103090) (lf 1080959575597105176) (lf 16376103090) (lf 16376103090)) (node (lf 9224371956933029609626) (lf 14966128703) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 765688909446594572) (lf 1007727) (lf 1007727))) (node (node (lf 3691175943) (lf 1080959575597277230) (lf 118759873118268) (lf 3691175943)) (node (lf 16980091037) (lf 8855274910680699322396) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 12818251812) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 118757188222996) (lf 3375389) (lf 3375389))) (node (node (lf 8117414155484147122316) (lf 1135020366734786638) (lf 134154915053672) (lf 8117414155484147122316)) (node (lf 118760746303684) (lf 119852807913516) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211053) (lf 105015306682418) (lf 7584211053) (lf 7584211053)) (node (lf 3211591) (lf 129749620146212) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 89620667195420) (lf 945863679390810150) (lf 13221601413)) (node (lf 59926403964941) (lf 8043645186436697161744) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327672045589) (lf 927847081992372288) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255266907) (lf 1062972122370768988) (lf 8255266907) (lf 8255266907))) (node (node (lf 5301985295) (lf 927831143905607708) (lf 1062947375842918450) (lf 5301985295)) (node (lf 135252682399894) (lf 1080969471201902616) (lf 135252682399894) (lf 135252682399894)) (node (lf 16980353181) (lf 891817738975625228) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 7231970430594467725324) (lf 1958079) (lf 1958079))) (node (node (lf 1269787) (lf 1135007172595253302) (lf 8117477227315245695044) (lf 1269787)) (node (lf 11806492703664705568800) (lf 7896134290838605381660) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742795) (lf 14966128676) (lf 7315742795) (lf 7315742795)) (node (lf 3309861) (lf 7231970434992514236436) (lf 3309861) (lf 3309861))) (node (node (lf 1269911) (lf 1080983770423492698) (lf 1269911) (lf 1269911)) (node (lf 14832722117) (lf 837765193840148526) (lf 14832722117) (lf 14832722117)) (node (lf 16846332147) (lf 882810542942093372) (lf 16846332147) (lf 16846332147)) (node (lf 3408215) (lf 118759201587236) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1187973) (lf 864780748316999696) (lf 8707664936990316838954) (lf 1187973)) (node (lf 16040452239) (lf 1080943082922999824) (lf 16040452239) (lf 16040452239)) (node (lf 135804116066455) (lf 9298086864632337252424) (lf 135804116066455) (lf 135804116066455)) (node (lf 68726792364093) (lf 7748299120674179547148) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1187983) (lf 102265520603180) (lf 108858631045176) (lf 1187983)) (node (lf 103916399648939) (lf 131948912214040) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 105013292859412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 7748542315054057996300) (lf 17249018097) (lf 17249018097))) (node (node (lf 1286173) (lf 1116999922454822970) (lf 9003074065242245660740) (lf 1286173)) (node (lf 11953940565910645915652) (lf 963865983540641836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930605) (lf 111063492804646) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162419) (lf 7748524305053594992660) (lf 3162419) (lf 3162419))) (node (node (lf 4362346521) (lf 927820693310210064) (lf 4362346521) (lf 4362346521)) (node (lf 1695823) (lf 7379535399074901999670) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566740) (lf 118760410701892) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3162467) (lf 118759872757796) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 155659) (lf 3539313) (lf 111057654333476) (lf 155659)) (node (lf 10773348923200854310916) (lf 864770297587662864) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 598033) (lf 1080963973643927606) (lf 598033) (lf 598033)) (node (lf 16577880247) (lf 1004418179181199434) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624270987) (lf 13086588952) (lf 8707746001783609655338) (lf 13624270987)) (node (lf 12282388627) (lf 100059182366744) (lf 12282388627) (lf 12282388627)) (node (lf 12765696388745191374922) (lf 981902372551442516) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 139104664395965) (lf 882782497342275596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1220629) (lf 837765199141748782) (lf 882808888037507132) (lf 1220629)) (node (lf 68723839311917) (lf 8855220867485170778140) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258149) (lf 1004423673115541524) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 891794094777729044) (lf 3375377) (lf 3375377))) (node (node (lf 121506840682645) (lf 1080973872671359048) (lf 9003074068540780544074) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 1080969471201902636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927727) (lf 990896932791222314) (lf 7449927727) (lf 7449927727)) (node (lf 3440961) (lf 1098959680724336660) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 801734195516096550) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 9297942718657935556624) (lf 102816082649227) (lf 102816082649227)) (node (lf 981902380672499858) (lf 8855364999165921312826) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303956283609) (lf 1098993770618060882) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9731940485) (lf 136352529055768) (lf 8117414167024857743410) (lf 9731940485)) (node (lf 1499191) (lf 100061195714584) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 122604942032908) (lf 8389369947) (lf 8389369947)) (node (lf 2105591) (lf 7231925394598193938444) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 1135014320159031342) (lf 9003002003250161090620) (lf 12282159239)) (node (lf 516155) (lf 7600923335263932383260) (lf 516155) (lf 516155)) (node (lf 7986798631) (lf 122608700391460) (lf 7986798631) (lf 7986798631)) (node (lf 3490077) (lf 9002776801278559600660) (lf 3490077) (lf 3490077))) (node (node (lf 270351) (lf 119857706909780) (lf 1099008059235991656) (lf 270351)) (node (lf 12175328519692063694914) (lf 1117010363385823276) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242088) (lf 105015977410616) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162443) (lf 846770192460890148) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764852231) (lf 89619861536784) (lf 1062957271447273510) (lf 4764852231)) (node (lf 59927477723149) (lf 7600959357463881646096) (lf 59927477723149) (lf 59927477723149)) (node (lf 65426781003847) (lf 1080969471202066496) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599003) (lf 129757338239080) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892722831) (lf 963877533110681628) (lf 118759872757816) (lf 13892722831)) (node (lf 66524816023577) (lf 963880277192015896) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 945860934504169484) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 8707709956493916209164) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107127819) (lf 900827140340645946) (lf 972892981386952772) (lf 6107127819)) (node (lf 565315) (lf 1080949679992766492) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 134155384815652) (lf 7181262891) (lf 7181262891)) (node (lf 3227943) (lf 8117414150532183326740) (lf 3227943) (lf 3227943))) (node (node (lf 1237135) (lf 1117024662070427760) (lf 1237135) (lf 1237135)) (node (lf 14832722061) (lf 9150449847353957941294) (lf 14832722061) (lf 14832722061)) (node (lf 16577880243) (lf 1004423675799896124) (lf 16577880243) (lf 16577880243)) (node (lf 3359067) (lf 1098976173398310948) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 927848735286345744) (lf 891806189405798442) (lf 1138699)) (node (lf 1433745) (lf 9298140877041540218896) (lf 1433745) (lf 1433745)) (node (lf 9076798002144061472918) (lf 1135017065582329928) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672121417788) (lf 9002677717688710758412) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1204243) (lf 113260637044780) (lf 111057654333496) (lf 1204243)) (node (lf 138001394393259) (lf 1135024762163740696) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 860280997248581652) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 9002956940865608237068) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 900825489529700416) (lf 990910678565617734) (lf 51131384569877)) (node (lf 1630279) (lf 837769590141796396) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 14497079334) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3309875) (lf 7748542319452104507412) (lf 3309875) (lf 3309875))) (node (node (lf 532513) (lf 1080943082922508304) (lf 532513) (lf 532513)) (node (lf 5302181903) (lf 9297996782744185028662) (lf 5302181903) (lf 5302181903)) (node (lf 139104933028069) (lf 107764958167108) (lf 139104933028069) (lf 139104933028069)) (node (lf 3309923) (lf 1098981670956531748) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 990907372917112868) (lf 1204357)) (node (lf 56628540137479) (lf 981863889644126224) (lf 56628540137479) (lf 56628540137479)) (node (lf 1728595) (lf 9150666024534118629430) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 111063493050442) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7453250302387237781643) (lf 107214597963800) (lf 909820590197129258) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 113254932512792) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 1117012562409111636) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513900345000124) (lf 1062926485121449996) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10182981044251920580612) (lf 927848737299611694) (lf 891816087292264508) (lf 10182981044251920580612)) (node (lf 106115557187741) (lf 7379517370382741323804) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564549) (lf 1098983322371915796) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 990873288056274964) (lf 3490065) (lf 3490065))) (node (node (lf 103914386137229) (lf 113262784577614) (lf 990907373722501202) (lf 103914386137229)) (node (lf 4899528773) (lf 109956800512044) (lf 4899528773) (lf 4899528773)) (node (lf 16175194319) (lf 1062972119015325738) (lf 16175194319) (lf 16175194319)) (node (lf 3547567) (lf 3758407716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 1098976173398310950) (lf 4630618117)) (node (lf 1053937981793255562) (lf 7084387473004291375120) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995625029) (lf 9298276008120105762874) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905708437720) (lf 14967046248) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1171471) (lf 107212853051420) (lf 8707746006181656166450) (lf 1171471)) (node (lf 30239992635415) (lf 102260219002904) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718605853) (lf 1004396184787566604) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 9002812825677532119052) (lf 2056439) (lf 2056439))) (node (node (lf 31337759301653) (lf 900819991971561526) (lf 7748524331441874059332) (lf 31337759301653)) (node (lf 1564859) (lf 9298023790048298139676) (lf 1564859) (lf 1564859)) (node (lf 135255904018630) (lf 122609103093796) (lf 135255904018630) (lf 135255904018630)) (node (lf 3440927) (lf 891794094777892884) (lf 3440927) (lf 3440927))) (node (node (lf 188431) (lf 136350381572180) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 1117024657037197356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 122609103093816) (lf 1990771) (lf 1990771)) (node (lf 3342667) (lf 990885382684229668) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9666409167489918418951) (lf 89619861700624) (lf 111057654333478) (lf 9666409167489918418951)) (node (lf 1433647) (lf 9150485859658302554128) (lf 1433647) (lf 1433647)) (node (lf 1540295949585793046) (lf 9150666030031676768320) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 16846250203) (lf 1099008066416705644) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706439) (lf 1080971123422527516) (lf 945863679390810168) (lf 13892706439)) (node (lf 33539064487979) (lf 1135017065582231576) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 990896930777956364) (lf 876645) (lf 876645)) (node (lf 1056889) (lf 972885281047347212) (lf 1056889) (lf 1056889))) (node (node (lf 12550643867) (lf 107214866645050) (lf 990910678431400004) (lf 12550643867)) (node (lf 1614019) (lf 9298140883638609985564) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 122607492284454) (lf 15906726059) (lf 15906726059)) (node (lf 3244331) (lf 7305793440084505690132) (lf 3244331) (lf 3244331))) (node (node (lf 1826959) (lf 1135043458626453624) (lf 1826959) (lf 1826959)) (node (lf 15906414733) (lf 963865983540953134) (lf 15906414733) (lf 15906414733)) (node (lf 2007157) (lf 1062972120223285308) (lf 2007157) (lf 2007157)) (node (lf 3318163) (lf 111055640920100) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033271307) (lf 963877532305375248) (lf 1062942977796014122) (lf 5033271307)) (node (lf 1581201) (lf 85764859985944) (lf 1581201) (lf 1581201)) (node (lf 14564376776) (lf 9298239987019668127816) (lf 14564376776) (lf 14564376776)) (node (lf 139105067245757) (lf 76969572335628) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3422773267) (lf 117658683621420) (lf 1062964968028782648) (lf 3422773267)) (node (lf 9224227824150620029098) (lf 1135039055815114776) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 105013293023252) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 1098997065730392076) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280084) (lf 105564055699520) (lf 9003002008747719229510) (lf 85837127663781805736280084)) (node (lf 98531217785703672605851654) (lf 1080963973643681836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104396091627) (lf 12818645030) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506487) (lf 972892978165727252) (lf 3506487) (lf 3506487))) (node (node (lf 105563922071696) (lf 6420169578360718196752) (lf 105563922071696) (lf 105563922071696)) (node (lf 1071978770998051014) (lf 8855301946572114755638) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135043461982863588) (lf 1098986074036666436) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3228009) (lf 118760409694244) (lf 3228009) (lf 3228009)))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 945864778902454308) (lf 90117)) (node (lf 417827) (lf 702640712344371216) (lf 417827) (lf 417827)) (node (lf 647241) (lf 8855337975369133785142) (lf 647241) (lf 647241)) (node (lf 7986798647) (lf 990900782491205702) (lf 7986798647) (lf 7986798647))) (node (node (lf 5033517067) (lf 1116982327450206224) (lf 972880885014036522) (lf 5033517067)) (node (lf 1466419) (lf 927827290380009496) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1117005965339295822) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 118756651335692) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161191059) (lf 131954482479148) (lf 134154915053624) (lf 14161191059)) (node (lf 35738222026797) (lf 963856087935975452) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990851) (lf 1004411578487455764) (lf 1990851) (lf 1990851)) (node (lf 3408135) (lf 1098955282677825548) (lf 3408135) (lf 3408135))) (node (node (lf 103914386186389) (lf 1116998271643877440) (lf 990910678834053194) (lf 103914386186389)) (node (lf 127008023060679) (lf 927843783054671916) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980517101) (lf 105014769418282) (lf 16980517101) (lf 16980517101)) (node (lf 3391803) (lf 990910675210174484) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3449251) (lf 134154915053604) (lf 1335431)) (node (lf 1400875) (lf 6862972500923845558288) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 8043645209526441345082) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528306077753) (lf 118761350226002) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9887580933094851559428) (lf 113262784528408) (lf 8707854088174666743850) (lf 9887580933094851559428)) (node (lf 16443138197) (lf 864786790262095896) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956933029675210) (lf 9298239996915272777818) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 7305676342096147333132) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 981891932828155950) (lf 945859282820808764) (lf 1237015)) (node (lf 12953559197) (lf 7379535384781250838556) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 122606955348004) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 846758097832951828) (lf 3375385) (lf 3375385))) (node (node (lf 8117288054694580748428) (lf 1080977173353726030) (lf 120960775422044) (lf 8117288054694580748428)) (node (lf 13490512069) (lf 1080977167783411756) (lf 13490512069) (lf 13490512069)) (node (lf 16040714415) (lf 118760075051058) (lf 16040714415) (lf 16040714415)) (node (lf 3293509) (lf 14495825956) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1220741) (lf 3506559) (lf 990895278289027110) (lf 1220741)) (node (lf 59926403964965) (lf 7379562399781945344016) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135158293) (lf 8855337980866691924032) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 120959097700444) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301723147) (lf 878304192388087836) (lf 1062968271261499442) (lf 5301723147)) (node (lf 104465887019158) (lf 927847081589604376) (lf 104465887019158) (lf 104465887019158)) (node (lf 16980353243) (lf 860290892316508172) (lf 16980353243) (lf 16980353243)) (node (lf 2023647) (lf 76972793724940) (lf 2023647) (lf 2023647))) (node (node (lf 1261038683667218452) (lf 1080963977066709046) (lf 9002902928456405270596) (lf 1261038683667218452)) (node (lf 11806492703664705601592) (lf 9150485866255372320796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044872) (lf 120959097602084) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3195173) (lf 81370840236052) (lf 3195173) (lf 3195173))) (node (node (lf 1319055) (lf 1080981571400237142) (lf 1319055) (lf 1319055)) (node (lf 14698504331) (lf 8043600166933097791534) (lf 14698504331) (lf 14698504331)) (node (lf 8255332403) (lf 12818645048) (lf 8255332403) (lf 8255332403)) (node (lf 3293523) (lf 846774590507466788) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355901063) (lf 878301992559493136) (lf 1099008059235991590) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 9150512881256066826256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441649815) (lf 8043708267617806041160) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366109) (lf 666609714423037964) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1224996691971784716) (lf 100066497314860) (lf 1098986069003108408) (lf 1224996691971784716)) (node (lf 94905178124558541550665770) (lf 1117005965339246616) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876579) (lf 1062972117002059788) (lf 876579) (lf 876579)) (node (lf 17249050873) (lf 972886380558991372) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698111115) (lf 1080966176089964602) (lf 9003002007648207601732) (lf 14698111115)) (node (lf 11953940565910847266882) (lf 864786790262095916) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15772246187) (lf 122608700391462) (lf 15772246187) (lf 15772246187)) (node (lf 3408175) (lf 882786897804951572) (lf 3408175) (lf 3408175))) (node (node (lf 4362346525) (lf 837748699420622864) (lf 4362346525) (lf 4362346525)) (node (lf 129757137682572) (lf 9150666020136072118318) (lf 129757137682572) (lf 129757137682572)) (node (lf 13724936103172250681428) (lf 1004413780731969604) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3490145) (lf 129749620293668) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 90119) (lf 3375473) (lf 1062958370958917668) (lf 90119)) (node (lf 1315106069726666786) (lf 783705503087034384) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 647185) (lf 8855364996966898057270) (lf 647185) (lf 647185)) (node (lf 16712130775) (lf 1062972120894373958) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476770955) (lf 89620666875928) (lf 7305793452179133595690) (lf 11476770955)) (node (lf 11289920813158002606098) (lf 1116978477548142616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626206978123) (lf 9298140911126400680014) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224522429) (lf 1098955282677268492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14161240211) (lf 138551552344108) (lf 134148204068920) (lf 14161240211)) (node (lf 68723570860077) (lf 1134992876326191132) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 118760074805268) (lf 7315726437) (lf 7315726437)) (node (lf 3260685) (lf 81367618846740) (lf 3260685) (lf 3260685))) (node (node (lf 121508719730843) (lf 109962102210632) (lf 9003002010946742485066) (lf 121508719730843)) (node (lf 127007486173319) (lf 900825483422728236) (lf 127007486173319) (lf 127007486173319)) (node (lf 7584211023) (lf 1004410480452206634) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 990873288862040084) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 3219847) (lf 129749620686884) (lf 1597579)) (node (lf 58827831894059) (lf 8043564121643404345360) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605092909203) (lf 8855337977568157040698) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259417144) (lf 115461539561554) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9887652997286160605188) (lf 119859854393368) (lf 9003074050948594499626) (lf 9887652997286160605188)) (node (lf 16376021140) (lf 837769590141796376) (lf 16376021140) (lf 16376021140)) (node (lf 9224371956382669815962) (lf 860268902083624972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 8707628891700623392780) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 1080971124630487086) (lf 1062968271932588092) (lf 5838921751)) (node (lf 1135012671898730652) (lf 9150422815860589019164) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274535) (lf 105015977410596) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 1098959680723795988) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615890572) (lf 1135020368882270286) (lf 1099008065946943596) (lf 8117414157133615890572)) (node (lf 1663051) (lf 131948912214060) (lf 1663051) (lf 1663051)) (node (lf 70926084186217) (lf 122607492726834) (lf 70926084186217) (lf 70926084186217)) (node (lf 3227975) (lf 134148203528228) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 113260637044803) (lf 118760409694246) (lf 13221666949)) (node (lf 33538124849165) (lf 8855301925681393827856) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135043605) (lf 8855365002464456196160) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 1098999268176199772) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956875) (lf 927848736091652124) (lf 1098976173398753330) (lf 9731956875)) (node (lf 35737953558553) (lf 1135012667535654936) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553297944732) (lf 1004411577950584844) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445859000902036996286) (lf 972880883000770572) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3959660571) (lf 1135014320695902262) (lf 909834883848290372) (lf 3959660571)) (node (lf 12953559201) (lf 8043708243428550230044) (lf 12953559201) (lf 12953559201)) (node (lf 7315742763) (lf 129755190755364) (lf 7315742763) (lf 7315742763)) (node (lf 3326245) (lf 7305757411287486660628) (lf 3326245) (lf 3326245))) (node (node (lf 1269903) (lf 1117012567442522202) (lf 1269903) (lf 1269903)) (node (lf 15906463941) (lf 8855274920576303972398) (lf 15906463941) (lf 15906463941)) (node (lf 16443662547) (lf 1004410481660166204) (lf 16443662547) (lf 16443662547)) (node (lf 3424599) (lf 990889780730806308) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1646725) (lf 878307490117713936) (lf 9002812842170206535722) (lf 1646725)) (node (lf 131403384971407) (lf 1116971880478834704) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571270) (lf 981894675970031688) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419804) (lf 972858892767887372) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1187981) (lf 105564055535660) (lf 1062958370958917688) (lf 1187981)) (node (lf 103916399648923) (lf 136347495596056) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 122605478903828) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 909804097522712588) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888187405) (lf 1135009371618508858) (lf 7748542346939895201862) (lf 18143888187405)) (node (lf 15369576645) (lf 981880382318559276) (lf 15369576645) (lf 15369576645)) (node (lf 68726792429613) (lf 122609103093798) (lf 68726792429613) (lf 68726792429613)) (node (lf 3195187) (lf 972886381095862292) (lf 3195187) (lf 3195187))) (node (node (lf 270361) (lf 79170474541072) (lf 270361) (lf 270361)) (node (lf 5302214727) (lf 837769591886659638) (lf 5302214727) (lf 5302214727)) (node (lf 139104933028083) (lf 122610043617348) (lf 139104933028083) (lf 139104933028083)) (node (lf 3195235) (lf 990895278289027108) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178869) (lf 1062960569982205988) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 900799095143497744) (lf 30239724199943) (lf 30239724199943)) (node (lf 7583899665) (lf 1116992771199762486) (lf 7583899665) (lf 7583899665)) (node (lf 16577781975) (lf 118760813355082) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476885643) (lf 95668450738200) (lf 972886382572257322) (lf 11476885643)) (node (lf 16308953267) (lf 102258474057752) (lf 16308953267) (lf 16308953267)) (node (lf 12765696388745191374874) (lf 1080981565829988436) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139104127525053) (lf 891789696731234316) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 46731190542357) (lf 864786796906020910) (lf 8707746011679214305340) (lf 46731190542357)) (node (lf 68723839311901) (lf 9297942725255005323292) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 105013293416468) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 909808493555646484) (lf 3408145) (lf 3408145))) (node (node (lf 103914654638221) (lf 1080973874818842696) (lf 990910679370924114) (lf 103914654638221)) (node (lf 8486466154191170060422) (lf 1116998268757737516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 1004423674591936554) (lf 7449731119) (lf 7449731119)) (node (lf 3473729) (lf 9003074038853966594068) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1089541) (lf 3441021) (lf 93462246801446) (lf 1089541)) (node (lf 129204361715851) (lf 7084369458605781860368) (lf 129204361715851) (lf 129204361715851)) (node (lf 1089988771729391762) (lf 1080966172667183162) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153058410315284696) (lf 1099000918718709842) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10537279629) (lf 138549404860440) (lf 8707709977384637136946) (lf 10537279629)) (node (lf 31339772796967) (lf 1080963973643681816) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 105012756004876) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 972875385442549772) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 837769597188259894) (lf 1062952873401057340) (lf 14429642887)) (node (lf 516151) (lf 864776895999770652) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 108864469516324) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 7231925398996240449556) (lf 3522845) (lf 3522845))) (node (node (lf 221207) (lf 119859854393428) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 1080983764853276716) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194349) (lf 122608163455032) (lf 16175194349) (lf 16175194349)) (node (lf 3195211) (lf 882798990016725028) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617434119) (lf 107212047581200) (lf 1098986069003108390) (lf 2617434119)) (node (lf 11068532865973856059428) (lf 900799095949033488) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1540295949585891398) (lf 1116998268757901376) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16980598971) (lf 134153237332072) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222795) (lf 981874339434151964) (lf 1062952873400696888) (lf 11745222795)) (node (lf 1405189058732695606) (lf 981894675969933336) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1056861) (lf 1004418175020449804) (lf 1056861) (lf 1056861)) (node (lf 1056893) (lf 9002857861673805905932) (lf 1056893) (lf 1056893))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 8117513256112264724548) (lf 6107389979)) (node (lf 581699) (lf 1116978477548601372) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 105014769303590) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 846758100785922068) (lf 3309863) (lf 3309863))) (node (node (lf 1564823) (lf 1135039058432458864) (lf 1564823) (lf 1564823)) (node (lf 15906463885) (lf 900815588623450158) (lf 15906463885) (lf 15906463885)) (node (lf 16846315731) (lf 105015977771068) (lf 16846315731) (lf 16846315731)) (node (lf 3391835) (lf 103358120001572) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006739467) (lf 89619862028304) (lf 909820588183715882) (lf 1006739467)) (node (lf 1974447) (lf 9150666003643397701648) (lf 1974447) (lf 1974447)) (node (lf 9076798001593970114710) (lf 8855401035659521736776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 76968364376076) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3422724115) (lf 113262784528428) (lf 1062960569982206008) (lf 3422724115)) (node (lf 138001394393243) (lf 1080983764853276696) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876131) (lf 1004396185324437524) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 990910674673303564) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 900825483422752832) (lf 118760544206918) (lf 51131384569869)) (node (lf 56630687948871) (lf 864791188308672556) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314407980) (lf 14967046182) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326259) (lf 972888580119150612) (lf 3326259) (lf 3326259))) (node (node (lf 10805813393) (lf 1116971880478343184) (lf 10805813393) (lf 10805813393)) (node (lf 131405532717255) (lf 7379562420672666271798) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582645) (lf 122608700686404) (lf 16980582645) (lf 16980582645)) (node (lf 3342691) (lf 891820483057057828) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335429) (lf 3342709) (lf 115455700910116) (lf 1335429)) (node (lf 10847144912193109418018) (lf 1080943082922672144) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 50033618231379) (lf 9298239977124063477814) (lf 50033618231379) (lf 50033618231379)) (node (lf 2039929) (lf 122609103339594) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 102265520603160) (lf 990910676686569514) (lf 1155085)) (node (lf 133603213598867) (lf 117653515894808) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439131) (lf 1135026961187029076) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 6567806579146423091212) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10182981046450943836164) (lf 95668451049518) (lf 8707755018878469062716) (lf 10182981046450943836164)) (node (lf 139101174472891) (lf 819740899725983772) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564517) (lf 1099000914557960212) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 81370840072212) (lf 3178773) (lf 3178773))) (node (node (lf 121506572181645) (lf 963883583041880142) (lf 9003002015344788996178) (lf 121506572181645)) (node (lf 57729259987013) (lf 1080973869248479276) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943823) (lf 1098983323848310826) (lf 16040943823) (lf 16040943823)) (node (lf 3178821) (lf 103358119854116) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 107756703383590) (lf 2483200005)) (node (lf 1053944578863022218) (lf 7379535378184181071888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045651) (lf 7600959383852160712768) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754200477912) (lf 129756869156972) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1140973575) (lf 783715955829489692) (lf 9002893911361545863218) (lf 1140973575)) (node (lf 65424633258023) (lf 981886979388424216) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369941) (lf 860285394758287372) (lf 8389369941) (lf 8389369941)) (node (lf 2056431) (lf 846753699786588172) (lf 2056431) (lf 2056431))) (node (node (lf 31338296188949) (lf 927848737836482614) (lf 972886384317087812) (lf 31338296188949)) (node (lf 1564855) (lf 7600959364060951412764) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820872) (lf 115461539381284) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473695) (lf 909808493555810324) (lf 3473695) (lf 3473695))) (node (node (lf 516111) (lf 136352529055828) (lf 516111) (lf 516111)) (node (lf 14698537163) (lf 1135039055815114796) (lf 14698537163) (lf 14698537163)) (node (lf 7852679251) (lf 14497079352) (lf 7852679251) (lf 7852679251)) (node (lf 3244369) (lf 93465468026916) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1171591) (lf 107212047745040) (lf 1098993765584617510) (lf 1171591)) (node (lf 25841409253391) (lf 9298059812248247402512) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441748167) (lf 9298239982621621616704) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250171) (lf 666609713080860684) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892968591) (lf 1116999920441557020) (lf 118760409694264) (lf 13892968591)) (node (lf 67624059232299) (lf 113255335444504) (lf 67624059232299) (lf 67624059232299)) (node (lf 942181) (lf 1004423672578670604) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 8117450174931155845132) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698127515) (lf 963872585778118714) (lf 118760409989188) (lf 14698127515)) (node (lf 1630403) (lf 9150666010240467468316) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 12818251814) (lf 16040943819) (lf 16040943819)) (node (lf 3375405) (lf 7453367392674450538516) (lf 3375405) (lf 3375405))) (node (node (lf 8191210140627507527822) (lf 702640708586242064) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906611341) (lf 981880382318870574) (lf 15906611341) (lf 15906611341)) (node (lf 66528306159701) (lf 1099000917242314812) (lf 66528306159701) (lf 66528306159701)) (node (lf 3375457) (lf 115454224302116) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2885804043) (lf 981874338628845584) (lf 1098971775351849002) (lf 2885804043)) (node (lf 1974465) (lf 819740897712504856) (lf 1974465) (lf 1974465)) (node (lf 16644776150) (lf 9298276015816687157320) (lf 16644776150) (lf 16644776150)) (node (lf 139105067180253) (lf 846753699786424332) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5570453523) (lf 117660831105068) (lf 1098993765584617528) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 819740897712635932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 1004406080929234964) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 990868890815528972) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280076) (lf 107215269298240) (lf 9003074066341757288518) (lf 85837127663781805736280076)) (node (lf 98531217821732469624815622) (lf 1116992771199516716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177963) (lf 129755190755366) (lf 16175177963) (lf 16175177963)) (node (lf 3522871) (lf 8117513229723985657876) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 6862891436130552741904) (lf 1335331) (lf 1335331)) (node (lf 999912930287337614) (lf 9150449851752004452406) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 1099000917779185732) (lf 2023543) (lf 2023543)) (node (lf 3309929) (lf 990899676335603748) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3260781) (lf 118760543928356) (lf 155653)) (node (lf 1400995) (lf 8043483056850111528976) (lf 1400995) (lf 1400995)) (node (lf 7583948873) (lf 9150485880549023481910) (lf 7583948873) (lf 7583948873)) (node (lf 7986667575) (lf 1004423676470984774) (lf 7986667575) (lf 7986667575))) (node (node (lf 80396297311661228071944203) (lf 1116999919636250640) (lf 8117414162626811232298) (lf 80396297311661228071944203)) (node (lf 32439284424723) (lf 85767544340504) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398278219) (lf 1135020364117213262) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 990868890009763852) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12013723795) (lf 136350381572140) (lf 120953259130936) (lf 12013723795)) (node (lf 35738222026781) (lf 981870486713892892) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 1004413777510744084) (lf 1990819) (lf 1990819)) (node (lf 3457291) (lf 9003074034455920082956) (lf 3457291) (lf 3457291))) (node (node (lf 121506572230805) (lf 1135012670153392192) (lf 118760812642378) (lf 121506572230805)) (node (lf 118210990497927) (lf 1080966172666970156) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980484325) (lf 860290894329774122) (lf 16980484325) (lf 16980484325)) (node (lf 3440955) (lf 118757188763668) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597575) (lf 3506553) (lf 120953259130916) (lf 1597575)) (node (lf 32438747504683) (lf 7379481334988652527632) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438020456222074355730) (lf 8855301948771138011194) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515496) (lf 122610043732050) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9887652990688889487364) (lf 13086916632) (lf 9003001993354556440618) (lf 9887652990688889487364)) (node (lf 16443220117) (lf 900815587817930776) (lf 16443220117) (lf 16443220117)) (node (lf 8191345281055680184474) (lf 9298276037806919712880) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 972870987395973132) (lf 1056879) (lf 1056879))) (node (node (lf 3691192343) (lf 1080959575597105187) (lf 9002956967253887303740) (lf 3691192343)) (node (lf 16980123837) (lf 7600896313666168111132) (lf 16980123837) (lf 16980123837)) (node (lf 134156258156740) (lf 105015306240036) (lf 134156258156740) (lf 134156258156740)) (node (lf 3424537) (lf 882786895388786708) (lf 3424537) (lf 3424537))) (node (node (lf 8117414157133615939732) (lf 1117005968225271886) (lf 1098999269853921372) (lf 8117414157133615939732)) (node (lf 14564270279) (lf 1117005965339246636) (lf 14564270279) (lf 14564270279)) (node (lf 8855513644349823500462) (lf 990896933328093234) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342661) (lf 120952453382180) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1613957) (lf 3539327) (lf 1062952873400696870) (lf 1613957)) (node (lf 33538124898317) (lf 7600923328666862616592) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327672045637) (lf 9150485886046581620800) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255332443) (lf 122610311299164) (lf 8255332443) (lf 8255332443))) (node (node (lf 3154239495) (lf 864780749122306076) (lf 1098997068280528946) (lf 3154239495)) (node (lf 135252682399922) (lf 105558753935384) (lf 135252682399922) (lf 135252682399922)) (node (lf 14832853149) (lf 882810539720867852) (lf 14832853149) (lf 14832853149)) (node (lf 2023615) (lf 1062926485121597452) (lf 2023615) (lf 2023615))) (node (node (lf 1261038684137005078) (lf 1080971125167358006) (lf 7748542345840383574084) (lf 1261038684137005078)) (node (lf 96718788228421268288241696) (lf 9298059818845317169180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860028488) (lf 122610311200804) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3227941) (lf 1062930883168108564) (lf 3227941) (lf 3227941))) (node (node (lf 1564833) (lf 1135024766928781398) (lf 1564833) (lf 1564833)) (node (lf 129206509461643) (lf 8855256906177794457646) (lf 129206509461643) (lf 129206509461643)) (node (lf 7718199347) (lf 129755190755384) (lf 7718199347) (lf 7718199347)) (node (lf 3424597) (lf 882803388063301668) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1187975) (lf 837759150552727568) (lf 801734195918815274) (lf 1187975)) (node (lf 11745452175) (lf 9298086833846011674640) (lf 11745452175) (lf 11745452175)) (node (lf 135804116164807) (lf 8855365006862502707272) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 6936642381429482881036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9731956877) (lf 100060054863916) (lf 118760543928376) (lf 9731956877)) (node (lf 94905178124558541550665754) (lf 1135020364117164056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942147) (lf 1098983321835044876) (lf 942147) (lf 942147)) (node (lf 17249050865) (lf 891789699013197836) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698373275) (lf 1080971125435793466) (lf 1062957271447568452) (lf 14698373275)) (node (lf 11953940559313576148996) (lf 900815587817930796) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224444023324234301610) (lf 108864469516326) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457327) (lf 8707745989688981749780) (lf 3457327) (lf 3457327))) (node (node (lf 270365) (lf 864770297587499024) (lf 270365) (lf 270365)) (node (lf 1062970471896088716) (lf 9298239972726016966702) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13724918087124272316500) (lf 945863686705791044) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3514795) (lf 134148203675684) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3457393) (lf 1098987168514752548) (lf 155655)) (node (lf 10773348923200854310916) (lf 819734300642869264) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7583948817) (lf 9150512902146787754038) (lf 7583948817) (lf 7583948817)) (node (lf 16712130743) (lf 1098987168514752575) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624254603) (lf 107212852920344) (lf 972885283060613162) (lf 13624254603)) (node (lf 11289920815357025861650) (lf 1134992876326060056) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626072694859) (lf 9150666037728258162766) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664527069) (lf 765688905285812236) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161436819) (lf 819750800632234030) (lf 7305793462074738245692) (lf 14161436819)) (node (lf 68723570860061) (lf 6715398554930970476572) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 122610043224084) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 846758097832935444) (lf 3293453) (lf 3293453))) (node (node (lf 88521223348365) (lf 981894680869027912) (lf 1062960569982451786) (lf 88521223348365)) (node (lf 8486466157489772093634) (lf 927847081589604396) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 1004418177033715754) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 9003001981259928535060) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335443) (lf 3375485) (lf 134148204068900) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 8855220860888101011472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361344659) (lf 9150485882748046737466) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710125199416) (lf 122609640210514) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9731940491) (lf 131954482479128) (lf 118759201636402) (lf 9731940491)) (node (lf 134153036513428) (lf 900819985864507416) (lf 134153036513428) (lf 134153036513428)) (node (lf 1810525) (lf 1004384090159480844) (lf 1810525) (lf 1810525)) (node (lf 14093889000144529899582) (lf 9002776796880513089548) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12282159251) (lf 1116988376039227438) (lf 1098997068951617596) (lf 12282159251)) (node (lf 1564735) (lf 9297996768450533867548) (lf 1564735) (lf 1564735)) (node (lf 7449927751) (lf 122608163455012) (lf 7449927751) (lf 7449927751)) (node (lf 3440925) (lf 6936741465019331723284) (lf 3440925) (lf 3440925))) (node (node (lf 270363) (lf 117660831105108) (lf 1062970465587101788) (lf 270363)) (node (lf 58829979639883) (lf 138546787287084) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194665) (lf 1062972119552196658) (lf 7584194665) (lf 7584194665)) (node (lf 3293511) (lf 801734195516096548) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 119857706909763) (lf 990899676335603750) (lf 1105927)) (node (lf 59927477723173) (lf 9150449830861283524624) (lf 59927477723173) (lf 59927477723173)) (node (lf 12544308438262509879364) (lf 9150512907644345892928) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599027) (lf 1099000919389798492) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956871) (lf 89620667334684) (lf 9003074055346641010738) (lf 9731956871)) (node (lf 66524816023607) (lf 927851479636181016) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 909832137485139980) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 8117414146134136815628) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 864793393975787578) (lf 8707773037675025088580) (lf 6107144219)) (node (lf 17248559293) (lf 8855364982673246896156) (lf 17248559293) (lf 17248559293)) (node (lf 7449960523) (lf 129757338239012) (lf 7449960523) (lf 7449960523)) (node (lf 3162407) (lf 7453331363877431509012) (lf 3162407) (lf 3162407))) (node (node (lf 1564827) (lf 1135026963804553306) (lf 1564827) (lf 1564827)) (node (lf 13624713357) (lf 7379562416274619760686) (lf 13624713357) (lf 13624713357)) (node (lf 16443662515) (lf 1004418178241675324) (lf 16443662515) (lf 16443662515)) (node (lf 3490135) (lf 97863514603556) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1646737) (lf 900827137522073616) (lf 846770192461004842) (lf 1646737)) (node (lf 1071961176664260750) (lf 1134986279256752144) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8191327264458147414166) (lf 1080973869248577608) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419772) (lf 8117234002149041668108) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805715085) (lf 109962102112300) (lf 1098987168514752568) (lf 10805715085)) (node (lf 138001394393267) (lf 138546787287064) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 105013292875796) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 972892977628856332) (lf 17248952513) (lf 17248952513))) (node (node (lf 33537050976269) (lf 1135014320964337722) (lf 9002920943954426413126) (lf 33537050976269)) (node (lf 13490495621) (lf 1080959575597105196) (lf 13490495621) (lf 13490495621)) (node (lf 13429788193594314408036) (lf 115461539381286) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227955) (lf 8117459186528457113620) (lf 3227955) (lf 3227955))) (node (node (lf 4362346513) (lf 963849490866044944) (lf 4362346513) (lf 4362346513)) (node (lf 7449731147) (lf 8855274924974350483510) (lf 7449731147) (lf 7449731147)) (node (lf 16712114419) (lf 990899682979577924) (lf 16712114419) (lf 16712114419)) (node (lf 3228003) (lf 103361072824356) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1106053) (lf 3228021) (lf 1098989367538040868) (lf 1106053)) (node (lf 56628540203047) (lf 927820693310373904) (lf 56628540203047) (lf 56628540203047)) (node (lf 925713) (lf 1135007169977679926) (lf 925713) (lf 925713)) (node (lf 16577781943) (lf 122610043666506) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624369291) (lf 107214061027352) (lf 891806191687614506) (lf 13624369291)) (node (lf 12550824083) (lf 105557411594264) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191309338) (lf 1135024762163740756) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 9445872513900345131228) (lf 118756651352076) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 46730922074117) (lf 900815593925050414) (lf 9002893916859104002108) (lf 46730922074117)) (node (lf 68723570745373) (lf 6863008536317934354460) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693637) (lf 122605479460884) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 945837291111481364) (lf 3440913) (lf 3440913))) (node (node (lf 121506840682637) (lf 113255335444515) (lf 1062968273408983122) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 1135012667535654956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 105014769811498) (lf 16175194347) (lf 16175194347)) (node (lf 3506497) (lf 93461307244580) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 846770192460890150) (lf 1409392645)) (node (lf 837765199679471754) (lf 8855256889685120040976) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1089990970752647314) (lf 1135009369000935482) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 140754200477940) (lf 120960776134748) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10537246853) (lf 138551552344088) (lf 8117450195821876772914) (lf 10537246853)) (node (lf 31339772796951) (lf 864793387331960856) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605909) (lf 122604942049292) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105567) (lf 801717706465624076) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 878304194132918326) (lf 1098981670956892220) (lf 14429905047)) (node (lf 516143) (lf 8855301932278463594524) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 122608834625572) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 846758097833099284) (lf 3359007) (lf 3359007))) (node (node (lf 221199) (lf 131952334995540) (lf 221199) (lf 221199)) (node (lf 12175328513094792527882) (lf 1117012562409111596) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17248952557) (lf 107764957872184) (lf 17248952557) (lf 17248952557)) (node (lf 3244363) (lf 891806189405683748) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4764917767) (lf 734172510832263184) (lf 990900775847247910) (lf 4764917767)) (node (lf 11068532865973856059404) (lf 8043681215233716191248) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1540278906820018198) (lf 1135012667535818816) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16846315739) (lf 134155384815720) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706443) (lf 981891931620196380) (lf 1098981670956531768) (lf 13892706443)) (node (lf 1405189058262908952) (lf 1080973869248479256) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 193522637176864) (lf 118760074739724) (lf 193522637176864) (lf 193522637176864)) (node (lf 8658067521) (lf 7305793435686459179020) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 927848738104918074) (lf 945863680867319876) (lf 10537361555)) (node (lf 614467) (lf 1134992876326518812) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 122606955348006) (lf 16846266603) (lf 16846266603)) (node (lf 3326247) (lf 8707709960891962720276) (lf 3326247) (lf 3326247))) (node (node (lf 1826967) (lf 1135039060579942512) (lf 1826967) (lf 1826967)) (node (lf 15906611397) (lf 9150485876150976970798) (lf 15906611397) (lf 15906611397)) (node (lf 16846315699) (lf 122608163815484) (lf 16846315699) (lf 16846315699)) (node (lf 3490139) (lf 107756703383588) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1812045835) (lf 107212048072720) (lf 118758664765482) (lf 1812045835)) (node (lf 16174817455) (lf 9298239956233342550032) (lf 16174817455) (lf 16174817455)) (node (lf 136903762043081) (lf 9150566955237920948296) (lf 136903762043081) (lf 136903762043081)) (node (lf 139105067245805) (lf 765688905285795852) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5570207763) (lf 10939433004) (lf 118761349333048) (lf 5570207763)) (node (lf 138001260109995) (lf 1135026961187029016) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 860285395295158292) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 118756651892748) (lf 3219847) (lf 3219847))) (node (node (lf 85835946946058649289785356) (lf 927847087293972544) (lf 1062968272603676742) (lf 85835946946058649289785356)) (node (lf 47834057990151) (lf 900819985864507436) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788191944845590572) (lf 120959097602086) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359031) (lf 909808495569223700) (lf 3359031) (lf 3359031))) (node (node (lf 12953329821) (lf 1134986279256260624) (lf 12953329821) (lf 12953329821)) (node (lf 113813078204559) (lf 7600923349557583544374) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114405) (lf 1062957277017636932) (lf 16712114405) (lf 16712114405)) (node (lf 3178857) (lf 909834881834975268) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 120960775323684) (lf 1597573)) (node (lf 10847144907794593103878) (lf 1116971880478507024) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63227623530515) (lf 7379562422871689527354) (lf 63227623530515) (lf 63227623530515)) (node (lf 66528440393833) (lf 1062972121162809418) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 24740152582149) (lf 107214866432024) (lf 118758665158698) (lf 24740152582149)) (node (lf 8929061901273685835922) (lf 131948911886360) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139083) (lf 1117024657037197396) (lf 138003542139083) (lf 138003542139083)) (node (lf 9335178535360133824700) (lf 765688906225369100) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537312403) (lf 107214061338670) (lf 9002902924058358759484) (lf 10537312403)) (node (lf 12685107357) (lf 8855256896282189807644) (lf 12685107357) (lf 12685107357)) (node (lf 6778560549) (lf 12818104356) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 1062930883167944724) (lf 3277077) (lf 3277077))) (node (node (lf 121508719730837) (lf 981897981551394894) (lf 1062964968028962898) (lf 121508719730837)) (node (lf 7047028807) (lf 1117002666804314156) (lf 7047028807) (lf 7047028807)) (node (lf 16040943791) (lf 1099000916034355242) (lf 16040943791) (lf 16040943791)) (node (lf 3195205) (lf 107756703236132) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 14495973414) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 837748701165731856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995624981) (lf 900825484228100160) (lf 51132995624981) (lf 51132995624981)) (node (lf 140754200461528) (lf 129757339123820) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 3154255887) (lf 878297595318222876) (lf 9002902918560800620594) (lf 3154255887)) (node (lf 65424633159703) (lf 1080966172666970136) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241820701) (lf 1004400582834143244) (lf 6241820701) (lf 6241820701)) (node (lf 2056415) (lf 882782497342423052) (lf 2056415) (lf 2056415))) (node (node (lf 10330428900450345598996) (lf 107214598209590) (lf 8117459212916736180292) (lf 10330428900450345598996)) (node (lf 1564847) (lf 900805693018800156) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044900) (lf 122609640030244) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490079) (lf 945837291111645204) (lf 3490079) (lf 3490079))) (node (node (lf 10551816850932691550222) (lf 138549404860500) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 15772278987) (lf 6863008546213539004462) (lf 15772278987) (lf 15772278987)) (node (lf 7852679219) (lf 14967046200) (lf 7852679219) (lf 7852679219)) (node (lf 3162451) (lf 1062942977795899428) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1237127) (lf 783715955024183312) (lf 120960775323686) (lf 1237127)) (node (lf 61026049810471) (lf 927820693713305616) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804250415315) (lf 9298276011418640646208) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846119099) (lf 666609713215078412) (lf 16846119099) (lf 16846119099))) (node (node (lf 7600842263877932630150) (lf 1134996726765027356) (lf 990899676335603768) (lf 7600842263877932630150)) (node (lf 32439015923739) (lf 963883575726948376) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 105012756545548) (lf 876647) (lf 876647)) (node (lf 1056881) (lf 882782499758440460) (lf 1056881) (lf 1056881))) (node (node (lf 12550627475) (lf 963877535123947578) (lf 1062968272469459012) (lf 12550627475)) (node (lf 1663171) (lf 9298239962830412316700) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 105015977410598) (lf 16040943787) (lf 16040943787)) (node (lf 3391789) (lf 7748515297854340235284) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 79167790186512) (lf 1318945) (lf 1318945)) (node (lf 129757137682628) (lf 1080959575597416494) (lf 129757137682628) (lf 129757137682628)) (node (lf 68727597867093) (lf 891820491177246788) (lf 68727597867093) (lf 68727597867093)) (node (lf 3408225) (lf 14495973412) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033287691) (lf 981891930814890000) (lf 7231970447087142141994) (lf 5033287691)) (node (lf 1974417) (lf 837755296490422296) (lf 1974417) (lf 1974417)) (node (lf 136354006221000) (lf 963883575726997582) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067180221) (lf 882782497342259212) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10134659219) (lf 119857706909740) (lf 120960775323704) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 864776894657429532) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 882810540257738772) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 8707854071681992327180) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663780156267462668) (lf 981890282822516800) (lf 972892981789605962) (lf 85837127663780156267462668)) (node (lf 118211393167559) (lf 1135007169977434156) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980484331) (lf 129757338239014) (lf 16980484331) (lf 16980484331)) (node (lf 3277113) (lf 945837292588253204) (lf 3277113) (lf 3277113))) (node (node (lf 303139) (lf 7084252365015470014480) (lf 303139) (lf 303139)) (node (lf 1071978770998050958) (lf 9298023804341949300790) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147495) (lf 1004418178912763974) (lf 8121147495) (lf 8121147495)) (node (lf 3342697) (lf 107759119400996) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 990900775847247908) (lf 286725)) (node (lf 1466531) (lf 8855139796094808195088) (lf 1466531) (lf 1466531)) (node (lf 5302198289) (lf 927841584434233398) (lf 5302198289) (lf 5302198289)) (node (lf 16712130803) (lf 108864469794886) (lf 16712130803) (lf 16712130803))) (node (node (lf 9597722763) (lf 1134996725959720976) (lf 846770195413827626) (lf 9597722763)) (node (lf 11289668611578869858322) (lf 981870486713761816) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 67626206978131) (lf 8855401038958056620110) (lf 67626206978131) (lf 67626206978131)) (node (lf 141304224653533) (lf 76972793561100) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14161207443) (lf 136352529055788) (lf 1098999263142838328) (lf 14161207443)) (node (lf 68723839311931) (lf 1080949679992438812) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 945860935041040404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 81366410887188) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 927851485340483656) (lf 1098997069891141706) (lf 103914386186381)) (node (lf 127007083520135) (lf 1116994970222805036) (lf 127007083520135) (lf 127007083520135)) (node (lf 1135039063399416036) (lf 1004406082405629994) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473723) (lf 1062968269248233492) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1204363) (lf 3539321) (lf 1062970465587003428) (lf 1204363)) (node (lf 58827026571307) (lf 7600842263873569800208) (lf 58827026571307) (lf 58827026571307)) (node (lf 133605361377491) (lf 9150449853951027707962) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515448) (lf 990907379560972370) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9887652997286160605194) (lf 117658683621400) (lf 1062942977796407338) (lf 9887652997286160605194)) (node (lf 12617924756) (lf 95663149137944) (lf 12617924756) (lf 12617924756)) (node (lf 9224371956933029675162) (lf 122605479125012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 8117333081340843999244) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 1080959579020197934) (lf 990910677894529084) (lf 5838675991)) (node (lf 139101174472861) (lf 837755298235498524) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 122607492284452) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 945837291111497748) (lf 3490073) (lf 3490073))) (node (node (lf 8117414157133615939724) (lf 1117005970372755534) (lf 129756868477032) (lf 8117414157133615939724)) (node (lf 14564270277) (lf 1135020364117164076) (lf 14564270277) (lf 14564270277)) (node (lf 1974385) (lf 1004423675128807474) (lf 1974385) (lf 1974385)) (node (lf 3162439) (lf 6979633188) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 89619861889040) (lf 891820483057057830) (lf 10000375941)) (node (lf 59927477723179) (lf 864770298930003984) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132995510293) (lf 9298059838636526469184) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255332411) (lf 1062970471157170268) (lf 8255332411) (lf 8255332411))) (node (node (lf 5301723143) (lf 900827138327379996) (lf 9003001997752602951730) (lf 5301723143)) (node (lf 1107989974220161174) (lf 981890277923356696) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103053766813) (lf 1004410478438940684) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 1098955282677432332) (lf 1958111) (lf 1958111))) (node (node (lf 1261038684137005076) (lf 1116992774085738550) (lf 972888583340376132) (lf 1261038684137005076)) (node (lf 11806492703664705601568) (lf 927827290783072284) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 12818645028) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 1098959680723943444) (lf 3260709) (lf 3260709))) (node (node (lf 1826977) (lf 1080983768276009050) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 9297978763947629002798) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 129757338239032) (lf 16577896691) (lf 16577896691)) (node (lf 3359063) (lf 945853783786012708) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1646727) (lf 878304191582781456) (lf 6936777505910978658346) (lf 1646727)) (node (lf 16040452267) (lf 981863889644453904) (lf 16040452267) (lf 16040452267)) (node (lf 118211661586583) (lf 9150512912042392404040) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329235005) (lf 7231790286609372577804) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9731956877) (lf 107214597963820) (lf 990900775847247928) (lf 9731956877)) (node (lf 94905178124558541550600218) (lf 119852807913496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942115) (lf 1099000914021089292) (lf 942115) (lf 942115)) (node (lf 17249050817) (lf 8707754992490189996044) (lf 17249050817) (lf 17249050817))) (node (node (lf 8043618171440365453450) (lf 1116994973108994106) (lf 1098986069003403332) (lf 8043618171440365453450)) (node (lf 97926681115941660810297348) (lf 95663149137964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941613) (lf 122608834625574) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 9002893894868871446548) (lf 3506479) (lf 3506479))) (node (node (lf 2214797329) (lf 900799095143333904) (lf 2214797329) (lf 2214797329)) (node (lf 129757137633420) (lf 7084387493895012302902) (lf 129757137633420) (lf 129757137633420)) (node (lf 13724936101522781798484) (lf 1004418178778546244) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3539297) (lf 882808885621522468) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548871) (lf 3482023) (lf 118760812396580) (lf 548871)) (node (lf 1315106069256880132) (lf 837748699420786704) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 925769) (lf 963870381587464246) (lf 925769) (lf 925769)) (node (lf 16577880279) (lf 1099000917913403462) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476787339) (lf 10939105304) (lf 882798992432857130) (lf 11476787339)) (node (lf 12550856883) (lf 95660598984728) (lf 12550856883) (lf 12550856883)) (node (lf 50033349713947) (lf 9298239990318203011150) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104664527037) (lf 846753699786440716) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7748434236364146507923) (lf 878301994572759086) (lf 972885284268572732) (lf 7748434236364146507923)) (node (lf 35738221912093) (lf 783712102706954268) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 990896931314827284) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 882786895388770324) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638229) (lf 981894683016511560) (lf 1098989367538286666) (lf 103914654638229)) (node (lf 7896134315035445444742) (lf 105558753935404) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960495) (lf 118760074985514) (lf 7449960495) (lf 7449960495)) (node (lf 3408193) (lf 1062930883168501780) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597587) (lf 3391869) (lf 1099008059235991588) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 9150368766067990708240) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089990970954113218) (lf 9298059835337991585850) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554777) (lf 1062972121699680338) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10537246859) (lf 136350381572120) (lf 1098976173398360114) (lf 10537246859)) (node (lf 16376103060) (lf 927841584031383576) (lf 16376103060) (lf 16376103060)) (node (lf 6241869909) (lf 105012755988492) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 6936777489418304241676) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 1135002774548742190) (lf 990895279094595644) (lf 14429642899)) (node (lf 532543) (lf 7379562406379015110684) (lf 532543) (lf 532543)) (node (lf 7449927719) (lf 107764957872164) (lf 7449927719) (lf 7449927719)) (node (lf 3473693) (lf 765693307493105684) (lf 3473693) (lf 3473693))) (node (node (lf 270359) (lf 119852807913507) (lf 9003074078436385194076) (lf 270359)) (node (lf 50033081278475) (lf 1080981565829988396) (lf 50033081278475) (lf 50033081278475)) (node (lf 8657969261) (lf 1098983324385181746) (lf 8657969261) (lf 8657969261)) (node (lf 3342663) (lf 93462246801444) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 138549404860483) (lf 107759119400998) (lf 2617368583)) (node (lf 59926403915789) (lf 9298023783451228373008) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 981890277923520576) (lf 1761367) (lf 1761367)) (node (lf 16980599019) (lf 129755190755432) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745239183) (lf 107212853379100) (lf 882808885621522488) (lf 11745239183)) (node (lf 66524279136281) (lf 109956800512024) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 1004413776973873164) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 846753702739410956) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959644171) (lf 900822190994817082) (lf 9002920942854914785348) (lf 3959644171)) (node (lf 1153027620231151776) (lf 981870486714220572) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449960491) (lf 134153237332004) (lf 7449960491) (lf 7449960491)) (node (lf 3211559) (lf 972880883537641492) (lf 3211559) (lf 3211559))) (node (node (lf 1826971) (lf 1135026965952036954) (lf 1826971) (lf 1826971)) (node (lf 15906611403) (lf 864786791604420654) (lf 15906611403) (lf 15906611403)) (node (lf 16577880275) (lf 118760075132988) (lf 16577880275) (lf 16577880275)) (node (lf 3539287) (lf 1062947375842476068) (lf 3539287) (lf 3539287)))) (node (node (node (lf 109960827551876) (lf 927831143100301328) (lf 882798990016839722) (lf 109960827551876)) (node (lf 1581231) (lf 8855419019271705673744) (lf 1581231) (lf 1581231)) (node (lf 9076798002144061571222) (lf 1117002666804412488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 666609717644263436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319057) (lf 109964249595948) (lf 118760812396600) (lf 1319057)) (node (lf 103916399583387) (lf 1080981565829988376) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 122605478920212) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281792) (lf 8117513225325939146764) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 51129237020685) (lf 900825483422728227) (lf 9002956972751445442630) (lf 51129237020685)) (node (lf 1026930679425286276) (lf 1135002771930857516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110016824881924623630630956) (lf 122609640030246) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3277107) (lf 9002902902068126203924) (lf 3277107) (lf 3277107))) (node (node (lf 270353) (lf 981863889643962384) (lf 270353) (lf 270353)) (node (lf 7449731143) (lf 9150422830154240180278) (lf 7449731143) (lf 7449731143)) (node (lf 16980549875) (lf 1004423676336767044) (lf 16980549875) (lf 16980549875)) (node (lf 3260771) (lf 1062952873400696868) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 118761349333028) (lf 1138821)) (node (lf 56628003266567) (lf 79170474704912) (lf 56628003266567) (lf 56628003266567)) (node (lf 1513271052682723344) (lf 8855419040162426601526) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16577650871) (lf 1004423676739420234) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624500363) (lf 100066497314840) (lf 8707755008982864412714) (lf 13624500363)) (node (lf 16308986035) (lf 109955994976280) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439179) (lf 1080983764853276756) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131196) (lf 76972793577484) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10182728842672787832836) (lf 927837191689322542) (lf 972886383780216892) (lf 10182728842672787832836)) (node (lf 12953559227) (lf 7084369465202851627036) (lf 12953559227) (lf 12953559227)) (node (lf 7315693605) (lf 1062972117538930708) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 118757188206612) (lf 3457297) (lf 3457297))) (node (node (lf 121508719763613) (lf 113260637093966) (lf 1098997070428012626) (lf 121508719763613)) (node (lf 1646665) (lf 927851479636181036) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 122606955855914) (lf 16175194343) (lf 16175194343)) (node (lf 3522881) (lf 97859890626596) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 1062942977795899430) (lf 2483134469)) (node (lf 1053944579064422562) (lf 9150404794865009737744) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206034056095482002) (lf 9298239979323086733370) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284696) (lf 122610312216668) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 702640716170477700) (lf 89620667007004) (lf 882803390479368242) (lf 702640716170477700)) (node (lf 31339772698647) (lf 900822184887795736) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398294557) (lf 860280996711710732) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105535) (lf 8707664920497642422284) (lf 2105535) (lf 2105535))) (node (node (lf 963870385950048390) (lf 864791194952532022) (lf 9003074060844199149628) (lf 963870385950048390)) (node (lf 1581247) (lf 9150449837458353291292) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 111063492804644) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 882786895388934164) (lf 3408159) (lf 3408159))) (node (node (lf 516123) (lf 131954482479188) (lf 516123) (lf 516123)) (node (lf 12175328519691862294538) (lf 1135026961187029036) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 140753663541484) (lf 122608700391480) (lf 140753663541484) (lf 140753663541484)) (node (lf 3293515) (lf 118758664650788) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4765048839) (lf 878287698908119056) (lf 1062958370958917670) (lf 4765048839)) (node (lf 11068532865973856010252) (lf 8855337954478412857360) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1540295949585891350) (lf 9298140903429819285568) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16846315707) (lf 1099008064269221996) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222791) (lf 1080953531236483100) (lf 891820483057057848) (lf 11745222791)) (node (lf 1531963) (lf 1117002666804314136) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 122610043158540) (lf 843877) (lf 843877)) (node (lf 8658034801) (lf 7748515293456293724172) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361547) (lf 102265520816186) (lf 9002956971651933814852) (lf 10537361547)) (node (lf 680003) (lf 8855419025868775440412) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 105015306240038) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 9002857866071852417044) (lf 3162411) (lf 3162411))) (node (node (lf 1564815) (lf 1135043456478969976) (lf 1564815) (lf 1564815)) (node (lf 14832672909) (lf 927837186387722286) (lf 14832672909) (lf 14832672909)) (node (lf 16309182643) (lf 1062954528037240892) (lf 16309182643) (lf 16309182643)) (node (lf 3539291) (lf 108856349229092) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2885787659) (lf 963859940119330832) (lf 93465468141610) (lf 2885787659)) (node (lf 16174669969) (lf 9298275985030361579536) (lf 16174669969) (lf 16174669969)) (node (lf 136354006221000) (lf 9150666034429723279432) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067245789) (lf 801717702841630732) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3422740499) (lf 13086916652) (lf 990907372917112888) (lf 3422740499)) (node (lf 7010609527555859234970) (lf 1117024657037197336) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 1004400583371014164) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 1062968268711362572) (lf 3252619) (lf 3252619))) (node (node (lf 85837127537679366701088780) (lf 927848738507571264) (lf 1098997069622706246) (lf 85837127537679366701088780)) (node (lf 56630687883271) (lf 100061195714604) (lf 56630687883271) (lf 56630687883271)) (node (lf 13429788193594314358828) (lf 122610311200806) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3424567) (lf 9002920916466635718676) (lf 3424567) (lf 3424567))) (node (node (lf 12953329809) (lf 702640709660016656) (lf 12953329809) (lf 12953329809)) (node (lf 131405532717199) (lf 864791189650931766) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549861) (lf 1062972120760156228) (lf 16980549861) (lf 16980549861)) (node (lf 3211625) (lf 945863679390810148) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 14496366628) (lf 1138823)) (node (lf 10847144912192639614982) (lf 1134986279256424464) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63228026216531) (lf 7600923351756606799930) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440295481) (lf 1098989367538040895) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 24740957921293) (lf 105564055535640) (lf 1062968270724628522) (lf 24740957921293)) (node (lf 12685041813) (lf 136347495268376) (lf 12685041813) (lf 12685041813)) (node (lf 138003407855819) (lf 1135039055815114836) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872510601273245884) (lf 6936741460621285212172) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537312389) (lf 963865988708352046) (lf 972888582803505212) (lf 10537312389)) (node (lf 16980091067) (lf 9150404801462079504412) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 14965588004) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 1098959680723779604) (lf 3293461) (lf 3293461))) (node (node (lf 121508719730829) (lf 1080977167783411747) (lf 1098993765584797778) (lf 121508719730829)) (node (lf 7047028805) (lf 1135017065582231596) (lf 7047028805) (lf 7047028805)) (node (lf 16040911055) (lf 882810542271004722) (lf 16040911055) (lf 16040911055)) (node (lf 3227973) (lf 108856349081636) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 129749620293670) (lf 4630814725)) (node (lf 33538124898341) (lf 8855274904083629555728) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135158341) (lf 7896107289032050409536) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 134154915668084) (lf 2056315) (lf 2056315))) (node (node (lf 5301739535) (lf 878301993364799516) (lf 909824988243640370) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 1135009369000722456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 105012756152332) (lf 8389369885) (lf 8389369885)) (node (lf 2056383) (lf 891789696731381772) (lf 2056383) (lf 2056383))) (node (node (lf 1261025489527685140) (lf 963877534855512118) (lf 891820485338775620) (lf 1261025489527685140)) (node (lf 1581121) (lf 8043681221830785957916) (lf 1581121) (lf 1581121)) (node (lf 13282160193960349040712) (lf 14497079332) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522847) (lf 118757188370452) (lf 3522847) (lf 3522847))) (node (node (lf 1319067) (lf 138551552344148) (lf 1319067) (lf 1319067)) (node (lf 13893197963) (lf 7084369475098456277038) (lf 13893197963) (lf 13893197963)) (node (lf 7986896947) (lf 120959097602104) (lf 7986896947) (lf 7986896947)) (node (lf 3227987) (lf 1098971775351734308) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1630343) (lf 878297594512916496) (lf 129756868476966) (lf 1630343)) (node (lf 11142328850567594852390) (lf 8043708236831480463376) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311441748119) (lf 927851480038883400) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 6272559594774731063308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1187857) (lf 1135014318951071772) (lf 107759119401016) (lf 1187857)) (node (lf 67623924949035) (lf 981897974504865816) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 122604942589964) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 8707745985290935238668) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111123) (lf 981886984287633466) (lf 1098997069488488516) (lf 14698111123)) (node (lf 1728707) (lf 9298275991627431346204) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 122608163455014) (lf 16846250187) (lf 16846250187)) (node (lf 3457325) (lf 972885281584218132) (lf 3457325) (lf 3457325))) (node (node (lf 2214830105) (lf 783705503086870544) (lf 2214830105) (lf 2214830105)) (node (lf 120959836651660) (lf 1116988373153251374) (lf 120959836651660) (lf 120959836651660)) (node (lf 66528306045013) (lf 1004411581708681284) (lf 66528306045013) (lf 66528306045013)) (node (lf 3440993) (lf 120952453529636) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2885902347) (lf 1080953530431176720) (lf 7453331375972059414570) (lf 2885902347)) (node (lf 16174817425) (lf 864776894657298456) (lf 16174817425) (lf 16174817425)) (node (lf 136354006221000) (lf 981897974504915022) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067049149) (lf 891789696731217932) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10403094675) (lf 119859854393388) (lf 14496366648) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 900805692213264412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925315) (lf 1004410478975811604) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 9003001976861882023948) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736230924) (lf 1080969474624847936) (lf 8117513259410799607882) (lf 85837127663781805736230924)) (node (lf 127007486189767) (lf 864793387331960876) (lf 127007486189767) (lf 127007486189767)) (node (lf 139104396091621) (lf 134153237332006) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326265) (lf 8707809040083765051412) (lf 3326265) (lf 3326265))) (node (node (lf 319523) (lf 7379400270195359711248) (lf 319523) (lf 319523)) (node (lf 1071978770998018190) (lf 7600959378354602573878) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147479) (lf 118760544919622) (lf 8121147479) (lf 8121147479)) (node (lf 3178861) (lf 1062957271447273508) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p35322 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49161008077045d483e124920ea4871ae4357863aa4831b44337523f807248ea91ec201010608ba91dc51506d1483e28a854b06a2080403b8039045e483c1b447a38fb21e8a8ffc0f50076110c8ff91f702311c7e3ec871ea4731e94390c78b0e4148de27a84f70cbd48d635d86bd06fa0fe2919c6e70d350d1e369832f03e20c441a352318daa0d12913c3510a2a0d9290bc5130cca15d238dc7690e35484e32686e30d9548261ad84d1099e0e523b4c8290ed110de0868436857f0ccc15f47f7865e1fda903c4cf239600c40aa81daa40b1e343b0c83d0ec147ae3ee872b90621caa326c64f0c9a141a8e9c55b0b49440e32884c70d350ff626880db07f942b63ca87e38fca1f8a3fbc1f106911d5e2ca86ca8357133419c865d0d9506a60d481bf03551d36288820e8def14cc02b837a81cb039487f463d8b5a15ba31cc63d0d6218e237ac6e50d291bce10684d909cf48743a244e58cc615d2072d217220613cc27884ef09d636ec072801f004e01c437a84df09c2139c2dd85bd21ea42b437b90db0a423f74880920909ca43bc04b808d20ea3b0401b92130e821bcc3a68757045e0b5c81e829d0562087c02b90e507460e4c23384650591139607286f721b614848808fdd2412485c88186f50b7643d427284e100e2009c28484f109de10d424185ad076e474c2b846f786c21bdc3fb4803a3c61e6a3fbd2170a491bd637a86f722011bf6349832a8def142490b910301ca148486d920b240a1e8c37e87491fba07f4913820e8deb3f742b380e5242e14240fe92090a4a1bd41aa85490dee0e8c87285ad0a5215c437cc4e90ffe20a43f446f78a92481a37ad0ef207a03940468ec1006e025c83a854b0ace485c292920903fa007c28484f109d614ac10687410de61fa4274835321ca0e8c1df839081cb485c881850909e613c437a8fdd03fa47ac86d8521008a440401880e51e7e00ec918903d0a561fdc3a087470de61be43f488170dee43f440183550a9213a2918c5bb0b7a43d408690ac8def198c22485e681cb40f490b91030dea3f7427984f123d6436c0228031020242b40fe85bd0a12148488080e50e821bcc08190f50dee10ec87e87e906ae14ac274854910070f2487740e583fa36ec6de82111d82082c12680e521a108460fe8037049e084237bc7450e8e1bdc37c8803102e179c33190fd07ae0f2476090ef245f093c916c5ad245715242b851eb9fba00fc1a881fd242e440c28491eb00863cfc9159200a3d73f7401f81fd0dea485c881850909e613c401891eb24571e8c37e8749041d48a60fe823f042147ae1a8920106d23cfc21f810321e91e9e2a582490ae103960c9819923d2039405b46f58f4e3f7401b8ec10dea47ac86852278a423f7401f90da8deb1e9c81e81ff0a123f7401f90db0a42440437a824d0415489605b8181031a076a911c3650aea48863cf921d903a200a3d3c7a7243a3f728f5c05d00b600546dd8dbd2441064e0c991eaa44303ac05b8193030e076a90ed03d03fe48723fbc1ff0a12083c7ee47a79fba0084026805f21ca1e9c86d852122021d0437987e90eae1d3481e81ff0a520d4c90b91030a1213cc277821f05621fdc83a854b048613a42de90ad053a0b5c11780770106487e76083cd21dd1e9e3a486fd0f461d0437987a70a520d4c90b91030a1213c4277839b06f60d9c227843f086643d23fbc05f21ca14a481e87410de61d3402681ff043a096427984ed04711bd602f90e50a120e743a186f50fee017c87285290b5a14fa90bd217243d483e9078756a43f3f7429190db007e07f490ec509041d486e3d186fd24331d2410652178e921bf43d18fdd0a46436c01f83510a120d94291920b21b5485637c88170bcd484e284820ca423185c09a82c68f631ec4907c8290f3548362d68570a4170e7c87f52078a4244047ee920921fe1424275807106aa16b4903857123a60ed2904c243049e41d40458ec0a40f00ac00f83e907d60e44872520586a2480479f8027002e0d8c1b28445007243f4760920383360482900c519007a112c1b451ff8a3608428fec617026a11ba8fdc1e5037a135439a883d0fb547e608d91f78e8e1c76404871ca3eb12540de87d310621cda8f9c7b110521c1a412c7270fca20928f8c775107a207a2bbc651094d15ce04580b689b315dc26c8572a3df15242ba51ed89ba14fa8f5c0ed016d47a607f80fd03b5001e29580070a82477e8ef874c87fb168c1fe51d789a2168c200469f848e3ee234ec69d0d5e1a7a004c0090006475a3aac4d107f91c063808754a3cf1d4c3d6c7d90f59479641487b0a3c71bcc3d34007800e0004295821ca3c31e9c8efc8290fe9477641487568f531ea43d9477f8e021dfa3e0c6f90f81476e00480010a520de28ecc6f50fed1dbe37c876e8f531bd43d451d78a920ed23dfc7b5103a1efa415c35906dd1d3e3a7882b0ed547562ba91d38f6220a43ff51d190561d3a3dbc6fd0f6d473e414874c8edb1db43acc81d0eb1473629585408e2f203c38b51cb825e04cc01851c9826204b401851c78ca2056c25351c5899a0eec1fe41bb837606d432182e70ce2470e3c0883d105947061978346a37f01940348030a37b027c07151bb838207240d351b98d6a1acc1ad835d080146de0e181cb034d46d6222843921f508360fe820ca3671adc357815905f5) (ReplayFast.packedGroup 6 0x1ffc8ee87690e7a08b414586030b221faa14dc65702ba0a6c17f52d38e561cda968c73310714b3e0a9864b05cd4b36752824f213d0a6614c82c2a55b4ab48e052cb8daa4702964c15b09514b1e0a684b9258b190424a52c3877612a2960c517257f093c10884e70ae94af61dd83fca53b202c3b08781253a09820ddc6430ce206ec416876104c14aee1dd92b982ca197425452b786fa0fea95ac11302f14ace3608470a563078c957c6df23814ab638c8794a5571b848e052a9a3d605ea953c0d125314a960a5817aa547194425452a18d424702408c79710214a7e3938794a53b06d4173529b829a190493742638b26098a938c6410925497640487f0a4a31354338923b90121f72918c0b3034548a61f383e10776132a912c7eb0fb5488e04780970ea947fe02d805d03b546f60de87ee908b16641ff48438b3216da420c37d08e120fe369883d897e135241dc66f0a2619c2418c20724b920be023922490530d4491148238bfe49c240ed28322bd205e36c84d489cb144c272475783c246f2327c64f0ead203e19a92508fcb0cbc91847d983fa47fa3eac35124751e6628d92288e9b07f43a641938082064a143c203050d08260fe820886930cbc1a44261866a0982117c201045d08b6100822c87730d541dc437b86a60dea160c3330581087e0ff821e843707fc10d421d83fe0872110c1ff0441098e19a8262876b0d541da42e386620b8a12fc33504bd083e0fe820e841707f4105428d84060a32144c20305110d16197834486870cbc1a14341865e0d021b2c35106c90d8e1a8836286d30d441b4442186ae10821bcc35306f110961ab84248e0b1e6438247978f321e5a3bdc7990ef506f63f281bc8e631f94398478b8fca1f5238cc7e50e311c9e3f2872680271e2c009474b8f161d2a387c78b0e1d1dce3c587728df71f6437d470d8fb21c323e1c7d90f8502164078084901b203c4064765901e1d923afc80f0ebd1f1641187c48f97208c3e54809906220ba3e9c8310fa51e0e41887828ebb20c43ae47eb907a1faa37fc83d0dfd1f4641e87d08f8f20f43e34781907a1e023bac83d0ee91fce40488168efb20243be47bb903a1eea3dac81d0f691c2640e87088e7b20a439e46f190521bc23dec8290f791ab642286ac8fe320fc35647ef90861ab23f6c8410d591fae41d86ac89d31fbc27447e98fda13a239fc7eb09d11cf63f484e88e771fcc27447398fe213a20dec73d03791cd639d81bc8e0b1cfc0de47038e7206f237fc73503790216382808480b31c0c02c40138dfe004a37dc6fb00251bc6378801285c30cc417042e586620b92173c33105cd0ece1aa83b2876f0d541db43b186aa0ec2211c35708454a36102928ca51307c49444ff786723fda1b7c35906dd15de2668576a4ab0cdc92a4bb5840a2ed292bc33924ad493e059924ea4c30d7c93047f78dc21fda91ec551247910de2eb8436a4030d4490042118a2e084237bc3530ded471e26391c684db0cf4136440189a2100211ac205046908e61028238846f081411b44a3899a128a1e3c35d078d0fee26883fa87f313441fc43ff89a20ffa162c33b05890b2619d82c8885f0d7c21742ff86720bfa17cc33905f10bde19c82f68477081411d443186be10c21c9c35b072511ce267847288e3133c238446f899e11ba161c33b05850b1e19d82c6853b081c14e423d840a08f21cac35b07290e461ad8390871b0d6c1c6438f86b60e3a21ac35f086911ae267846a88db133c236434f866e0d3a94cc599238912ae26684aa894f133425344a5899a1292254c4cd0951496e1af925aa493081492451fd899e47f2908c33b24214a5e079871b85161c6c08d529582824a4e3ef872590461c9239bc73703793ca67949060a52300f41b35239823648e41b347cd8fca1f323bbc8230eed4a3e2f2836720a71e8c40c4f279e4e414a946c265011e08e2945c5790afe141a06bc0d701a600c21b3c35106cd4a2637084d4a50f1b8425e811324ce47ac93e5285860a49fa941d283088610fc7af52839ef2112c8a850498ca2131c34c443386be10ca794d04b08963ca2793d2831e4e112c8245283888610fc7925281861e49fe25e9264a4fb078c182927b829605e293cc44322a549de225844322a949c636c927108361f443e9883d10621f6c3e484d5035e115a93ac6d9097a499c0f287e702f21cce3cc8732a4e705e41288176a4cb07c4932527182a6192c937c41b09253fde32982f89e2b3c547fb8f0f087a3fea1b7c04506dd49b62cb85950a0d49ae0f284bd0db2135431292698fbe20864118820a4cf079425e84d4a24b3e348b1844123352e1e35886b90d2910ce2eb843296572e1c59b8b2b06062c2282dc4cf0c260e0c23850539e56416c22090529eaf3d5c8928441222910ce0868432a4cb1b8426a90ad23812ed61ae85630a0d2e1e5da8b93060a2e1a931c0470ae50bee19c82faa4c3040c21a525f899e11ea92ec29d006208c40b082fca4b71334267842e8517080c1454bb586120c3c6134bb19762106c5da525986be040c21952578ca60bea78ad2571e2a10e478c5257888e110480c47578dca1d5a92ac6e7069d494e1af8432a287450c1f5914ea4a302f4131524f83e60c84264924a85fb0ce417e524d8672194c17e524b82b2069a924c563012e08ea923c50f0a8116762d0859d0a0d)) (q (ReplayFast.packedGroup 6 0x355e6ab8d7127de13ac291851f1af235846bd84411ada4fec9fb87490f46347401d9226a7f70e5c1cd8d652787116c6adc05f0725355e6b893f70e8647643a091e527de044419c833d16f635842208d6d0b964fcc15386910bf235e430d92471aca116c21792530906125c01380211ad24f0c1c984f5047a354c0418551076d2dee9e28d7082e34fbc0888d5b1ae24f1c6b08447088235d46b6817127e60a9a0b8cd7102e20b4416593f51a3a0ceca0093f70e821d0c3b491d91af2355c28884df0a822dec2fa93c5073e35829f7d3f51a3a00ec0b8833b27ee1d243a3871f0fe604649fd93ef1afe356c16582d11ae2304c2fa94049aaf05c41508d5b1aae0b2c14553ef82e24fbc2f282d11ab530d61828313186950169fd8d1d00764fdc3a487a3278a35841b39403873e35e2a00cd1d06720cdc9ef93bd1aba354c12182411af632cc9ffc69327fb067c19553f79a3a00ec9fb93fb9a3a14446bc53f7841e34729f6c19f06720cdc9e7c6910655309e1868b7e97a31d1c3f985e082e3356c5e8817127d92a8e19d833d066e2efc1678aa297a32f4435b86c50c7634740b88d790a22082c3a191d9066e4f3c6b093c3073e2e2a5e8c171066e2e4a0b8cd7906721adc362833d066e4f7c9de8d5d1aa605c467682a51ab635fc31a8623184e08945e841719a3a4ef46a982411966090c6bd93df1aba35e4288803b27ea0f6c6ba820f1ab61d243a3871f0fe64fdc6bf868f02e2046c22383d91ac14fde68e85110c464fbc22485e4a77b34749f193dd277905c60b48339066e05c49fb53f98b9617e29fbc32b1ab94fbe2de93ef1aad4fd607a80f31ada355c9f9c33906764fc608685d705394fbe19c833b0b7216ec14e810d1ad94fb619d833716e60b3c54a53eb859e2b2a9ecc54b27b2354a9f4c20927cf4f5c052476d80060014117876d05194f7e68e824d047e4f7a9f2cc59059e2fe29f1c339067a4f529f0cb9305962dea9efcd7b1aa64f7619c833d25e54f6e03b80a8a7b30ce419e85470a9208f404b8d68a7af1c243a253d5811608d29e9c52306dd4f468fb820ea79f1adc36293cd8c6a4f1c31d5247873614a492353cb867a0cdc14053c988b649629e3c523278b0e9c1b753c3872e0e9492385291ac94f0635b86c50c694efe2f287f30e8d4ef66bd824f19654eee2e59260a7730cc432187ea94a34ee420a840914a14ee652b840b18c94ede01f921b06c510ae21584728ba317542e853b58c8619c29d9c03b04114ec60e18754a75f02cc0f981a6a6a3059432e84a6819b1b4c9a840cb8196033401842e58296190c17252f7862a089497b53ad897e05ea9d5c1270bfe115a9d4c2830bb20ab29d3c40915311dee3bd87e6991b47240188291058d319e646840f0812319a9d2c40f08062d329d1c40916814e860f2814d09664aa695484d4a6c307949b042c1859e049430082c0a73f05c40b98e6a960b2c145db84b316152c1625884bf16094e7609a8472a73712c4546539983d605129cbc10b020e076a9cac04302414e4e0ac831d03414e4619c815903b54c9606c859926494e3e0ac82fca71b056c1e084a8a717320c2058a6aa713102c62643f583960dc41fa8455083212929c3c4bb24c9323663b840319194e1636e85690c8212c4338538383ea4952998c2390b364cc2531ca6314e6102c6464a63882a102453153818b46036c1ff536ba6d62ee29bfc303044a4b3a9bec3fd01b6168c9bdd24904d94de60c791e8a6ef0b9c9b991c0a6eb07c4955c2250606192c0a992ab05ce4dce3c1878ea6e3022c9b4536f85024db60fa832724a94dae20a8a1ca67b4cf41b253698ab208e2902d20504c14c2e190930aa6cf07c495552e989864ba23adc225060609543ad875f0ec21e4c13086a523814d969b28a63080629629b2c4110816319a9b1c15924ad4d860a5864b09660b9c9a3817aa6bf010405b413d8e4a04f29aec56104754d6e3208670a6b3010c0375357825a0b0a9aac4bb03d64d429a9c13508e14d4626a923b0cdd06ee11281baa69f0d7c1ae84a4a69b0f0c0b184a8a6970eec35786b3269312a40e58754a68f1cc43c453458e4a1c0a9a1c047016d4d060e584a8a67f029438787a4a67b150499dd1d90f394b6e96d8348a673010c8ff8030a66f48ec26a5335861e4c6a999c7250f220d22998c5630ea94cbe29b8392a65b160c99052c38ca24b0a971c6e525c54cae1c083faa6130794089930924cd4ca62c185b6a64f15641388238a64b0e041ff532386fa0ea2990c69b263f1aec2db531d8fa61f7298dd1c102f64c663988794a62f4b7c1b3415782aa055c8df52f582964bd298ac15502ae00c297ac30d25e94c4e0928144a623056c0d3530fa0920694986c5cb24b14c2e0ac924ca6134a4c0a353078d621ae434d53058e1e201a981c60f0d9517462e886caa603164c13052ff83ea492a97ec54125f747643a152f98e8216f439e52cb86264b2a301c30d0c054bde0a592f58c860b9a979c559046d4bc6291882aa5df1b54976d1c10ce220243c752eb844a0b9a974c65125cf056c96152e5a3b22002971c58310854b8610792df8e961e9296ec34525b74a7c0a252d9a3920b2296bc65d09554b56302812b08b1180e321814b066212fc36981e50fb61f743c0872b10120b9c172817902f619c4337883b00ee152c2de80f30ae2) (q (ReplayFast.packedGroup 6 0x886674844b088e353c6a182210d220a9a110c339066e4ff415341398c36349409c822127de33a2110cd2506720cdc1108d4f088a350c0cd86fd055108860b882b3044234ec21c94528443147ca1a8d2106720cec2e585f90d1e34ac08cc2d9155502166928171056632bc04284db0a2a14646a581191a9d04e6a1a8d2102e20acc19c833b066e0b445518be7044a2dca08cd4351a420ce419b811905b234ac347832b054a05a467480f3007a1c6a08cc33906762faa042cd2502e20acc657833906760cdc0428ce902322fdc5f582d1182604e415285f31a560c1c60a41399a4a05c415980471a9e0aa42de85e50332204c090876901e20a2a08cc17105660cec55840859a4a32bc079803d01d6021408c871d0f420da2042c03d01e605c41598caf027604e469f8041044201bc1d28d3300ae0212110c171009a017c69985331a8e0e6c40c408582e214cc1a881ff065a0e641b3879b23c6473c3b486f106f20884143814f07d60fc411480850e6920661b3821f0e031c043d247bf84361c8626f828a84570ce419d93f30456389c6978caf1a761efc6a782a30b9a0a84674829d2836110400c80270e4203ac05b47218e4207140e683db03491c866748d2b27c634846a5854b048e00f419c833706d21e943cf8721243a046c2ba8313102b0c3461047bf845634bc7138caf0f7e501c674803d06720cec14e80f127e634ec21f85bb102a179490087a50e420464a018d28902b513440c47bfa7e634ec21f85bb09fa38c469088151a9650641ed83d31a8634dc0418551090a108c3df83b6a83320546a593f31a7610fc2dd8005283233a414f8d2b28a21e843f985e70cce514e1ed8d42a8a334eca27c43f06d1205627e8e311a42152c9f98d3b087e16eca278ce9053e34ac33282470bce205490e9216a89f4fcc69d843f0b76513440c85e70cc20ce419b86650cc634aca25d3fd1a85511e2958df0a8131e6c8e7821c9c4f08ac697850f1a8d08aea088e2704565024a238d13289600fc1078749289b1e8c900544ba7e638ac220803f06720cec72985cd053a0064010820f0e921e8c1b3839700dd51262a58570a88f50240758cdca83703c4a0d540386760cdc97ec2cf05a22fda713d4091be108aea048e271be1085610a822b0e79389e01f8e272802206a713c03f05464fcc7138cd119ca10fca014e27853e501c27e85b902020a8c9f980471c4e38c472985e725fa361433392031b214bf66e9803f28761e62718c339067a4bf2713c0471c62011c21f84452406389a718ce310872480c7255409a81200fca22c74d0e921e8ca185443887e1792a20c43f287f188c2f2543b8e921e8c1b45409998a50ec3a6820b007633f49f1829f281150ee662874323b201040b8852b287614fc1cb80eb073a3774a1ec05f00dd50ee2d39439867a0cdca1bc0eb050150d619c833d0ab24bf2a19c24f041913962a584e4a8630e7c1b2542f89ce15c2a16c5290b5a0e7429f51db998a09046c447cf8e0a1f3c9d54e198a9615246ca8d711c311ea61f580090f52476aa15ccb71ae23332a14c5290a7d509e2a5850b0a520e742d6853f25ca15c2a12c7a90769508e2e592529053198c4144d798cd235e2a10c2cb1419507e10792dfa5be0d92a0ecbf3059e3112a0dc0f506720cec9f9829d0b9a38c2a0cc0f301ea34949f98d3aa82f01dc03c8d891ae23782a0ac7ad0e71504e16782d116e55046a0885110a1e34baa08cdf10a3a351aa07c19d0655503615794070551502e8ec853ca813362411f8dc8a80f0ce419d93fb82020a72412c82502814fbe220844b088e34ec6a78d430b96147c34685f8a7b300fc107874323b2491a98bd317041d4ef61508dc8a5fb022c11e4d7f80ee02926bdd1d90a7d35d63a5820c9ae30ce419e8d6d8ac6025c11e4d69a5f614fa6b2c54b0e7935862a883b49abb1d041074d538a224bf43a64d1d8a36083a676c0c9037932ce4f082cd13c91c7e0cc869882e31c7c6b08d1d1aa600dc65983d91af6145c9ec8d5d02e247943ff8d7f0ae905c638f8d611a3a354c01b8cb307b235ec9ec81cd27de1afc1e684a91ad2000c6ba817119da0ed41db83eb090a35946b683a324c213bc1b74d538e3e358419c833d1ae235ec29083d9079632cc6b493bd27f6151c2a882371aa54ef665993bd041234729fdc0790e3e35843a091e5076a0fac6b293df87460dba9decd1d277a09046a94d718e3e358468e8d7119660f346b48d5d1af235fe9de82431aa535e628b820d09ce47ba6aed3ef1aea05c467686631ab935c69ec8d1d0a2e4fbc6ba817119da093c1088745243a15d42728d5d8cd24fea38fcd1d007e14749f78d7502e233b4a038439088a35c46b68d7f054a35749ef820d0e921e8c1b2871f1af1501e68e9405807e1474a01d2e106d150063a5820ea7f735741528d7ea7ef15c4403874b04154fbea008d1d27de35841ea83c907ae35ec6b48cb30a2e4f6401b821100f24fd63a087490e8a4794386921d076a02942068570a7df500468e851d007e08343a487a328060d926abc61b09012dee3a4870d01511c7e0b88ced073635949e484f727f505c69f781711afe112c6b0871f0a4235ec9ec84491aea50049fb8d790e8a487468e851b24191c7e9f781711afe112c5bd8d6082e34fbc9fa8d1d007605c46ab8d7527ee1d2438f84bd022d) (ReplayFast.packedGroup 6 0x14642dd843f0bce414c1b44a859a2a2a1c1ea83db1be6337ca2b84c90d2650d46ea816d1509515e54383cf1c36134457283eb0806382456c83a51c71514e2669452a8ab133c26693eea897133c26684d1071a0e3c27a801f078d2a1e35a86c3150e18d455dd25f1c712a1e72284cd1576512c54384b3097e2bd2a25c4cf2895514e57384b315092aee72286bd0d6a133c0e381cf28a637541a781a505460bec55d944b8be62b1e23d8e3895771334a258ac715760c1c57a5453899a0ca4a258af509762b9aa25c4b1095e2bb2980c0c926012b7626784d115ba512c205827d13d95146266824f049639446ea868d279d51361d2939ca897133c2688add08122bba902c0c90b264812a1ac44b088239549ff8e2ca4d7180493553a599ae4e9466f5419899e13349fe54038c6a497a9ffc5cb24b54ff60818430a51f133c94793f58c3611ea9f7c35f086d4f4634993cf833a132a9d2d3cf27a2143c1b2879d23b24e949f6c61b24bd4f4601f8cb0a79f133c268839707364e7466553a58a1e133c2689247199632d4295854127470e5c9cec05f071d19ce3698672a7372d5499dc4b1169d4c6e32e816505f94bb636a864125d9170e2e186430519491625d85dd102e49a43135219863e495a59dd3a527462cea543d39b150d480e374863aa3f30d8c8ead33b0a7d395e16b823a9c97015c10e4e4780f215249fa4d9b8496366a718c70d2431389e17492488f871f0c3b846f38cc61bca701c6c10b6d37a61278d909bbb1be49064dbf849608326d7c65109453696288820c9b3705b48fc820c9b23142ca168d43a5f60832687c0790149341e2408cf90dd21b2a680c15b095533e6240860b08f133d603c8549076933c62a5824924893366329869699a310842f28ccd889e186c23e4cc98bee1a5a65bc617273932ae02f839497d701e42a491d507691d3e07d828d0e9e08323b6c76d09b6082c3a091dd0ed22faa3b6c2890eda1dbc3a3820897132e2465d4bed8e9e083a5c4cb89054a330a5c4cb89007e1474106874123ba1da45f6942b23ca473c0b88cbf056632ac14584e109be16e42e2821f19a2002c9308483076d32ae0b8800d043e14ac66e4bed82e20b645f68bea9843172c24b926097d70a2414384e1002208ba402c51d007e083a31ec6db068a2014313422986720cdc9ff404d810a08ac1148d9f198a33f401d80f31bd22fac02687412822083a026c17103ae0cf419b91cf0ed20a2c26f85b90b8a087c6f2804d00ae18f46ee47bf8a3616f4107828b0e9f1da43a0421b8f7e1d0410784db09ae0a2c3a7821a8f7f473c3b487be97d708ac58acd9f02e215be1598db484532c54042822b02e200fc28e856f197632ac0798229196e32fc159820f0e82473c3b4828b09be16e42e2821f19a2013402b8cc919aa0ce419e83a508b60e4c92984f5004e08f2114c229197e05c41598bea8b574b2c37f878c845303cc28e803f0882111c2258cd119b2335467285cb197e05c4159820f0e82473c3b491e505160a1c27084df0436087c114804d00ae33241d2845b071e10bc1f48483092e0ee4666456f86720cdca02856f19ea111c2258da5184236ba2b7d40519e215bc2d584471a2516aea028cf10ade344c721844b27da394a2b7c5ab1a02343c0cf8cf902e214ac28e803f0566083c3a091cf0ed2087c006828b0b7a15ba680c1710a56147401f81d7067a0cdc22284391a32341c68585cb19f20acc1078741239e087c02680571a0218f607583a508b60e3c1409299085d16ae28e803f088e112c1078741239e15bc0cf8e3502e214ac6df82b3043e010402680571c0603ac1d2806e8adf05c428e803f041e1d1490e830106720cec19b832b0cc218f4348868f1b7e391c15982430a9615bc5b88b7315f616ac16e8d3783c64c6a31ec33706720cac3308e4b0d26395c121854b0c7933c69f18339066e33c4223844b1b22366c610c19f279d2fae19c833b067a2fac5e0822516ed046e9e8811a97df03ec5f74c158a3a00fc1064bfb84862fde28e8bf1807e50ec1064bef8b8a108a5f6c2b3197d2f9e038823c971308fc1268cb727ba338258ac22b054d0b5615982d4904f152c2ba48058f2e209a042c22b1a5e021469443f18fe62012110c28d0ee61cea09cc6db069104661898b88810b32bc042813902320ce419b822119d2111ca25422186720cdc0cc832a82730464692817105660ce419d83371a564f8c69082d917ce2fc41888b7082330464692817105660ce419d8337027234ac15382a9044217cc69d8bef17f610e41828d4303362c7a110cd2b1a4a0ce419d82a7055217cc5f783f105b250d46904139827234ec1948b15054a088258ac2ab1557011c551c103024104e621f84391a9e1a446a141199a4a05c4159811905a22a8c19d833706722f9c9f18b73044a348208cc61b0442011c09c8d2502e20acc08c8d4f087e111469d8d430206480a38dc339066e0caa08cc3f11a7610e46a1819b02320a94695871b05b23484718881989da204e27e85f88e370ce419d833717ce2fc41898b1482330ce419d86911a564f8c08c8d2087e3352c35f86b7039a040c2e5843507e2350c2548d711a421c6c152869a8e370ce419d82a51a5619a416c8bf087e3172c08184351a960ce436486b706760a9469584c30bf213b47188d470b6e34842d682d917d9)))) (q (q (ReplayFast.packedGroup 6 0x10fc03c836917421e94387840b014910de15183d500a2144401b820d0e8e1fcc3a487a328aa1ad43618635075a10da229c5bb28810eb61b28487075910de28884cf099a37ec6f38db70b76188c5d885e4883f07c43708349076742b494443ad9bd63904a278e2482a301540288d0502a20eb467f850f00720e6c1b2879b23c60faca2b8cee875b0d5402887ed0d8e1ad426784cd09a20fac1ce83d51a2e16dc28585490b5a33d4632899f1912321c3d991e50f6e0dac8ec87ff0e72320429d856d0b72107c2ed861b0cc2496c2fc8f8082a3340c0a88d0300a22a0c287803906ca1e748ec87ed0a82186c92f8d0c86eb16b42b643738136159c1f0415195be33fa02ac05102a20dcc6888d0506ea343402a854f1a05015668d8d1119fe1114286803906d21e6c8f280790136071c0e781a300aa0fac1d940558fda1114286803906d21e843f9879b23c60d5465384cf099a12142458d0906be10dc67b82030b7a192430e86210e7a15341d687ef0f9a26542298457073601541bc4995899e13442598b488fdb14ac67746498b7a17921bac05106ea3432247c48f09662d4a1bac3751a1212141d383af09132b7c68143af899a13441ce83eb18c50dd692d84ef27890dce0a88373075e19241ba93a309111f5e2578a5e8913506435a86c30c6613347208e25087612221bac37302a20ebc324941927da3904712843b06e9192670a809b278a14841f146258c36491a2e0d345027d153e26784d1289914b6351845889c7188c6db44d38a56358a247c4cd193112262428c98890f133c1cb847e86e7026c1f183731bde14849e28e3686e7026c1b083de82a305441b983ae88a315642c343af81360f7a1b9c09b07c64f1c70a83731c6d0dee56f8e0486e74ffc1b98e2486ef2b7c6fe43738a46012c41584cd09a212141ba837315be38041f584bb082a322c2c18c8886e7026c03684bd06e50dd624284cd09a231fc1f58adf1c010dce0e381cf099a28140d384bb0d1e29c20a8d3ff0136071c0e784cd1a2234140d18d09090a0dcc0a88b4e86e7341468893ff1a12121404d84cd02e633ec1b984bf19361a3c1f14373a7fe34240a8c43919fe4f1c68640c78a22030e01b820c810312145f7407f8c4a20843f6407d881231ca028ce3900a237cc9e38a8480a32a149ff8e2d099a0144a1a84391a2a391403e8dd50d224f3a03ecd490a3a00fca2c807d1ca2093403d407d9a92147401f8a8527fe38b402884391c8a50d468a945907b6337ca28807ba5be0832028c07b20a6014203dc51d1a91014654293ff1c5a014407a80fb1a2a0a8c6d540519c7251641b3879b075e382454284cf0f7a4ffc7168357099a13440288c7f135e324421180c306ea1704378807b00fa01fc04084e280fb2a149ff8e2d099a133c6488451018e049c2688c7f03d632a438283ef09a61ab203dc0c7099a133c648812709a231fc0f58ca91c8a01ec38287e72512102c2048c4f14ce09fc64b407b80ea020466f83d11c35014671c945906ce1e6c1d78e09150a4ffc71680510912133c23d83eb018e07ac3de91e3150a4ffc71683571952386c56d8d970402030c03d842109be0dec03e85c100aa47d203eca85099e12c42f98c9480f70d5c20f837280a338e4a2c83670f360ebc70480c703d62a14267879f243a47948f187a527fe38b41ab8ca90d8e1ad426684d118fa2654093845100a21bc41bc807102a21374296807d1c362b6c1e38d970aae01dc03d8e510b6e337c0de8c8107a216bc72284870fdd01f60a880c703d62a149ff8e2d06ae32a4246848500f201f47228cdf0e0a0f6c3568e510dba1b4c2b64051950a4ffc71684d1099e31f4228841f018e049c4ca81eb06ae32a402883770e7a122438281bd0fce1f5c24784850a92391426a8e510da61a34642448f8c9232a470d849515b6134c6cb854f0fdd1226244848f1c89138e2718e1aa8af015c2998378875f0e94a2b4373899a13441ba83730de21cf403883af0a8e0f1c70d5457899e515aa2cc4cf072e515e23c8e38a747133c9d15209899e1334218925b004213dc90454038f6a33d29d1c3a708f1483e35a86c32805414e01f8d48891f123c0a98e1b15b60f3c1e88d971ca2483c66f44e395b6365a03ec07d00a20ed427180129cab121457ac66319352b7e26784d115bd2b962048c9695bf017c1d1838e89cb09242724add899a2d542598c9a95b713342688ac7812e158c1e34abb8d22132a543c6610995179e00f80b6818f38e42678479018e386c56d83a51c11031e56e80c71c5a2aec54386c70d6a13341e785b7158e106c2f34adb95ba031c71683eb157713342688adf08362b6a063ca87283234540638cdf07ae2aeca1a8df2818f133492d84cf0862506468a85cb1caa03c42778a87018e198426581691c7200d408b871d0f4248049e28df295772a1c36386b507b616dc5634a83899e13449d145e788122bca063c5e7150e12b436386b509a22aec68a80c7099216dc56394351be60f5c1e48cdf1c362b94541816d1baa49941928ac295cb0fac7048409080638e41d08ad4958f134456d840915d1031e2f384d115ca1b1c35a84090b6e2be2061c0c3018e1bc255dcadd099a50647168abb15ea106c5764abb957617cc542c6b5099e1b0c31a8ac68bcf2a1c54283d507b6515c6f98cdf0d1a00e4a0c8e551c5a) (ReplayFast.packedGroup 6 0x20a43d98cc719a6336c02583cb1056333c24287ed07d61cfc6654829a8320f4c1ec83db1bc6379c6f784850fda0f4c6f183eb1bbe153c6f547ed899a13442f9876f98fe12ec64544d3976201421d7c0510a2212241ba851f00aa01441d784d300960f64415873f8742335a269c5112832134c6f38d631b6e0a8c6d085c501f60acc145876b0ede47443a3821f0002083a1d7c3752832015439f853b075e379a39fc375283201540ea86c3099a13441ea83cb07b2336c1518ccf196a332c66983eb197a0b1c2428cc1056630221d7c05107a60f646f18ddf07b637bc24283af24be0ea229dd3a5198d0dd602a8051195a0dd468b873f132a14ea39fc055195a0dd468b805119d62ec429dc3d919fd122601f941e86eb0144675851100aa32b45a784891a360dd46828adb079a33cc1e88cff048634441cf803f10510dd62448d1b15062d3c0288ceb0a2207f43f68055195a0d543f4921d0a76265467f83d71a22198c1ba453b99d607f424480510a2201546568b4f0fda346c54183550fd2487439f91d90b5a14ec2b68a850cc633fc1eb8d10891333ac02a8cad00a22d245f58cff079a34145f7874d086e12225f7c5ad0a221fb46b44beb96922ec62888ba7807e4b7c3a64b49932a2d242918cfe96a71334268808d078d2d3e2a4854b1a0a2b6c6794b49872e265467f8a87809220aa542c7e90e7248743d1856d0bba0d8a541c4cf099a16ec2de8d0927de33da4d7ccb915b6333a3d9d3a507aa331a2edc2010a163592245ce1d090a38ba243c7b316b9054607d85c50441028e13e858680ab01542438151079633ac2ed84cd09a2155c1e3807107960144698861d0f4a1e7438791d90916028c0b484cd09a2155c1e387a9804e005c090448b873e143c20a848b0a7d1e7e2058ba689cb09140b980a882a305442438cea82a31ea424380551a82014456d8d2302a2351427293a31a6113962a5824900ee142c1a8803909ca3544a0c8d3d087248fc3cd87a50f3e1ef4387921d054602a42ba8d2709722fba0a8cadb1a460f240a88d308e671ccc35641518072142ca18854b049201dc01c815089cb0d4422284e5244248fa3d4c4871a9919262dd85e4890f015402884870c921ea44d7852b1af926be2888adb0a9a26bc01b820d0e921d0c38691d91afe105429f49af872e512c1ce8e0a932b2a0c1cd8d028f53015424387a90c911ece2598ca28f5301442a58adb0a9a144490680370a222652324c05515b6121c2a680510d8e1af435a81cf19e636643d9864905fa361c2db85ad160e2e1418684d909ce0842324cadb006e15346cc80510f52364c32485110b5a12fc26c8995900e1d2ca1947a980a2144456d94190f5236346ce83c91b1610fc1cf93b68c9300dc28884cd09a219223d9c0370a22133426881690c9308343a487450e1a48740548071078e151c906454d849e09046cc4487806e0144288805515b60f2c2438241288a362a243c03700a214442a687a52862121a2a6c0370a9a0142243c4cd00aa13442ab83c700e20f2c01b80510a2238c426980370a22029420a84111ad20832229c3eb28ad0eb63b4828882a313344ca40c78ffe479467a405580aa05441d68453018e26bc2a48079090e0144285809b0f662a14543866117d60f841f58648950f01540a883ad08a6031c028850b090e26bc03c84cd099605a4054870f100e48b23d9c4cd0e921d1438687b2950b014406384870a1650ca4d7c48700a2031c2858d39135e50cc02887490f462a146f193c71c292a162859430935f506470880510a1638842dd80510d6a133c36184cd1b7218d4311820d17624efa4cac7a50f3e1c3c3d9d21d015215d40b48a86890f00dc69c80370072031c02884871a6118762879430818f506471780511b8e18741518d4d1b5a031c07d85c50e821da414582b31af9187635a86c30c6a497c71e4453875a01540a8861d08a637641258d4c88a75064717805108a613340ce87a91cb216ec26586611a9a14346e3874d0c462f423d4c19d099a2aea30ec24f1a72093c1d6809b00a218741f0864995be34d230ec50b07d633d43d991d92859114e01b84531a9a34e4243cadf1a6a10de1ce87a8875b054402a83d5086e0eb4229c0370bb50eb626693d10c3a114ca0c8d3d00a20f542438d2d048a348c32483ad1aa21e8421f85bb0fe6179430d925f1a8119262ac86bd039e1a3428f82a30b0e0bec139823688a7187402883d5090e1334120824b08a61a3428f84cb033a50c46c3879d073e15648ec85871abe169c319c52b0a7d114e125861d00a20f542439419099a0eb422993d11bb5114e3d087f300a20f5424394190c6637342298db28c6713349e8461d87aa1334698824b27a2372a243c5110c3910de02a815107aa014421b85db090e18762878d308bb700e4698448780aa054421b85db0f4a0144387861d07aa506424346218ab208ea30ec4cd0d1a132c0b480a900f234e22edc43707aa0144a188d30886f0f54a0c8051099a144401b84370d1a132c0b485db0f4a50c46f1807901524f5c06345db806e15362888d74886f00dc028851107aa10dc90d83ac886f014421b83d51bce368407d85c5018e1d043b4828b1ac60acc6db43ad8d6a133c36183ad06ca18cc1cb8478891714ac68f4437854651541ea8051086e121e2688d311aa234f469c850f0072)) (q (ReplayFast.packedGroup 6 0x49a610382c48c5349a4314546783be13543ef87dd0e4a1cac922d245028132b62cf8caca8cb2c1c1898bbaa8c71b2436391e9024151860238120a8bf0a4c162545d8d661b042f6863496eb2e2c1658b7488d70d7c1ad846aa7c3504c9f04891911e2244283545b920a241c283545983d6044c94a92668c5b192c0a984928c5318b43518628a8a303740ed544f898612a250aca150806284aa26c4190955512e0478238a88b052c3958c90a5a34b440bc5441824e483239bc7830e6d50fe32182e2a66f4cdc9da5435822605f2a19c15b098a12a2a18c4c7259120964128626a85b0ba411b541f851e48429fbc1df0d9e12fc9fad3370ce54fbe0958456a7db1acc3608634a7b310542048a14a7af47ac26a53d1862e0a7415553cf80be0fea9dfc3991ff94ede36984bb09a94eb620d845698330b441658c18a74b0a3c90c538d83920b1a9aac125057d4d4e0f292a586124a929a2c4a90946057c92953358bfe116298bc12502814b9e2948d52a5bf0aac14a832a8c571804167862aa5bb04240ed52cb886a11ba961c13505914ac6010806ea537429c848839b212d01ee01f807a9c9714cc725528f83c60c4c3f2525b8fa61e3a923c0371c6235fa001c0371c62000a0bfc2e9055505f60be81ad02fd332601d820c8e671ccc6cb41478d761acc6644143828e06bc0a15245836605e291fc44b17ed48be25584caa45b0ba4195521b9886300c1658ad4a41f05748df520d83d24b72696cd2d203d061e0448186a3eb011403751c780ba11ca856c4c30d29414e0b282fe9cb3102c6254e57833e02da72ac6011b55394603184630725391630081252379179e00a85e6830f061c05b4ddb802e376a71ccb9d05a22e2a716c2cd1521387635986c10bea18d270dc2ef0475382e94490ad0685382631191aa8157192c91240a7804e02da001c0ab0006029a6f9c40b174537a60ac82fa9bbb10245c64dcb8c021dd46e54ddb803e01ba6ecc05f07213756079828c9b9b47541b247018e020d926e5c81f0c4d371e04982389b7327dc507830d143d05461ab81509b6f145c9fb474f8b8a1d3a6d9c50d287d2e261158b889b5b00dc6f444e580ee1392541c03d1505366e01b8d9a9b571b3c9224d9d8a1648326ccc50f27b1365e0f293ac9b1b1b4c9aa48a983ca22a264ac4b31929361e075935e97df147c5f74d8180720da26bec50b285935d628a91ee99db0cd46764d73896e4a6a6a8c51d1aa108b6124822c9adf04c41644d6b861e4ac2215c60f08550b9618682e49acf13149c64d6583c64b2a6b1c4c32585357e26292e69ab30d4491f43438dc20d0a6aac4cd238d354601f83649a930e741cf8ff29a5b0e748024d1f91e2100c4764d1b82b20bfa68bcfab1e0e112c7ce4bf18a3a111c5f8422d80ee152c1164d15895e4a22686c3bf01aa0fea682c61726a50afe30082be94a329845284d0382b6129a213c655084d0e3e031838e99f707240e081a2884f056c21384c5094d33de2ad83c694c31044207840314c133ce262843499df14d41c84cdf80c2076a665c52b043933060b88dc31b2a36a411f82d905661db25c4cb89198932f626880d103b532e60f48140915312cc26a48a7914e22a42834cb5897a3e0a656c59b0a0d32a60f286e12669329e2e685f89947022c11d4c9983ea0d3a64ac14d191532460f28178991707940bd4c7d8b7a0a2a5a9c4b314cd046e01d811a969f066493146258a3e15645f743679902102c53440c7969e0d4c39f80c700aa0dd465a8d1f283207f42888d6f06ce18941518d590b8a31f46b1839b191602041078d7d0e822d4c39e4c7d818e35cc1ba8055196a50646b78367278e18966c0843f087631f46b143679ae6031c1ba8055196a347ca0c8d6f0a222d3c1b38d810b7618946b1839b19164a3a312cd81283235bc35e86b5099a0f341eb83d91ad635dc6be86951ca90d9e68f8511169e0d9c6b1839b19164c5a1b3d3c71ae5031e0638b4f1922358c1cd8c8b0a1e0d9c3ce91d91ae6189492f4c919ae64f1c6488d6f018e35cc5a784d11b0214342dd839d192a35ac1f583a718bd32565a783530e7e2b6c1e68d55196a0f2c1008d7d0492152c6ee4c919ae64ffc9074c8b807e347a63ec3d71aed031e64893ff18fa14445a784cf018e11046458e24818f31f401d8511018e2d3c6f5820f27da1d0c8ec85110e7e0e742a04c91818e358c63e8511169e133c2258e4119174fd49ec4c7d818e31f4698844b1aa131f663e93ff1a7931f606384411a61031e06384ef0a46496c63e8d51088634f263ecb4f018e13bc92d8523191614841eb83c91922110c6c040c7969e4f1463e83d507ae0f246a085111c2a335c0638e3c992314446698e111c5e031e1f580c7245d322e6458e4d088638a2645c449087a38ca3d6c7ad0e9131f663e93ff1c6e11247204c7d9c6e318e21e8e2496a7151c2a48b531ad530266b4820e97df1a3c2c34beb811603ac5d8c19926852d3e6b3854f1ae52d2601d820e950b110c2f24a8388820da24cac76904061cf414685471cad20a636386b50b6d1fb690e856c8e7f14ac6b9852b0a52153c6b343af807e4c5a040c37500aa0144a0c83af1a7a32c41e983d907b634e46988d450a1e10e41b1879b0f7a020439f8d268f67022c11c473f85460dd2269c0550f66336a1d7c3752832147c02a83af09a6) (q (ReplayFast.packedGroup 6 0x1a5c0a380b18bde49b2056c3051c5901ee03680eb015a1aec359807b0d2a0f9c2fb836e80f709c413e947101de03a413c806d015a491c4dc806900ca03ac06f84c928c6532ca5a94db29ba530c1e491d3016201ec6968fb7213a36b48494d2da9aa09246008d2d1c7101eea6a8ee31d4a3b6477a8e83073a01eaa61c06500d203a4138827d28e203bca5a820700da1b041f0809906de072490784ef0592530aa6ecf871dee408484f803527d1536e2ae8237012e0c7c1f0814706dd2abe1668aaea9b3090485352cd84864b32a6ac5170a16407a8e9c53529aa474a4dcc6b30d8226e2a6bc23f225552d610394b4a48f491ca6954b38bae52caa6ac3f307c14fa603b824127d1534e0368480a9a3145c10754cfa282515c82854cd8a3a3002a65c2a70d220aaaa64c3eb202101ee121807aa98f41bc1218fd4a98b17dc2924b2396462cbc5c5830918392e069f08a9496472c8c187830517012c8e57f8303164538b60a58d3697eb0b3c5fa4a9fa7c238b454f54c1863e0bf2a55c4ad24c9435e88b912922563b2c6d68fe895170e7c1ce90d6904b0b3c4124a7b94f62a2aa52c14b0e4d521e767824f1fd951d6768908904823fba58ecb1d160e0c0c5944a7b85a229eaa39c225260138e671c8a96a5bb3dec21f8f60992305342598c9098b314446004c4b8a3a01ea5ffcc0308122ffa5f9c1e9027d0ece0808120815b1614138827d28e20ecc13c855301be1aec35986c1015a0ca4059924f09924ebc34c82370be601b40ab836f0902316444f9473290d02b6138827d28e20ecc13c85530d822fcca4682c924d208dc0e081d1015a01a403694a525ba0efc5fccbf9081e102461d4bf99886100c6254bf380da491c13e83b304f23164923827d076609e436c947517f2103c5f98b2f024a0b3ca2c8c3c97f31b6460c8bf8a8e70b3c0584cb5822632d262ccc59081e31125fccbf9166a51cc62854759592103c56043b387660ca413e827104f2154c06f86bb0d661b04a3880b3249e13242c293af237608dc34c82c900da055c2f9836f090202c444b94ab115d225e16882cd112d4b7616492d903920262406c80d0b610ece03683b2a48f1acc3608c178be618d258cc52b1aa526e62f9863687670ecc13c858504e209f4a38855301be1aec35986c100ca03ac07480ef182e26e431a869906020c7c11b8c671632167c93f9247258649a4a5283931a19491e1b794c1090202c260bc0ef01d21a4c34694c496570eec1fd48118dbe16c440892ae963b0c3c1828b8493731b042f785f316561e543f186e118ce2c64656926713712c665ad840f16850ece03686db04f2526c13e86c107660d248e082d1163a531ca4694c887671e543f1861b04fa1b6c2c2827128e2154c06f86c1076652349348237258611fc16481c903a204b405682c5237e0a4c04c8cad07960f0c05882d1298e22a46f48af2816343fc83a8ec121b63f742878c00815b02b405891c887671e443bb827d04e251c42a980df07662c746ab90ff01d603a40778fdd1d822c642888c0120ea08dc18f92d0980309049234b19895a1aec103828325ba2c648df84b3269a305c2078ad326aa300260bcc1726aa2bca58ec2d1059a2c72968cff728ea495a80ec24120392caea4d92d1299652345959366a9972a2c9b3830f27c22a7a968c34106921b7c96854c9861e0c1454954c79502103c5444b1d955a103c5594b19963a103c58c54c580d2518c15752d196b60c3c5dc4b1995024d5458c4b1d95124d5458e4b1f8c86052c968867095172c7c1658a8aa9874b7414e54a580d25292a60caeb0596304aa26c1492899293e4fd8a4ea97f177425d80cca97b20249da54bb881630ea95ac057043d28e626092b4907b1b3c41e49fb93f627f41868a38a90b521497a505ba0b6141aa5cc37d08e527ee183831313f552de1cf850f00f5308e3208c22a96b4b7401854b3821a10d2659c28f271a0bea51bc04100dd28ce51b8cb305a20b3c5194a37949a27cc1658a36a963100c53254af873650a253dca7f059a29eaa56cf17006e39aaa55c9830596251a6f4c40f1bd152968e486c90d8e1b0416394a503b54cde25f9336a5bb1b24363810525b9483e0b0920ea953120407254a7807e00ec7af54a5840e04248df547186b651c2a51c3071645528629a8394a8e30d74a38949f81a20fea9f2cab3059a2b2260ccc1927c952766218c7705a22b52a4dc1f103ca07ac53f5499896612f4635547189f251c2a4bc089010e076aa4ac049016d524e2ae8238a923024c0ed548f805a141421a548d851e4e3490c547d859e51f2a45c62323495226102820712fa414c4a65487a4d224daa33c11309821b4ca334d8d8c860c2c6c647e585a21f92a42d1c3276902ae05588a8a90712cc0a691faa7af0d7c9a889ce9b2f12fc9eb8d96a903157411b547f80ba04daa3ec6cf03be044c2ee8824a4bb190492e4de988122b3240fc3a707b91de618e82971bd11c9e0899274857f0afc3bc87750fc61c9c40f881702821124313547b99560ea2a3cc8ef11da141aa3bc4111429491601183908b4b13dc27e85a48fcb044c0f4831309821f943c887950e4a1cc49224825824a18044124dc785f2371c17d547582c208e2a39c12528b151c627f85a482a3080c0a8546fa5261352a36c1eb1b5551ae2a98586a8d3056418e828f05f5) (ReplayFast.packedGroup 6 0xf6472484371b210da666d83691bde2b7c7028d111c2e0f2c72482110e8647646be80509a23344428880509a23336c03c83691bde00dc4ca81fd041a1d2456f8e0506a601549fa86fb00ae031a1b4ccdb006e265428e820d0e921e8c1b48d111c9a4ffc714844100a93446225843f2b6234424cac9951aba37ba6bbc39f00a126564ca93c71c6d26564ca8d93048609047248d7719b51ec63d88d509aef56bc6aec4cf09a212241cb8399273a38124cace4d0a362b6c70b8dd10076265466d80791aba37bc22592e11b01357601d93f50a3607f46ae8adb1c2e0d543788d7700ae0dea4cace4d1ba24fd46e08adb1c2e0d54ad6851b011656d46d395b72b662652adbc03b0a363572adac08b00762b6c70b83552b5a146c0fe82e90476151cad9873d1ab956ce39f8050ab6350647144dd19b82344402a8beb19b53706726851b1ba2092c1268cdb1c924dc412c8d7700a21cfcad88dc10c46001c6a955b1873e56be1ec8deea7eb03d407993f4ab5b16f42dd93f59b4e515471452578da64fd2211c5bb08451f4e01f803d1e111f2625f81e501991a8e18d925689271a8c350841b08ae124c3e987c8ab570cf42d086caa553079495455a98b420a02ad3c4c32699564e0b19592aad30104ab44839907219b2ad2c6592afe12a2ac6c48108f60df4ac655a3a96647f2ac6d58d07fd567e0b291f10866567aad0c1652b3f197417d483990721e5c8e048418c1611d4420559d996e52cc908559b873e1222accc4f30a0a17e2acbc2a1069d56562cf838907fd55fe1ae851f2afd54d635986b12a69564e0af8030a6331b041ff4345a6320d12ac8c37f0b3e0ffaac7c3f907f61b04ac6c1d108e54d061fc83fb0d764d0296bce47042147c60b292d68c5718ac8f89354ab170c941a746598caa196428355898b321d52ac3c0d107fd5616025882aab07006c0168120ab03017c51b557f8aae141a3ddc7bb0f5555f62d986caa7870e949e1557b8b3255e637485b6aaef03ac51b957580420482ab9c3a526b1485e1269216aae3116c27784eb24a600841d28392aadf116c217556d80862a8aab5c5bd051155a60468030aacf021c0468754aacb040c018505b86b20dac82d55638f761fe2ab0c2cf0a81557e2e2828aaabb10e45fb52238a920eda3b6c59924464da21d6c2b304121db43a084e10759556e194869caab3182c31a4ee39db23b8c1cd8ef4aaaf184c238535d85e24d722e9c5d30b9e1b2aaaac60f0d96174c23951c3a3860b9aaa9c5c90b8e1b2aaa8c1e1062a027c0bd554f8c8212d4335554d83da552e18891c0aa93047408f80d685c74dcc171554783da0c0c8e04dbd85f6043c32e8657085d098e06482629b7736f46dd81daaa8b049c1689532aa8718243038506aa831b8ca9fccf90c6954f62ac8ca2aa771baca9755398dd24a2c30385eb0c6954de305953586fa21040e883feaa674e6494fd29f0fed54c609385ff0db60d243c887250f96208465c93ab0886189a99ac12726694df69be8280aa5f0c8c64c552d8dce305aa95c6e30d2954a61be9380aa4f0b443fb552588ce018c1c955238c1611c2a90c31d271d547627a84fd2a39547e08f80b50351547621a80210721546e2ab83c6aa3314dc365551787c60f7ca8ac5211055544e0f691c0a3ef00ec10791f7022d4ab60f692ad01c5204e28f88130b0d54461ae835909fe13c42c383dc80c301841fc550f8b9610ba8cfd19f22cd491627d924491db23b44778030aa1b190c0d8550b8b9a0a72a84c4eb09ea161aa83c2471fd954161c68061872601843aa53779946541411d47638aaa161a0d8c303044a1b7c2c6876304c206c40da93768ec71d8c3b087830f1a0b9c0d692ae818f031c02855058126069a20ec357076a1ee43db8013083a1ce2a60c6dd0da6316a874c4bd095e2d5a545ca8b21be0e648744823895e208a923c51d248d2aae0cd8aaaa8bf194ca6054318c22517a9aac2cf26a91de632b8778a6c71944a1852c38c2e4b0a215c12f0855359e32c8d6684430c849b14203840608828e3c05f238d540e153868f055554061278faea7d300dc9f45475a9fa51d2949d29327313a86750824f04923eca750cea1048639f2a7fc9c31392106c4db54fda9fe53f2a6cd02b29b23c02a7fc251048e093473a54fda9ca39ec1218e9ea9cb093ca7254fba2520e7c88754f9a21e12247f4499188122642677c05f19dd53de1be8d04a9eb3fb47678241210d313e59984b3189d53ce92483dea9e30e641cf9118a9c714841b74341828a4a7c1a043f38a6a0fcc6ec44898a3a122276bc4431dad536ea7194daa33f467c2208f90a9c708fc1258ea0a59b4b34a7154eda9da539aa77c28f1fed41ce2a4854b20e553b67d782491cf153ae5cd8409172d53a61258eaaa9cf3f8c762824120f1539612482511f614b369668fb704923a0aa71d09f1dee090481054e18be61202a6fcde915a935860418d60a9bb2c745c854db9f66091473e54d59d963fa41209082a98707dc1929254a05b14648164f479e6e3d1c21f8f3ca8e30abc1d982a8a8c714448d852ab8882046a923c5150a1e40aa8e9c5110a2e14748b250fb807e354a849d0930896110487d5093a1c6110c86c4e2d88e611ea3d8c7b10769317e636840918bd34b654b8ac1156e2a949558ad29373103c48040b18bee02c20a3c6bb0d66))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc9ee8d8f048208343a487a3019a38d434981170896503c6854117801e38ec9ee8d8f04822fda066c4451b01014e69f803f0a3a003c71d8cd500a6373c1148e35100a1114a1d4053801e38ec19e93711b1e013c6d1803f047e1e6416c874123ba48f41e98e12809f013c1b0822b001e38ec0e981d70d6e07140e6833b0d8a0cdc9ee8d8f1b7618dc1208646809f4fcc7118361045614742ec82a31a16506c22082a11b36373a007c3610a5e38fc0078da327e608ac1518d3f1c46342c127844117ed003e69f800f23ba1d040278d8f0a2a00fc121820c801f34fc0278d8f0486145401f820d0e8a4874007809b06c201342978e3f104e090c1528dcf05b219a43a7923d1c6a388c6108e12801f013c6c78cd51a7e01dc12480390a9614540b881d303ae0cb40e281cd00a64774678822d05ba0b7c12e8211257e1d2438680a91b760acc00740538e820832027c04f00724f8c66a404f809e373c19e83391ada384c2978e3f0a2a014c9f18cd51a7e01e4128854904224afc3a0874923ca1c341db80a909060c349dd874f1c45014e0278dcf067a0ce46b68e131a164f8c28a8cd504a201e40b680a90e1a1d241068d3e809f0cf419c8d6d0a5e38fc2b3836127c6013c38d869107c9013e2978e3f067a0ce46b68e1302e24f8c66a85751a16085c18081d303ae0cb40e281cd02d2068c3488dbb05660334027824f1a7d013e15980f300f200e42a4851506a207fc05487070e161c3c3b491e50e7a1bc438e877d100e0a1c1db8cf50c8a16fc029804f022e35d40a98593027605ac8de4217867a0ce46b685751a1603cc9f18cd5060214bc71f856706c205c42998dff07ca1a443d28219042e03323d2c33d067235b470980790072152428a835102e207fc00987a50f722a0c1b283b719ea388c1cb848307d2547411b40cd895a0ce419d833d066e2ef45e38bbf0c8607c406645758a5e0a9471f452f86720cf469f852f1b1e35b49f18e130a7a3352297cd3f007e2fec2258d0b088a38d421f8e2327e6368c2de851506a205c40ff832d0a96090c10687410e921d143b4873d0e1a48742978d5918fa55ac07c82df155633549ed800f0ae935660b881d303ae07140e682b31b752fee5fd8d8f27c633546ac87a50e96084469f4bfb97f634fa6e0c4cf260536fe2e8829c85c3052c1704db585d60a726cfc51b1b7d357621c8d5c9b13306457b4d5d8a3a3602697c0432ac91c1619981250e0933f60e482fa998b1b540a684b91a6d32be329923297db1bac64c4b89971209e44f54b8984f62e225e1c15b26c6131c88183d3034d2e2620a8ae89703176434c4b7f846a023ca484b7d8be618e25b8c60d0c7514f628b853c96c7424c7a34b61a96632da58ac41b27552c360a18a9f83d24cca548c0fb2abd2a3e288820a91cb44441ce910c8fb32e24657473b9d1208fc755472987be546c1f346ad84a239e2323ca9f1701178628e851121bd16e6287902c8adf436c87a84411e7d14f601b824f25ad0b5688b83eb223d0a46102826c84b71834163421585220b0a07bcea121223ffc1208ede801f00dc104874123ba08b412d854b0a2e1d1490e8769239e1d2c0ff8c012892078436880f7043e003c0298dc10e7503de26f853105161fbc07b81bc82d71b5436782d2800b05ac0028d2f0d7e073419d833d1ba237bc6e48cc5009a06649f1856f1b12090c1128df5161a35741148ded095212cc5e1416b800a34bc0b8832d06760cf419b82151b3e16e45b08b7302d6331402693e30222362416c82dd04b6372415281991bf22bec28d85bd03c6082c0ba87410e521da437f80f7051505ae697803704121d048e7816b001a16e45f6817082d71d043b48d2f006e505c19b833b0b722dcc472833d16c208546cf800502e207fc196828b0de231f426d84df0c8e16fc06280531bf236d46f882d51b120b640b58dc9054a33f216acd2f006e0ce492493dd1bc2391c6fa416b8e8647643a3877d05ba09740b582d50a7a04ec36f91bc82d71b6ca0986ad23ee05ac38245b9962a08560028d2f02e207fc19c833b067a0cdc9f8822b1bca00dc1ab87d919fa0a7ca0382a31b6a37242dc84fd1bf208dc28d82091b121d043a387f3151e178410a8b628bc30c1c16685e0951f0cec19b8b73060e1784a098a908fb30cec19c93f11bca34bc115833701ea50446da8a8f27c247dc3ec816d277a37e2547c33b151e0cdc5b980050d6e1b1431a82a10be637241838b7c951f0cec19c93f11bca0d5c6978171045600dca0b80f503fe0cf419b82090e821bc41098b631b6a0b2c5474005800a0ce42b7833716fe36d41658a928adf05c46f7822b0ade367a002c33906762dc46f7822b009a00146cf4def9a5e026c12791db27ba37d2002c00506760ce45b88dd11b9234bc0b882a5050e37e43b587bf23a200045f6d447043d001619d833916e237446e48bed000a367a5f6c33906764fc414f8de501ea33f2002cd2f000a03cc67e82a51bf2146c5f6956a9ba334bc126823f1bea4f746c44dc18b7e46f26d3c03502da02a26c9c517285e08426c8c2cb153935761e98cc4953f0cfc54f4d4581d628da688cf8722ba11048ca4cdb8f221c9416881272731265629582b30a821fd48e78769043e0034145436986d235121bdc20100ee1bc21b4cd5d1bde0dec02883691aba37bc1e68e17132a) (ReplayFast.packedGroup 6 0x1024a4f8988a82f0c4c6625413938609fc43c507b8b1a268a763cfe520f609047635373a6e60b92a07c09f1a6d4fd66c392cc9c47093c7f4481b86b20d7c40d8e23087a111c8a84ea1849e3b0240dc35906ba0d7c7af8f731ef23e0c24284391d411dce28c85bd15221dcc40d9442a3a31834162476b85662a443b591d125694f6e0ac82f6a2e70e648b94891a7b622441cc835b22e70e7c8b943b980261ee41dc53db91220d641ad93bda2760e748ad500f9ff20e648024ea193663a846f88e49137d23ce3699482912322441ad835d1896403c80283eb11e63d1c8fb885b082a240a9ccc35906b60ea2448c3591ff20d64448851122b522461ac904b06b20d6c89d85330a0613c427f84f904161d043a1915b21b622448e791d92ac24ad29bbc6d31b2d33f614782c505861ae467e517d86b20d741af9147087e45f295ac53325694d3e7c48441232d4cfe31a86b90d2d4cce4a58cb7138926060158359003a0d7420591f7130226aa87ac02b06b200741ae827b10d643d444489818b060f744c083e0a1eb216c1889265095a12fc25890f4a63b0ccc19a890ea62709ec435530384f221aa970d2bf00560d6426480b30e514afe2618ea09e8f0d6c1ae949e9303132405b49778b064afa435cf47130247dc4bb840b04fa21aa96bc30b03753d1e96b835b06ba10247a352d7882a21aa95fc35906ba0f726b9c4bf03ca1b4c6b9931d09a947de1ad835d1bc93d1ea4f89769c9b39347a388dea3b711e467c84729c7f09c471f498f86b20d7405984c907c922ae1ac835d07c1227645591f1113925461ae835f12a247c44c751d78ad24ed28e9c863196e21e28dec1bf069d46661ae835f0c7e192c680887c85831ddc160519590ea12f425790f590ae37c443e50938db21b744e850918ad2539a71fc26f1c7d40b6205841513453e2e45f8cb711a13d1e25989ce9d430d741af8dae9c9b12fc25888d49c9312fc25d88ce9c27384c463446b88ea182c2354e3f84e621ac71b8977081a260271dc4c51be138de2d1835b06ba036c2004e35839207040d24e29a33211047c54e17a326456421f91a48d3f385c34f90269c470d641af919322b211047c14e17847e09348514e13872e37fe012801d00dd37c60ad934e9b97372c4674de186b60d742c4858b080226626e5cde106b60d7405988751b96102c4cc8de58b320fe26e5c0b312f7379443a4275914a09d47098959274a486449e936d12f637c46ff86e11b9537fe32986990dca26dc20a924f10e9372e2ec85f31376372c6ff4e1384ea384c9b6897a9c274d3c4d993af11ee21d49ba891d082a09cc4db4df586b60d7c09281271ba109d69a789b3137e12c46fa895904ea26eca9d897b1c130c1c93242759bea25649a789b3137e12c445281eb102e1f9c3cb827512f60c1c168834284eb1f7440482749c0b036c8eb427583ea37d44ac934f136626fc25884ff11ee4ddc1859385210a26dc1128275123937d66fa897b1bf200ac27f826f047137fe141828f26aa24f26fcc2fd0d5e54ba6fac9bf269e26cc258864103e20d641ae88f706224bbc6f9c56707b937c616882cb137624f46f7c60d1bdb0a3c162425b851e096a6f2c415136d37861ac835d07bd374649e8cb71359373e13982389b930704164415582aa04740d24da383ea0c8c0d2477b83d620f43bd93549b3f05fc1574d9b860e52fa171c64305c5363e365849f02d53606343867b0d9535c61e787549ab317d431c4d3f8592342e29b86171ab533d625e92a899b30c1c9da4cd5812a0f1a63ec5370c16356a610c59919dd2fee2a985550d952f1e09282cf27312efea4b9450977b1b8c31d4b71892e132a562c5f50a492aae6f98a1a95073fe480b84411e2d1e962e584348f331b04359863a85bf035416f477da3a6491c7ff850b1ff917c62f585f10a0d1d3e80f862320451c7670491a68e371bac5b8470f825e11ba385c6e719b11c1e11c82350c8b158417d457586c614ac8ea452f80720d92272c039267d101e305846e878b329c15343b7807a0d921d7c50f0a5637321d6d0231fd20a9478b432d97122b1216fc3c50ea90b7628e83ae851b102c570422f8b325282116c0d12b1108a62de89948433125ca594217812e158c11c416b8ba610d209dc5cb092e10d208bc14b061a05ea029c2cb2625013e19d83370c8d003e0078cd51a7e014c71d93dd1b1e090402740539a7e003c66a824f009d003e007804f83a6075c35b81c5039a0cec36283371b7618ec323400fa7c6363c69f800f000a090c1ec8e3a801f0d84029804f001e0a94026400f801e38ec02793dd1b1e34fc1208053022e38d45f882a51a15045e69f800f1c764f746c782410a3a00fc10687490f461c343a091e5027635846bf840706c9013e0298d3f009e368c01f851d001e38ec6e7816b022e085c125820d0e821da48ee807705b208bc3a7923d09c2388c709828d0b96125c078843482d734fc0278da31b9e003c71d803f02e2074c0eb81c5039a0cf466a93711b1e0b6411f83ad1b75045e71a8d3f00a600fc28e86bf039a092c106955d17e21d247118d0b0e1a4eec27284a91ae2363a029cd3f1c7e014c08b8dcf001e38ec0b58217a7ba363a0b5c51d007e367c3a487a3019a38d43a091dd0496013c6d1800f1c760b6491e813b879e384a08bce3f007e14740078e3b0672)) (q (ReplayFast.packedGroup 6 0x12ec27c912508b238fc14e823d218e429416c913106e706641ef4343859e51b20d7c4ad02ee0b6c36786430662131422c81af0e0a24f41a188911c7e21ac4cc891d0b261fbc3f184d503d62e220d7c4ad098a06bc22c817705b617741b986012a3a36344734373895a0dcc27c886b0bba1b3c321833106b20d6c1ae835f0fd601fc416866f0cd60c0418585670b5a563c64c83e10dda02cc555437389f238fc1ad835d06be2214ac7837320f62462442d31309f3190c0f88d9a86870c1c1668e0a835f0b6c0bb8459035e177428184f109fe13e444288fb1b1a229a0d7c17705b61b3c32183310e0a26cc4d6893d1122054c4cc81af0f2a1fbc2c9891d1c7e0c1c1a1445982ee0b6c367864306620d6c1af8cb7111a1c144d989ad02a622444cc81af0fde164c48e8e091c7d06be3f187cd0f16135496281af07d61162448cf4723ee25ea446c2db02ee17741ad835f196e0ac43678643110a27040a988fb061652fc33781f1105a38fc3c092eb1241221616d81771046221418588fe910b208c2ff85dd0d9e190ca5f866f03de07c4416887d1c7e4ee47a389230b26267216dc277015605dc1ad835f137e237c16d8cb7138a208c71d89ce85b72214055827711be0b6c0bb9443137e0cc41ad835d0db222344e784af0e4e1f6c3f5858911220fe44d548918b2624c471f83031215223605582771c76237a442c0ab04ee237c71d80ab139e252c13b88df05b605dca2189bf06621b6425787270fb61f9c3f588850f2e38fc1a1c2cd0685221644289308e4f205c0f588b485b70d741af863f0c9634044e7427784ee02ac4488e3f126221ac0bb81e50db226fc25e84d50fb61f9c3cb888d0c7e0d741af864b139e12ac0e581bf0ec21c9c18082db069e46e498089aa8e4f09dc0558177137e052c39388b4912302ac13b89bf250e22d2446c1e50db2510c19887eb110a24c471f8305238122162c9858d135647dc4ea427782d2392444288a5110a1c1418681770d9e190c0a5833111ee223448e8e3f251e503c3c688750fd6033c6f08277136d22366fa81df02964bdc3c4873119da55444cc8f4710e92216186817702d2140c27880ab0bf20b5c0178359003a0d7c2ee81211eae0cac278802b09fe0d6400e835d04f6161c13c80b707c121c6ac789aa81574afc055470582ee0d6c1af8968815705dc46d80ab11fe1b641ac835d0b0647dc4ce840b10fa0f844c783dd01362354256814b06124aa2055c8db0b0605dc1ac835d01561c14467956109661f7439583e101364d4c47b47058b060d641ae87048157160c1ac835d01561c1626483dc815712bc0bb88230db247dc325833106b60d7c0558f8b1196234465b88bf12ee38fc45e85930fd61f6c40b81eb111902ae05592851c7d02ae0bb882323ee160c16b802b09fe08f4448888503ca05dc36c81530c960cc4055827f10e102ae0bb95610fce07940a980ab1232248405f8705112902ae0bb86d906620d6c1af80bd2906048c4d1899b0b2602ac2fd8e2c934755843f381e50db2054c19886010e0a02ac2c988a290e321c442f91d30192164c722885291b705dc1ad835d06be424c46d89b71392208c25789c3196e25144d389bb1c7e24ac2c9958f134526ee1668e0b0606240a4d3c35b06be208c4e18cb7128a180432584af06620d7405587eb11b21f6c40b81ef2b1e4b8444048db91b610244ce8f47082a21f2483c41b27dd236e0bb841511b63d1c483858b0b1a266448c8823095e38fc4cd8977859a107a483d093082a236c204890692d317fc3008dd0920f3d1c19881771332208c4cd860101564b8446548db82ee0d6c1ae835f10ea208c43c84092b1e21c2442d28510d50dce2c58593125505de0bb89d1082a22142048f47134d05de1ac835d06be05dc8f892bf12d227643698907098a236c0f2830d02964cdc1b98d96920f05dc95f89d90da60d7c1ae91f112d20d646f888db03ca0c346f9933682ef47dc4d389bb00560d641ae89cb095e05dc4bb89d90da61904ad98e3f10d61ca41ee856726e2241cada88370fc6499c20588db01662212adac6d30ce20c0418a830b11b625a46fcc1591bf156ce4bb89d902ee26ec4e584af06b20d744838df32b6d25de4bb8177939656d4264817711b522c61f595b282ef26ec25791f7134e05dc944886b081609fc4424177829a07944dd84af0fba1cac458858306b20d740bb809b07c156d64e591f7134e132cada89d9137612bc1ac835d01660f842b3890729435284adbc6d306224a2491d935aab6b102c44255b386b20d6c7b7843f1eb122c608988b09ed30d6c1ae835f1ee20fac7b44ee988963ba40cd8f70ab63159c97755af882a2362ad6d36d10d55626436840b082a26248fb8992aacb100c20789a2aac31b64454555f8fbe1ddc3ed88572abe558437f80bf017a232c71b88bcaac305240a988c324324e941419355117d557e19783351c7e22f2a21c35b06be17fca21555d824e32e2a8ec50309e213fc27c835b06be17fc30088a7196e2262a50c27f10d55246376952ea51f0b44947489d86ba0d7c44e527b861a49ea4cdc35b06be24ec65b899aa3a70d6c1af91d2a8a30d6c1af8127024a4ccaa23c27b0b0d510e300933292430d6c1af890f196e24829fac1bf05f93e2e1ad835f0bfe18047c54891912200ac9fa543baa4e21aaa0dc35b06ba) (q (ReplayFast.packedGroup 6 0x21ac18b84cb103602ac375834f03ee077446f88d51c264edc23a87df11a21f2c20d812708ae181467e88be82ef183431a40ab82ee0b04055827705a21c9a13bc35f06ba02ac8f88797058207ac0bb86d904ee00bc1ac801d06b60afc09088cf1f1623541f688170fbe20843139283090211ec65b88bf024a01b4aaf42bf8f2e09dc15f84c91b950afe055827704420a0c329835f06ba47c416081eb02ee0afca34870512821e5425787e3102d1c1613b82c102ee4db4a1d42bf83d61b643008125057d02ae3cb82c103d605dc36c827701560d6c1af895911861f3c95f84c912c212bc40b87df0e4a20843f381410222206c23d8329089e38d438284730c021ac435c8b810c4d1f9e160827702ee0b44ad6479782ee1b64160827701561e5c4ac9267257e1f7c4b087cb0f9e51641678b150e091f3e16080ab024a049c382479786be0d748f8817705821c9c168879702ee0b0416889b30966107a3cbc1770db24c24160472784ee177e435831b0dce38fc329802b09fe0d3c0df823905f90b6e0fb834e85830b0403682da891b102c45143ed895e12f446a42db90a609dc3308415130222b2160c2c11bfe0b6c46383ed07df09f44c943ed91de05dc05589512ac21f9c3cb8d6b26050b6e6ff8f4705b609dc2c1956485b70d641ae80eb07c10b066ff82771e8e4b8213fc35d06be21f48f888668367106c22b81b324e109de055817706b20d741af827712b226fc8f886cf136622444cc827f119e132c1ef809b05b64e8213fc35f06ba47c44d984b106b2102c2048875136e02cc1f08567294223da13bc3ef091a11041f6827704fe0b0428184f10bf202ac017801d06b60d741af84cb23e222344aa83eb02423dba246c3ed04ee09fc160850309e217e4055835b06ba0d7c8b783eb099647c44aa91f7293e22121f6c27f02ee177446f835f06ba02ac4b691f1139e05341f7844b087e00bc00e83ed02423da21f6c8df06b60d7441289ab138a38dca4f83fb1262222405c833503c222d4a2887ce84ef09fc1f7850309e217e40178359003a0d7c1f6848d087209da246c02f003a0d7c8cd844702423e021f6c02f003a0d7c222843f089604847bd427f84fe12341f68df10582140c27885f902ee0d6c1af84bb22f2466c1f5889d1162106c4ce448d86b20d741ef80b310e10fb613f80ab02ee177444a896c84ff0fbc0bb84ad04fe177421f844b116a510c1ad835f03d6514440b87df0e4a1f2c0a08457059e4cca13fc2c10a0613c42fc817706b60d741af827f232e45bc1f5847b089e563c458427f898a0fbc160850309e217e40bb844104fe229c20d88a484ff12b41ac835b06ba0fac7068f6f033606741f0911d0ace0fb44e7840b081221f44e4827f10d60c4447f43ed87da123420d85df28861b6491287268bbf0d6c1af86cf2a9e20dc41687e30fd6180420584092512474c435827f282632dc4a243ef8bbe22642628899058205dc1ac835b06be22e42ee89cf07de44e41f589ab1e8e47dc444841513a90fbe2ee84ad08860fba45cc50309e217e41ac835f22ae0d741ad9143114e106c0bb88a5914a47dc45848a582ee2294458c9ab13360d0c45148a586b60d741af8f472b1e229443c48a786b60d741af899d1e8e47dcac7887d114b1054a7f48998bbe0b0428184f10bf20d641ad835d06be37c444c889522c6450c8ab8485133a22768fb9510912b05640bb85dd063a4ebc438c889130254422efc2c10a0613c42fc817706b20d6c1ae835f0bbe225444c889d0bba237c9eb84b722a644f420d83eb10e2271244ec35906be458c8ab848511aa13049eb48998a0613c42fc80ab02ee0d644b689610bba12d48b148958a0613c42fc80ab02ee0d641ad835d06be47c49a0896d12aa17748a145df8a0613c42fc8177005e0d6400e835f0bbe455c2ee88df024222d40898f5c8bbf140c27885f901560d641ad835d06be177c8a184cb23e22554446cf4723ee2216433841512c920961ad835d06be113cac7899b1356232ca3e88a28bbf0b0428184f10bf202ac0bb802f003a0d6c1ae835f0bba110c4b691f1139e106c4e2958f1356048445842c18a0613c42fc80ab02ee0d641ae835f058245148a785dd0876110c4b691f1139e0fbe20d89c506b60d7c65b894b116a1c9c0f59451059e4a52160c50309e217e41ae835f112a0b048c08439110a131428184f10bf20d74160889506be460421c888508823ddc0cd835b22da387c8c3835907c2159c0bb835b06ba0d7c23d8cb72b1e177c0bb86cf07de22644a081eb2a9e48ec40b43ef82ee1b3c05586010686228c44e83ef24ba553a1a1c6010685177e45a894b0db207ac41242c1912a140c27885f902ee0d6c1ae835f0bba177c222917d087e22148b5888d073214bc45a847b0f36113c65b872723c6252c3ef86f705812256017801d06ba0d7c44a843f089604847b848958a0613c42fc802f003a0d741af9181088204847bb488d86ba0d7c21f8ee8910b0d641ae835f229245fc21f918a8e0b0d6c1af895d196e24d222cc6b90d310b6e18a88f684ef048489241af8ace16da055c0ab04ee05dc16d88cf0bba39243678643035e22e418594bf0cde06b60d691c2835f09dc0bb82db119e13e471f88bd044a22e2055c1af04ee372c6f8817705b6140c27880ab0bf20b5c017802b09fe0d641ae835f0bba) (ReplayFast.packedGroup 6 0x24bc36a954d0f2a1c64412858b1fa6140c489885d03da0a042d387e7082220cc05d458b8b161d42419c85d11c2027428182810b4e1f9c1028241206a421c10ec52b0a22302205dce7b1d1e3b3c29585110a7e1fd407191cf01760872412c8e10a06244c49786d510ba55343ca87190502206c0f685b301360f4c20589170eaa02e4071481d84fa02da40dc7e7040a2384a3a85031036169ca1b481b840a1f9c47094750a06244c10380290036249c13e885d016e102c48b85990b6e1ba437291b3125a24bc48884f912351f9e470850312260c0c188891109fe24ba3a8c20705511aae32886988b17140c48982071126566416591d11219140e47086ab0a06162c48688930d5624b416787e7040e13cc2808205054e09ec7e9906d0f2e090c2c390d28d57162c48687e7040e00a400d86eb04f221743558c99117602dc04f8e8f1d760acc75746ab84f2217413d89270b16243410384f30052140400d86ab064a54ec4978587117602dc2b4809f1d320acc75b46ab84f6249c13c84f300521404102801b064a54ec4978587016e4242281c92d0b1624344498325064624bc28188ba8b17081c908891f23a20b1416185fb0d621b040e081d1069e162c192892e8b1724b43f387510d56244432186cf04f6249c2c5881b11c1162e44986ab12220cc4419882d0f961fac99a858b06e20ffc48b481b8da215a433647e786021aac488820705520a9c3cb892f061a22eca9d95988f2f4db4ac147518ea222ec2ec820706460aa23a8c1690bb2081cac182aa8e4f1b448eb46ab840e081418b82f7037e0be4357834e8a0751f448d427782ca09da27fc207040a0c7c7fb44f1844a163494e85b089231ae43588317237a0bea246c601024a1c943bb882102824d54313846b82224ea2202c32724650fbe17d82f70ac21eca1afc62f0c621b2a1aec52b0a2215021adc6090a710d66941934f103909de10382050cba0bfa055c1e303c221a2015c4bf0ce10096a9a8842803b0d74055802b04ee0d6c4358359003a00941af887910ea1b74a9d812728b2215a1afc41500390d761ac848c86b70d6400e8025083e10542784359803a169c03680eb08d500be7ee9101048641d2015c02b003a506cac4402b804a0d641ad8a8a803b0074012835906b62a2c4c991f7131200ac205886c80570074012835b06b22a2c1f7401d84ee10141af802506ba25144e189b7115a04ac00e886b0dc2107ca2c84bb095e23644ea93631391007645689b701560094017802b003a09e4a9d8881120602dc46c81210226027c731440584f621ac036849086bf10141af827d09231244012841f09e312b48ca4491a3ee00944c0840b083e12ec4cc435f880a0d6c1af8cb7004a22b44e181e908ab049c94f8144880b21ac202827b1205101671f802b09fe08e4055886b0dd6183401284f104f218d420291d12a5e54b4150935f04f61c9ca7e858712ca0c24869440590d609e4147845483bb1814483402589220e5c012801d00de12440ee8f47114609f420288ac8923124403681dd114112460ee848d90a6105445691f7091909d6374863483bb0774075827504fa11ae05584f109fe0d641ae88ab0b0e0f7c371868d08af556423c863884eb01b40eec1dd0a0621ac16582750d5647dc9be427788d602aa13ac02b09fe08ec05587cf23a207240e081d104ea1acc136827684eb02ac306870506b60d7431a82a305420fec3cb827511ee115c485427583d21b843cb830323821e543a887e304e64a2424890f5130212b413a8e488ea313c427f85870ea252ac0d2479790ce102c4aa450381561bac281860d0f9e474431a81c12b2d140e0ee802f0a060a7422a47518056007405b88aa88ab09ec05586eb005e13fc00e952f02420aac1538bef08a91c163718c168d5724ec205886289234a04248886710be43d442b8881233206c2248c35b06ba0d7c20a840b092240b4495896507f60fe49ba81cb0d7612ac4e44491a3ee26044aa8457860e4e1a22ac02b06b200741ae83dd1cae0f8213fc6bb0d3109de37586e9050107760ee82cb04ee09fc38288630fce243c3cb835f06ba47c44a081e9065e0b5c055893d1a2a12bc3ef87db24ca1f2c3b087d1273211d449f812708361bfc22b845502921a9c3558491101e098495a82230ea2517c3ac894b062248f23f3ce3712761f9c13989448fcf1034431470583ba0b2c13f870504fa2512382cf47081224ea2d5c32f029a16aa13bc1dd059602ac13b8e370e0a02fc6f7893a8e0b0774165827704fe09c443145df863a07cc059924a84ef09dc13fcdef015509de1ad835d121e02f40648863293e24ea0eec35f06ba47c416b80ab1c7e21ac37585df057e09dc382834f1c9a07740fb88cf10361f9c412888904fe0fb413d87dd10b6220440483152709209605e827b082a24aa40dc0ab0dd60d3c0e0825a8fcf38fc43585df01561bac15f82770e0a233c98e893d024a02ac375834f03ee0d7c1ae91f105ae1f9c40d89cf290609ec36e89d4903723cc13d841513911f9e44488f304fd1f3e30682c88f2f1044ac4472781561bac1a781f710ae09ecad74705862e21aa1f6c6d309a90b0605e92d32aa10afe18c8c9884ef177c055835f06ba47c430d802f06b200741ad812107da132c13b81131ec23db47148d991e3109de017801d0242177c1af835d23e2)))) (q (q (ReplayFast.packedGroup 6 0x8140158ff7057609744b342bb840e08140158ff70576226a173c27b05210aee1488207040a00ac7fb82bb0db609ec4a642bb85ee081c102802b1fee219414882bb05ce24ca17bc85f040e08140158ff705a24db44a642e7840e08140158ff72422256c0f386e510be54bc4a6953112ad0aee103820500563fdc43281e705220b3c13d894d069212343c842918056217c9b6814e84bb00ac10385f30551095644b8853128d08b601582070f2e0a9a0fbc1f724a9084e2c1802a827b09f4103820500563fdc09e41ad882a24020a7c0bb04b20a0209ec963081e01b44a740f9840a53a47de40ad8b060a02015c0bb040e00a40fd8205003621b409e8291106600ac05681ad045a02dca7e80a304aa097424186d51122089443c86430f1a1e3c8338fb11d3e1d843c08809006e4c0497b82e70cda212446481b501f2053c3df83bb04c2084c83f858f0771097625f88c084ab12fc46241ad89e6140415d858704fa02ec09e81ad044a081441984f30a020aec2c380ad095a0a4443685050b660bdc12a84b112fa420c0ad825c84ab0bdc1028833017604f40d682251f62140415d90870a2213cc2c38567040e419c148864310f202b425681fb0daa4d9c3c6878f0f021d74404937f05ce095433680f9029e026c01b87bf236e083c10992990e82213437842f790da04f405d81ad044a20cc14880ad05824d9c3c68761260212ec4cb42c190d2102c4ba42bb90da02ec12c8205027a20cca3a80b3035a089414080ad095a0a4428282bb10d212c4205897d210625d40ad859904b90aee05d813d035a0894102883310da0964a3a80b305020a440568643095a14149b3878d0ec21e04980937f05ce06d40a482610b1212ec84189971362097694c83bb07f2070c25293c9034906b60158291015a12ec4ab40ad805620cc43680ad24ca2532056c0ad10660a4409e80bb09e61404102822510f23ec484281ad2112161c1ea85a720fa1474843852b073e47546a841ad840a20cc05d813d044a3ec4103906702d20a44282802d29fa15ac0cd8f2d01e60f5c679907d25564202056c02b10660a4409e886d017600a4102801b015a231446082250c8606c446b81ad103a53f20d6c6430daa33640d692ee815b02b40158833052204f443680bb04ba2534112814b25ee1e243c387810e621d9441695510e4e21a44bf92a7057509764199264845b20cc09e84f30a02081413e858701d651d2056c86d027a0a44419802b015a02ec46288d311821904112937f02a606c43c487870f02235c3c587650f1a12549808891075608b446440ad805620cc148813d10da02ec102825d12fa257c36a8225290a02b41278fb084bb00ac4198291027a21b405d8641029a09744a6822525ee1e243c387810e621e2c3b2882d2aa212543938869075625fc11682bba60225d212ec14d10660a4409e82050daa078c69b94e525d900ae103820505ee056413b82910056028e25f82ba8057081c10282f702b2028c04d802b04ba0a4436a814905f218fc13b88331a6e0b0413e883685834bbc0f4888a8147028c015c13d04ba0a4436a8207040a0bdc17c863f02b209dc4198029003602dc44894fd0f1e2024338802b057712c4469425d840e081417b814902b2220413b8833052204f443680bb066a00a400d897d126e231425c825d10d202dc055809f05823a3c15c8eae84bb21b4103820505ee0564462829104ee25f425c8881126e0be431f8833027a028c15d887d10660a4409e886d040a0974844856904fa25fa12ec86d017620cc148813d066a081c12e827d12fe1b442b486712166223441642bb840e081417b8159013621b4462829104ee25f425c8881126e052417c863f106602ec19a83db2162421482182bb04ba1b4c39940a3906604f42798501040a028ca3a4833852204f44368207040a0c4418a883327b62312148c13d10da081c102898505220c0c187896b27b62372148c207040a02ec09e8893044a25ac17b81590521224e4368985040e081481a906720da0acc4a4888513ae0b44459480f8c7e19043219488857b1e343b08795066a02f40f6880f057a06f2448c6d52a26359442a485385960b34457413d90da242442988eb0daa081c15382a90222223cacc81e923a2470447187910596049409e485391d6081c102885306260bdc0ac88b6911b0aec3f5485390a623aa444c96b0962257a442c20723a12206103820505f20bdc35c938c90fb40d47cd8243208921e605d8205044a0c2c81a486d840e0aa4436959890eb07041a7487383ea4c42438c87106060c4403d896a90e323a4183807b121121b6a9d885f840e0a46ac182a6817702ec138885f0522102c139887e90d712bc4bc4291852209cc4d0458b99b24bb42c54867a76e21ca431c6e52651217e05d829110b7105442d485d897a265a42dc40910dd215e10382051a35214e18388e8906f20dc46b89d3198a271a41bc6df106e23744e6814d1a6d20de2b488b7198a23f2419c8eb130a0c2c4a64825920225fc1818962903726c446688f512f226f404f8cc48fcf006c279882a8ea30744136458b90f609dc4324503860e544a148c0db0b460a4205dc0bb1176238428189132502246a05dc0bb065224bc3f3850312264e1c48d40bb817609f405d8927081e01b448a40bb9036140c14085830a0621743f388e11226) (ReplayFast.packedGroup 6 0x6b613086a925d5053e09288b28147053c0d680bb04b20a040d6887f10b215a436880bb0b1a00ac18083170646219405181ba835b216413d8869068e1e543f181f110cd053e015814f064609ec01580a3062e02ec0d6841511ae258c04f92f7268e4d4a051c029003602dc330809d09e6140425680a30776511c1f1414f8cc20274015814f035e0cac13b80a2835f00ac18e8411035e198425d822707722222113c4ad0a0a00b41dd815b1abe080e15e84a4835f12ec4c5414f829e027411381af098a0eec9a5815b1abe129431f820308220b02101c09d00560c040f6820325dd0b06282802d12e20af691a9252835f02ec0158301057a23ac0d7880f12fa0c744a6815325d61e243f183ec857b00ac180926484c700b40118029003623b4419894e844f02740158301044e499446242278056198419582770602081c10282270d4218fc407864105fe23f40a4940e844f00ac330832b04ee0c04113809f04c625f436993a084c707bc0158301040e081436a92ef281e159c0a482ff0d5e210a113c02b0602499447542038ace210a0d7c1e7113d054632890ac81570924817409d835e053c0d780ab0056027427f8329040623244ba895311e2052c04f885d195102760d780ab0056054418e809d081626a204ec20312ea254c04e86e9134a13e44cb409d815623c44ba884b0176089405e85030f1a1d84130858f0b22162401583010f0250fc3c788090eba190c36a81ed03f616dc2b3875b04a619b404e851b25f23472101c40b015505460d780ab00560c0405d83350a0a081c01680290036080c46488c511ba164c36a88910f1a1e3c19580b7057a1d8440488cd05ae09dc131930111a610d41138641096a4d6c3f5883b0492090c2988e7702a23a02101c1af015600ac05d8505040e00b4014820500360b04427832b016e0af445989bd02420b5c13b809f022610d472f8e691cba398472d8e6f044e03ec2e2852b0a22080a160c0ab035e00ac18082c104ee162c3ca8891015606bc05d80bd11d625f425c814d2aa21cbc2fdc7170ead162e38c80bb017a1d5c15e42c1865600aa0d7c0ab10b6102c13d89a0815702ac42d827b10fd02ae05588690582221c437885b10fe06bc0f48850835f216443486d50bf6219413b885710f61abc35d84b110d21b54015830123821e3c40481af0b1502ae43482c1110e21bc0158301017621540558859065609dc448887b0f1a12e4a0b88db25d90b06015832510de0b0446f84ff10c9237e0f886e110b217ee01583010176089490291c08b57089490242bd80560cac13b80bb017a0cd447e88b7121223c44758641029a07846b285930daa16ac3c681230fd617ec15e82c911c5236e3b08249260110b632a842d1a05232e262815b1195236626280af07860f7a46ac06319bd234645881a2919f1abc98f48cb83e648c2263c1f50dce0c9c0ad8d55098e4c3a463c0d90061230e0f794be8a8b50541bc4543a6a20f448f844d78a8a135c2a148c18a6a546245fd1cf19961bc412c8be68be3479c725401d803a17c245ec01d1a5d22ee00e95a491730074ab44659803a196245ac01d2b2522c600e9314915f0074a9c48ad803a550a455c01d2a91229e00e94b4816300740584147803a051a452c01d241d055e00e81569147007496c48a1803a32b2065c01d0195227600e8c8c8b3b00742ce489b803a4ce244cc01d2515225e00e926c906300744184895803a484a449c01d240d193600e864c911b00748e4488b803a472a440c01d237d00c600e80308a0f0074283487d8cc6136243cc39f0a5d21b64c8898690d7090c1278e8c90bf39cc1248f9490a712cc654484da06e090474c434183d20d02424c20529d9084e10983e0907b129c394483780723a12419c0bb12e24dd44c648258772255a241c1e5090520760f293768a071b54281479781a235c23c5c4752a6d1cce0848db48e4f1944a2740cd8a3203322dcc51d0b711b7e2888b488d3f1bacac54215825a0852338c6e1298115ae18f94ee892b022c9ae42df8b360b7a06bc01d04b202ec06b448d861a2c7a241c6d3266d0aee19f8a7a8523077c51c425d872e51da116c1df1079084e1f384c5078d03e628a856c805700ac10980f8827b132499640f9827a03e442f80bb066a1414279850109f60a4411682bb09061234475890111c6163436f93670f1a4ebc0ad88fd0c961fac300825c891b02ec09e8225040a03e41039067206a0aec148806d20da0acc4a1840f1271120e42f84c900550ee605d89b112f24dd447a42bb8522217c059885f0056081c26491bb058508b613c8290827b02ec12c813d057608b414042bb8056084e372821310be132499040f990be0aec05982bb0772120c13c80f8890700ac15d8207040a3fdc4a7840f04fa258a07cc3b9090600ac10382051fee02ec112830301f225c42c1840f1049120e1dc802b0a0a13cc28084fb1a3e51e497189b8877301b415d425d84ba516a07cc20529fa03e217bc27d12010b9e068875485770aec17b82e706060ee40a981ed017602f419a820704ba223c48286db05a20d243ca81bd024a049c471921111f10ee615d82e706060a4401586e510be160c88188fc85cf0b9c01582910dca217c1dc897d0b06440a1dcc2e7052223ac42f802b040a160c264886b0d3d0bde17382bb10d20c0c42c42bb840e)) (q (ReplayFast.packedGroup 6 0x7ec1ed8cc709a600d4028873f00f237ec2718d5283f737ac2a78ddf083a378c1f5842300f237ec0fd8df70a2613341ab44d1833e361a1abc6c70d6a134402885b7073a0d5a266c54907d61b1c35a84d1072e01442db873f0b5a267c39c85450f6e002c1da441d9bd6153c21180791bf607ec040836915b60f3c2458d8b1bee331c124854b00a21cfc2ed87ff1b390dde01b93e686af16b4632407986ee01e4663848b1bc602041b484cf1bd60f6c92f854f08f237dc30d8ddf00a2031c1cb850b0e7e15040e7d1e108a501e603c83771bd501e61bb807900aa00d41ab407980f201dc0e74357a7fe0ddc6f380f50a9e377c063805700a207fc1ab86f10e821b7c698437781020da49ff84d1278e2b7c02283d70a460f5441583c9072e014406388290e7e07fc66b8055006a0ddc7008e3d1c2a015c2a4850b0b5a01e41f5841d19010dde1bb8e111c5e12e622983eb28061eaa247ce3d1c2a14f466b448b81020f441b444319a7a5064675442386a20d4c6ef43b9849e312a160c26f04690a16013823a83b30e6c62541d58486209a008d2230022108a0e7cde315b6362a0e3ca09096228120d7c1af1689020614280810772133c2f9847a810307540ec81c7039e36ec0408430856f0e6c16e4081891e122c15b83b901021ad40e384cd0581123e35a86c30c75122e15b8081091d10c615b808128a50b06168958b189d0ade14282c1056e0204266805110524f1c71e85ad21d10b061608439087a1af41dc86b5095a0adc34d8285054a33fa160c6bd07721ad425682b70d360a149ff82c11bce111c21842c1850a4ffc1dc82c10d7a1ad425682b70d3610c61528d0885830a149ff93c718c50ade1dc8583010213e4266840921d10a161dc84ad0d7a1ad426784cd09a21a54160951b0796009c2188285056e38cc21c8dfa856f10ec24542858d6a1af425683b90d2a160c14280810d6a1af425683b90d2a160c25982b68773020425c83b915b912e625784cd097a12ec5ac42c181020b0425c84f907d613fc25784bd099a100c59f44f989f212dc28144b99c4210ec25c4503899a134425e8b4a89ff13fc21d84391c1e39041d08dfa89733844a0c84b889ff13fc22284b9283238946fe83a11bcd13fe71992091c1d13e626684d1095e2d2a25cc44906e90b0604083b905822b721dcc081099a12fc99d42c18b060b0425982848583160c04082b789a22d442048b46840731242058a46810302040e38329095a073c10181a301660ada13bc03b1aa5080e04082c12832066408884ad0d7a1ad426680550772080c13b84b90a46148434a8ce715ea338a25cd3c519ad080e256820287735064088805519a610ec21c8cd719ce4f1c663427784ee0ee424284ad00aa080c1e58cce891711146f343b980aa334a160c2c10102133419482b8858313345d484b1175a0ca404042bd975a12c45d442b9897612bc5db4081810212b40e793af056f134415b84af096232142058a6c856f133426882b508161dba15aca67097629c2040c4ad038e073c0d281a7275e1af435a84d10d36160c1ec8a6101010a1626684d115ca31fa13bc28504ee2b6c2a68d4d0492348a13bc48b049e09da142cce31962334c1218485135d09de69c84851a79089e39b92ea8407071c0e781a30a76044402a40818d7a1ad4088805501021c7c29d41fb8b7616f46f394551b4106f6ad885b683771b04359859f0b36028c31b41afa9462cba0bdc60527dd05d61838e0a829f124465982c70d5e21d207dc5b52af903167828241215503062bd85810a0d02b62be85851159028e2fa85ed0a0d028607a84410841027614e82a12635006e01583010176028c04e8887064a13fc194886910ca215442c81e30296006c3c4879525424baa00dc0bb029e0304062809d0056028c443832910aa13fc432814b10b20894192886903c600a400d80b7108e0c0410381fb040a1cc43e68175015a028414280fb10c24844442887710a24eac44140ad813a028c443802b10b20c9405d84ff10ca089412c8207040a3eb4140824f0b0641a2050c1fb013a028c443802b10b20ca442a8205040e0c044238029003602dc192886903c602ec27f8865044a052c0a780c5018205d405086fb0ee21d4c378874102f606bc10784db051602b4a7382b3206d02b604e802b0146221c19280bb04b202b20d7c09d0056028c443832510b202ec27f8865044a096410280ad1f7905ee1028567049e3e5442482b30e42087a0bace751d3605d4088803b01e6540c3788eab0e8253420a7c09d0056028c443832910aa13fc432814b064a21640d780bb044a21a40f18335040e08140a7886102f640c483282b7037905ee05d8335040a06f415c82b52065053e04e802b0146221c194885509fe21940a5832510b206bc43481e301760cd410382c3024606f204ec14f00560c9405d809d04b24b8c140414f814600ac0a781ed03c2261419188dc829f028c015814f12d609dc18e831711ba242405d80bd0eae273446e814d1212027c01583010e261cac0bd84b71035053e0518909017602f404e802b044a053c0a4814b02a623744e68323130a06ec38887170ec21e4c13086a52a8d06ee05d80bd01c61414016801b01360eec6af84c50406545a0a7c0bb017a06bc05d8335040e06f4091814f058625220d7c0bb044a00ac18087670f12) (q (ReplayFast.packedGroup 6 0x90c1278ea892fb541c7dd4923853e248a39dd4750e7609141258fbc8e333a0c38c8eca92f71af4195497989d613dc2fc4095812a22d41e34977a9ae427a3ddc45307d61eea4bad03f21d643cc4b8c55101060faca12845292db41e411f90d292d70e6407b49598ac208da4abc95712b22c841858b388e2744ac389902092d3092c7624967849a093c75d4965849e43824b1c24f203d258674382491f75235e11a88d70a99257e24092cc92bb539c4ae82492a01257673c82431d39256e8808ea11fb9256618183111659255e1878315061230a24a9c953188e0c2c60e49558dca1a5a4a9c311060630ba4a8d1df2569253e4a78ad7155a0b3456045d58baa0aa24a7d41d05960b44602494d8aae1d524a5c04b2a2925260498e1a8cb70bfc32b865a928f0a3c1954945811a1592243c487097e12c45ab49438c2e228a4a0cff9075a10fc80b493f8d8a074c23849378d7224da466c8cd0a9924f62ab809892771a3c28f89398b16161a493c561124d24de2b28610926b197482949339a924efc80448e1951623846e1839f000924c63118fbe925f1bac2e7492d8b0a15f4308492b82ba076c08282fe8a031404279858691af007c46b460f8b220e4c3078898924f0bc411b492385fe0caa490c3bf0ea9247e77a86231df105de37581768d1701441c9467f8cfe1a2a48ec61106e9246e0518634923313dc92949178c1a1c1248ac4470c39244e30e844b224924462aa86570a0d243e6e086130a0d243625895b6921754fc240486790ce3172483c3830a71241625784bb18ad0ad615a84af096229b2481c1eb13c9240600e93ec8cb7196c283429b85360bfc32e842e91ff102452e48fd892e2b1a47dcee10c463b7247cc44108963bc247bc4cd24a523d67338e71087e39a2345c68b06e923c69c08ac691df2dc41f048ed98a22ba41658c1091d3188c8d148e789762d7a472c44b08924562470c5910721184630a86110a0d237e32c88dd916a12a22afc55f06e9236e3f98db282ff158c92480a302fd235e01381368ee322f43b848d59faa3f7c2238f0a89a7134c0c78183109d234e17780930c41233617781da919319f43448374918b175432f48c1862a2b2a459c07b28d511a60318468913f2204065809891372cd41848c24912b43448948623225922463119114911353c4472488788c6076a3f6c7ed0ff1220e2e5956e90ff1ba4051887b915a18d243bc11d019508a6311850d045121d65038a3f090629d2437ca350596292a434c8610d721c121f7c08b07de08d2044c089016d219e9f58bfc90cb10742c348618be61b8c34b485d8806291242dc1cb0386069242cc6b90d5e18d2423c859108e2cba42cc311061e2d1242bc1950312076a42ac429099521468038ff30872400a39ec03d1065002e8f191e500161cf22a1c08b0ac649242a183c68f771eec20b484f826e076a425c52910651076456841c90931a0427f4847862a311a419c50f1b9920be28791d50a5d20a65e68aa505a22f5240dd2030c72147c456480f9d0e188c74540ed820200c2073c0ed01ce076a3f4c05b279d1d5e3ab8a148f9b48b415547c9911611ca3e0c3c70f6f22d4253425584aa260c44f82cf126d1d6e207875a8f2703cc3c4c2b304351dc69f882aa8edf2dec104476798324f946c4475d989a0b2c606475b8806302a3abc25d08162e5a3a9c51b16911cfe1e48f3a8e730844273887c8e6f00dc71880371a1d1c8612785491b251bc637887211dce090484b47218486093c751471f8abe0f1a37cc66909b1144ea5d8a4289d31044a5844858cb212a21aac54906aa144c2dd86f924550046289854906aa12142dd87e909d21ed43e080108e330934389c24b1ded1bee1e184a48de339fc80582491f691b2e7dc8e850492409a363c2431fad1b0e25f84b1167d1af60b0815d006111a6234932e8b830ccc09285c0829f0a3c18b814e8d6b2ed42ac83e08d4b035c13646a18a1a473234ac0ef03b5193e96184328a33146494846378302076a30ec61d0c6e3e042228f5c8c6f10e421d8f668c3b4b747c646058ca60c6c34c45d38126076a2e8c643061a1f222e7c60b08ea18ea2c9c5170415014602888d48b23014446040fb80a203ea1afc05106bd163e0288bbe8b1701445fd458980a2363a0b5c05102d5153e0288d808a9b01445bf454580a236fa2a0c0512b5514ee02895548a630144a4b450380a2174a27fc0512aa513e60288d0689c701442e844d380a24de2267c051272113360289396891f014444d448b80a247fa218c051105d108e028864e883b014444a43b580a247a21bac0510d95076e02881da868b078c182834524f90da6456863683f73f241598fa2818f0ff49984081806e00d478540798b9e0b1a02ac21725710146063805500f2133c0408cd724be11e430d839700a21cfc87d8cb08103122c063807906a202041b484cf00a20dd4287819b07b6518408081fb1a7210c46a68d271a8217142a78479099a34d21abc80308a5002e27084df076a002c1bc40c780f200f4063861d00a1031e3ce91d90f36478c0fd835700f202041b480510e7e143c29f85ad1a9a031c1e78d3908a634d42a78d4086af35dc03c41fb80f235dc244807981020da403c83d503f601e4040836907ae0f242478d4083f74e8c03ccdeb0a9e377c03c839d00a101e6698808106d2) (ReplayFast.packedGroup 6 0x37745c84c0798221024603438f8c220b221c6d2c3071a0e3c29b82c89a6b4da44de4d2f8b4634ba698c0f3050d34061218489211911a616284690585091e1238d01213e09148954d0184a2092484142479d4a3bdc1238eca92ef34044bb824d0486420a680cd01204134be06d826c9a4f011c073811d015e00c2691c40b15992afe1888303157d347e1ba85910c31347600a95749a37184416240ab9d1602ac7df4cc78ab21bac1a78c1727ea15124b6c247049a3eba327c64f27e1039ea3087a901fe03f4073934292d325b47f146ad8d5a331c4b48fe292cf042414e48df91be4982356ccc712ce1ab22f4c08d07b9178e2f484db0bc534562058ba4901b15a40f586d9097e08b418a93f713621f8431186a91019343e06095789a13022c683c267292534067db82471fd133fe45082e699b3182c9014c95813e3252067c0cf2895331e75d8fd3049e434a62ac8a107f1262e25e84bb131530d61cf8dd2800f001c58c4a0584963c024b1c47d242232dc50294b28e3f3bd44b191a68943521c899449b893612841ef449d87ce0f8424e871e97433b747fe824f22c9266e76a824121150e661ce839913352c9e27e8ba0902b30d4593881518a91c6666383928e271c4c66c871891df084c4774cf7a25616b48944ced861626c261acc35164d33ae23d83a899cf199c63fcc7f081210545324c0f824a303a671d0171e2e110c8114cdf88ea548a66cc2511c45335e80b85c51f91334e28d91b08e7753f439d422f845e16da667c5ad1ff9332e7af904b04ee456a663d2370b2133163408675123927564ea83e099630dfc1de8506995b102c5c64b5793ca102c561419783922d5a0c5c1970316076a654c403174527a645a84aa851b27a420a828c991b00ac0cc9582990b081c45849378d8224da5b0cb6108f531fe53a840b191d319601e923898c7222c23783a508e504260828108963b119c22f83a891372c7444d94dc98bb030448ac5970a71244e36286b70c751876489861d0892245262bc51f0b1619d42c3482f8a5220ba627c6e30c69313636086b3279931265618409159130be00e84ca8abf169427f455b8ab6157a614cb51082a280a612d4df1bd2100c5704143828607aca37435d86ba14446a144e589ca14ba60cd39d1ab6167c17349e993e210244f44bcd979a285a60bc33b0c1a162a4cfd2b3133d2f9e01f8be697171b8c43d4a15942a2e2a606c6e30d31247619d891c82db3bcc0b68f829817183444e46b589ea13b427e86b4980b0abc4a382aa97fb0c749244bfba2b63e1422591a8968b12f425d8b44933b00e44ce4be7806e00ec733415d8056025c0ae9248979b10545d548ef91de0f9a5dfcd6d07c12ef620a8a0c91fb0f8447e83e6976f10e48cb4b558a22000a599c313183905760ae803086d31b8c1b44b27964e2d541838b3297531c14a844ba189de161a5cfc24118952e5eabf83de90eb281c43a830d147d2d365a6840b140d2e0645083fe96ff10a423d4b7b8c222b9a5b8c7a90c412d7ea5680351d052d6650b840b17412d5e0e081a096970e7c41748b383d254c2438c27d116501e62eb807883ab145c0ea409d8b9a027232bc87100350a5e32b82968df7079441f429982c61bea096c12d053118163738604968f1b6493340c1818209f400d4b3f80d6019c036801b006105760ae8dbc9673093c6c9489da4d222720a3c02b028d09de2958276965b225c29c4b21a13645c482e89712305133e9ea8217099e06541ee4b1fa2b2457c2248f5e962b3fd47ce8ff312e23eca57ac2ab0e660aba446c6d90da63172163c2c724d2223248ac43d122a455a573d26911450be663d8ad905a2311a15bcfdf21ba439c15b9104821304240ed4297852e0be2572cd0f260a48aa11ec8a504792b7e445846e95bb0c146174adb80d2220444584cd08e508f6049823c9227449448992790c392ab63058bbc913315fc37288990c9a3702552c481001d2a5614182e4921f243c1ba4a5d94ba2a52241c30d09052a86155831f05390da645683690cea0dd251aca35152921de0158877055d2a4e14792d082330c1408c4a7d8ca6255253dc6bb0d3529765508307152528e608e811f006128d6550831314f128565cf831315fd2816250849b2a2d25ee458897a93b316542cb80a327d9275e2c8868a93ab16dc4218cf690ef047c43b49d38056069c0d480431161237e1c1838511bd274674282451f71273e125823f1d4d27368688fdd04963b024e5c2f525e527260e48099111926de9ee89b6938f0c0c18782d114f927162198358938736c46c1823f1a5127068428ecd04823faa4dfc51f0bf11f663ec804c937b53544de8ea5047e3a0a4dec24504963eda4ddc3a506b526e628f89a4936f34ac66182411b0926ce25f8b3c93631b4c92849af9dca090484a49ad95ce12c457649aba04a090485049a9876a0482427c48b109d1db63b69369134f007c1ca49a589fe17e24d1c4bf24ad26868b993bc933f14ecaab8506933b00f472d499ba11e090476e49998c2614e2483c613120d265e84d901d1de5264e120908c9323132c394498f8056007434b497d92fa09344be8243210d248e0cc89228d871b0ca4c8b44931b1adc36485b6931712bc5ac4989a0da3f4c12190d2909b21347d449878d62380a4c2c4f50729260e195828f05fd260601f83ae92ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x339c4e6427f8132006c15782a90202200c19b827f164e2d3456589d090070abc00d8281067a200c5a6c0671a4d200e14089d101320abc15481010036547c603809907be0aa40c88b4d1402492440189cc980f168c5fac3811241178e3f985e2959754bc0fa92ff0d622b2c6b54b77a0fa0904764415b82b613bc92c4803851e339a04cc099055e38b440189d0969b26f4500480381322c9ca84819107aa0abc154810107b60e5c00d952f023e1ac435786b300ce24841d4839525861c3c9c7845101ca280453188030e9d0266140806b01321324a38409985520abc1e783fd067a0f6c1ea819100365424593947b013251c24e4c9c9071d0aee6c982ba9597547c4518d6f015e38ea555c2d117e90e061c08e0094034f6455549cf87be0e841fc427fa4aa070437383370c0a09fc22c89ce93a301aca3849cf85921512401c489100527064e789d11381250e13f946a926322442608c7e91232d3420a8a01169906460c88e29055d1dbe490839488632e241678b768323064423d801b26da2c9c157826f023e10c405793711bf2250c6b5443183224db4593950908f6006c218852107aa0e8421392ff1ba235aa218c47b03220abca97811d05520a0c08f86b30d9a4db42278169072e006c03383a5167e380c49092c300e20f3c2188a6318fe1dbc24488031596092c75e48039122092c47d476f9bce200c7cc8fd71cf21dbc7ea480394c6379c40788030c46177460348039f564034800876f8dee200c2974431a6d631fc5558bbd086217746298e230cce0b3c806901507d62a62333c0370edd10c620a8a168323064423d86670036547c057888b05020abc19e801b115610c2333c19103520474a8f847b05024b0c498866704fe2cfc04b86a499cf28cc20a876692630e9c1ef46678dde11ec1409529067a06440d4811d2a3e0e5c00d83cb19ce199c71982671b79199e5318c7f126237dc56586671d8d37de25d8e1a926324c44b64ce78c8e2b2c4b68ce71c4506462648b2707b60f3c23d801b055e0aa4a0682810133064408e92c311560a7404c82311bed38ee45881a69c6f341c1ba4e33a492025c10b93512a3600c41c093809c6303f42394e2fa36a438a498c9cf126138b69b68e29808651c270dc93105ba536c448c891222124c64078931048a386c7f8493192623eea712c55925a24bca142c28506e9320e64e8a6b081a320a6c0c1eb1b0109ae135944a84d309a414049cf939e2702350c6230d41388e7f28c4b21c537763588ddc9c43184428388a11c3f0dfc29c4e1b8c463fb270bc91105f9293e7358ef908863bb24fdca4f13f629041828a089c2b075c36487549c270dfc2cf83f89c231d541fd859f0725175e2eb810d1c1d1fa63f4806e9c1f231c706c8a10ea92cce7c191a50886464a0add3fd02b62cca704c18f0306122a702c0192561379e6f385b9200214347fe4e0383ea274a700c8c707fd37fe0808b3e91f322d447c4dfd8f522a8c56f49218062231c4904df19be2292a6fdc295167d301e5c48de10c56301a6fbc11f111606126fac8ab15b930c620a840b1861239e25e88e6976f10cc5db82ac9be7061468e4b33a4b24ff427b848495bb072c0e181a0835f06bc56e8b3305ae0c340d74df1881210545224c6998f2102463447ef8b1a1fba1bdc05706f5231e06a88c684ff1acc13f4def8d6614e222cc6b108b128062048a0093330e244cc4deb80ee369a0c2c191030a076a04cc185023e076c04c888a9bd3193434c4de78b72146c2889166976f140c92c49919322385a56ecadd188d26465db844513212ede5db915e9bc712c463544a582b612926f0ca6b082a32726efd1e72569377635c86c10d8a243a4c8c43b22a120f64c8883d079e12aa6e8cb612421365e6cb85709acf467c93b8f7d087e3d8a142c56105ea0a142a248f98cb212aa47ac8f511f23b5c77044279ace109c2834dcda7e21974a594dcb84e61eca6e0c32b053e24d22e9c4bd083d023e04785d29b7f001424480848b2713642738592814f00640534a8da896233253fc21723e123064608a8d14fd230618788c085d70bac1614a1588c2347a3a8c7510f9d269e16f89a6908f211c50a4c539d16312c7704c1398260b2c6294dbd88ba16226ddc27d003616542cb89009b6b0dfc1c4847893b327642db4db386224e1a57dca7905962bea5bacb7513b920e636a88389b6331a42058a5a951b0c445464d4985ea35225bad42114212a5e5ba8a969b4327dc2058b009b3b07bc1f645d58baa35aa6cdc54b1ae11f56369886681f303e43ea45f18be2515a59bca5905a2279a58bc09f05770aec58b8a7f059e2cda567cc6f159e0b4461e4d2385a2348c4f34d99946610444a74d97a4420d924e4c1d11391364e18a830f10cd363e5088a1d05a227726c5c3831222243a6c4c273042d3616961847a9b0307bc0f289da957f2afc4f940f9a44203e26bbd4c721c126267eb8faf1f3225c47ec496da1ba12247ef496992d225b44c44acb9fa612248674abf88162b8a55acabf15960c2c55a4aa195420aba387c29d27e21c3a6b8c517285e08326b6c503085d35ae15493fb055d1bce28b86f29a9b03741da4d498ac2197a124cf2d1cca09247aa4d438b3209f4ab393429a83232492a4233846609b269ec5a31c0a036c9bd46038c061bea69cd3a71539345668a8a1c9a6f) (ReplayFast.packedGroup 6 0x1f3c4b145b1874e38b2065c8a5074e02cc0f993c509e6010ca8a93d3060206740c1848108f20474191829f01964f0490893ed0916076c09180632b0e0f8c3e08e8d17fe16c2746cbff12b9229602183a71c0a048413acddb114a4f1427984ef27a633e4240847910b21f2413a8e8d08691d6633187589d1b357c528426b87f209ac1fd4e81993e10545364e7b839207344664d399a72093c1268e8e9aff22d421a4d39a08a092c74c4d37806e09046bf480b8f320da23e0c205012e158c10b803126ba4e041e484cd0f810d7601b835c8c3f1af492645b184fa34e41a08d3689e315a436b858d0616190c2d8861f09e119b62c6856925ad16c632186d72772202c41685b10c4619b2624c27d189108ce283859d046539e63488c4e93771aec4dd9242950b16ec5424e758336039a72bc517048200dc38487450419368625f8aae9b2f160c4914231804e005c11886a4960f48042f1c5e30f41146622585188eb300dc58384e12581105e20b90cb0eb20e7c1ce90bb217a302602288a48eb33f443ac803f006e42ec75c8da11fa21d6401b8eb9007e42ec01984172072432c29585110b5a14fc3fa91e3114a42f422983cd2181229602f83a300dd1d6681c90cb0a563f442888759219a16b460447598eb23ae47e883d9091242ea3accfd1219640e429585111812432c2d690cd21963f44288874d0e921e8c862852f2176196e29093c4882f40e48658fd10a22105c85e839d0cb61d343a087490e8603ac8f187a323b23ae4229852f1afa430485d83cb2199196e7e8803701d63ae220bc65b082e42ea32dcfd12b36432a20bd0cb082e0e5c13e80df01d609c413c8eb9215e1d6423487670c8e09542d68d97219a229490c865a8eb33f44865851127da1d6410b8c0120d5105e06f9039219614ac7e8851100be4f7c1d184eb0a420e4486683e90b5a14fcab184169b430f648664d979fa2093c12090cd25e641aa678c60d189d1a560748694904f084459c874309ba502a3acc05f008a0dbc275839105ce01ba384c0770eb21c2490e8cf101520c344134d3d8a1614fc97287a68f5f50043d74c0b921e38f25e8cf0b1faa11047ed4b098dca16da363d0710d8e43aa583c51b17a2083a57dc6e915f5059e18b8166960b34f41404b03835205b445b4aff8d1a26e257ec5ad073e365a4fbc14d24dd22de45b89f695f718d42db8a798c0e182406049f7960e10544fb827d00da395a45bc27d13ee104453c8aff04fa368457d837d116e2c0a57dc59904f62bf443193251a1a0fe41dd806b160a107c57d82d118162c2245bc27d1b42166413d8afd06fe22dcaa28b08916f22dc68784fd09de21fa32cc3bb07be4d24709836b0cb139a620f8c429a6b34d438949659faa259475e4e6783760ffa71bd35d1c6d39861f0821712b9153e2a783de933b2f9c4ce4e5fa6e635924b5c96b0de139760028cbf1a5253346c14e5b84fa36466c88b7897ff09f46128bf905961d6e3ad8bfe8f93182c3e44a7b8d6629ea113c331017a089a72cc447280904ee266813a8c53177431493b680c7118c0314a139736105450940dd80b603726f3c1cb1bcd06460c8870698c31b6472c407d80fa31820b6ce5b273e05b272dcf4f1d9605bc8934e598dba2ee272bcaff081e2c1a6fcd50908a237e270dd4c92011321e344867d0afa243a60fc403190d196ea8485210a02114432d41379c3646b2031c063026d2cc68048fa71f7625c4808405580aa24d2592d46517212c065808c1f164a0c0c5984c1f86120c3c60f4e4d8e4e54242424d3984fa34e2724c45f11ed35262718d4906e9309e6138b949c8b14ac10f4e4184b202ec1ad8233014527164e282aa8c8b512c322854c9c7f407c2d690209c7b16441c9477385661dca719c4330555025604a83e0961712f425d8b0a8fdb142c2d687ed1af938b670182a89c534f441574e23a63615742654e1ba04a090c8504e17a8ba38744504e038a4656126fcc02b1c2d37de85c916922ca414411490e097073a441148eb096032e345808305170537d6150865a9be337742394985846a08dc00f89849bdf09c410b4c578d721abc62b497f84a23a1a4b0d4d912c225fca6c4cd3841e5344669490383e2240a6f3c1d1021e231a6e8c2170e7536f61218eac837306e40714b73883e2dca6c9c597120d35362ee879f8f3e287a693c50f06c533b61be8c5498a737c420a8e58920707bc4814c07810e03725a6c0a728c12b2ea6d8fe69587190c6764aaf862a26c250ac555142a162a30ac6150a812aae5578ac2952731fc2ee83668d9f1ac46f7466b8d9e19aa1e2c3c5055d24c6498836693a31ea46a6812090df21bc4f848ff910a23fa3aecaab0eb926d60158df4821710cc08548b385a222ca4ccc0d92655263e2cf89988e171b54aa5423381a608ca2aec31b0e1509ae2ae826a81db081c07648bf803609f44da42f785ee006a0ffc1ff117d133e9b884ce82ff08140bf48e1872e2382307c6b10c1d227e034889e91d31124474498b8dd621ea47fc60d1235004621d80109177147c45d429b863e2a4a142c6e3131d042e085829a84ff262c9cd41919a0e0a1204cc27f06da51c413f809907b2006c4e8819086cf0d9c20a88fe93a34db45938aca832309fc29080990322250c1e583d9236e1d540d4811d23760db400d82810d4a15641c788039402)) (q (ReplayFast.packedGroup 6 0x24feac18dfc8baf24fc4cf4381802a0e0211ec2070bad0816102823c81cf16c40734a3598922d5a460c8c114692b2e28f8cc4955b166437484ff10f52a366ef945693a70eec173401d803a54aa4b1c60d11450fb60f583ec819f029c394409381261144067875b80fa01ec3cb40cf80d201b40758271042e545a049c0930eb618e42ac827900da033c0329327012e258c4e9894f2951274e31c85a501c9258e03692c31c2201f2049c27101252386a9e94f281272384a8485590472024c10b93dd00da1a54728826b00f9238603684810ab208e4049875b004e4f743718cf12ab251fc34a486d9bba22b423f48658ab24f74546484983e6274a3adc06d0a3e156407584510d1a09c411c8217002e545a35fd3dd109217341338e248cdb1cec4db8085048a348224dc49b15960e7c0a245a5881e1d9a24dc49b29b608fc125839f1d51126ea7a839f16ed0d26368866c828b3a1c7dd824529e902566e883e080fb01b404a807d02460d2413e8c2504f22fe45ff9532812b03ac1a4814508aa09f403680df066e1adc35f93c117fe01943ec8dc31cba23846948e9927ba371203ec0e901de03ac1a4814508aa01f413e806d0d2a0194034827904e22ffc3ad84cd09360254545843510da53ac27b84fd09de16944328e60812b49141c8845b09ea2ab4a8480948eb701b413e807d08aa051403480650c1611cc922839109ea2ea404a4349a58601f20a2c07d00da05141c694d31a090516036827d18ce309413c8bf90db22ffc0f483490f221c940a281250eb5115603e806d06de13ac6ec8455090252a46828b3a88ab01f4961806d27a601f430593cd0dd61b3422a836f278213bc34a896302222bd222ac06d06de01f413e8c25024604d413c8bf917fe07a422a94a9279a1b3496d4b3b84f22ffa0b3c32302cd115667c80e480fb1154036827917fe09f46128bf905a2319c48b807d167631a461e8bac98d31154036827917fe09f46128bf905a2319c48b807d167631a461ecd65183f1e543f186fa97e73564415407d80da09f403e827917f101f613e806d00fa1154612833f05a22ffc633891718d253ac6d98c5e80fb01b413e8c2504f22fe40f4806d04fa01f46128455024e0cfc1688bff18ce245c5d68c1f0e160c443c8872517e60444465840f080649942588c88983f09f460cc40f19511156036827d04f22fe461281e908aa01f603e840f183d2eb6201840f191d2c2e02283a700dd27ee45b8b0b097e2eb24f3c9e7082a2b521c7c6d90dc231121c5c4bb18790e2620a8c428357384c275836f071e0e242cf875501aa0fe429b82e71c2a13d427581ab07151c667a4854f873e3d4a1c5d35f0a9e161a0d5c59f07f206ac1c784f509f636d440d43898b3e0fe41c58e1305ce0e3c1fe89fb146e167c1fc8389071616d470982e718321d540e181cb0a6e385468c88c907be13140ce93930e3127ee27a84eb26de161a1c7c59f07f20e2c1738e13146e0e3a0d7c9fb082206ba1c7ce13071d06ae2cf83f907160b9c70981ab146e0e3e275836f07c106ae2cf83f907fa38541738755038614dc27a84eb0356161c6a08280835713ac709836f0b3e0fe470a8e1305ce0e2c29b858301f616d451b859f07f2385470982e707160e243aa81cb0386074413d84eb09ea13dc27d8537071e0f7c2fc81ab098a1c6418e8d19a6b206820d5c4cb03560cac2ea4cf3a6b20aba56ec85b07b62b7260cc4eb27bd221e28f858689b30d9c25d8c7e896b3f841ce8fd6884b0aac6cf93f08017002c7b38e1919e638b2210cd6123e634da005ce2f19e6002c06f84251f26026c2108f911e3e144468c8c011e6203a407782050ab238ec1ce8f6f1f123064138823d110d10962108f771e3e00dc7c88511049e391c6d2442187963e4c21083c91f1910867c885ad1e3e093c02282111b5a2ce43a087451ede13842a587bd243a017c1d18f3109b2081404b8f89006203c41b784eb1ab64f0c2278f81084a12d42104e1984fa38640058f669c33169c7488f1f1c323e42716ce911e3e3e4471680eb1ce23a6471d8f929d3316b41278b9a9d230e7c7c84e8d8a2216b48f68b389c773c7c7388e3b001612247b34e3b9e3e3e4406f827118b23cc46cf92f29b2f14446cb4e2f9ce203ac0054e2d9e3e3e44005959b1ecd38664c08f2a801733cc7c88f1f0a2207f46048f6f06a614a41ce8e191ce20f641e68f931eee15246be83eb00161fd270ccf911ede011478f8dad2a2a3e4a679ccf31ece0e9c7c44dbf872e12226cbc7af08a533ce1cb84891e3d32362cc84f8965b1104a024b0d958e022c1ef49b18c8212c44d841a38396070c0d14b01a762234255ac88b1be129762c08b2d018126364fd840b160125d64ba9078826304c4161496798a631fc1888a00887f10fc7179106887f259c87b843f21b9259e8da843b21b1229655a8a5c90ef216423d45b1a872026c4c685b107b208aa2d8c98d27c616c435f81cd066e365c15445b1801e16c41cb93c710ed16c636486c5008e003c07585b1191a01bc02f853908f212048e385f5084e4eea43bc09b1b7d1f0670c8e4e8b63011cabb40cb914a0e9c9e284f309de13ac9e980cb0b62501c08088770f8206141e48cf309023944a4f8479121632dca9d86cd12c709f46128bf917fe2c323e0d407008602cc0f993af1c7646ec925805f12ce) (q (ReplayFast.packedGroup 6 0x61600281848dfb00146b646d1800a347a364c005133d04260028108831700140c546c5800a24e235bc00518ad1a2e00288f68ab700142ad455f800a157a33fc005127519b600288988bb7001446445c5800a2b6a2e1c005121d0da600283688b7f001446645bb800a26922d8c005109d164600289d68b1f001433f458b800a1a2a269c00509a51076002841c8b1300142c840fb800a03ea1afc00506bd153e002858e8a9b00142c54545800a16220b5c00502d514ee002854c8a6300142a24515800a14ea281c0050a6113fe002850289f3001427f44e3800a32f2266c00509f1126600284e2891f0014266448d800a123a245c0050915108e002842288fb001444943b5800a0ed21bac00506e9076e00281da889f1cec50043e5829a214a1aec49907c90cf619e885d0a250cf6208851280a300140c08a39031a014219dc3a107b90ce626583d113d109fe13f84b3097a12fc64d4249888e092219bc39b0de104664ab811880a707a40294119916e0464613432d83be4c5a175c5ef0bee141a16cccb11c190b3616b8dd4851737d4195422ba702085c135421b9ea63c341458f4904563d542d6821b07920f5c7a687211cc9086e1458f4904360e9c7a7421b84563d541458f491ea20b3473283cd1e9a152416c800b0cc6086c3f68c091e950b6614593d31e910b361158f550b5a3c3428b828b1e9200dc127820d0e8a487443e800b278e3d3a145c54f1e1a3c8c1158f551ea60a262d68980850f090ca244249888a002a10dc06d049208ac7aa80eb1ea6399428585ad1e9e4f1c786800b0436209a124cf5301d609f438c822b1eaa16b45cd82491bde0f82128ca13081e286a115cf0d04560e5c12884891e91094611583971e1a094473280371ea60e8c1e58f4b1e9a365c791422ba9c608aa128c3d904571c647a98f0d0a222e9c7a4421b8c463cd20e9c1d304363fc412791368437092c128902e83a73a2c782824d1da506e69da848d105a04443c08a95055505f60f0817d0e5a1cbc3928717037204fa0e6c5bb088603d466841c583920baa0d0c3350fdd05c63a78fdc801f003c97e8ab1059a0cb2007cc1315d5001600286b70d8a4f340078aa4814b188c00540a18e8e1fcc5424085953e32e2027c75d15562b8a007c005074e003a026c05f26b1003628e8039041a0ee43a2921d18d23002002c00d000a01342d88cdc800b06840068d47010a344c6e180051c9e093c15293c1009d00160068171010a344c6e181a1053e36a415980051a8e20143a091cf256a381c02f87490f461c3401c941103a6071419e88651b2a01dc120852f014a0e5c06f9358810b00340d08d47000a074c19c81c5067a0cdc04288651b2a01dc1208bf10cce390c0b486fc810b001401c800d0342351c18081711c9e1f04127923f1ca60a846d480f3182a35c45f892c10e821b443b485c31b864904159882d04360a2c143858d0b7e4ee2006c00d039a00346948005010a2bf46e24085801a34a40d0800503a6071419e88651b060904a5b400d800a003401c81710a5602140508d4f0c4608aa050c005001a00e40b8800f0a1e068415282a119d234941598289014234cc1cd87012569028600283a5014211f2144c1710a56001430d822b873e075a050c44f08b634ec54885c50f860282042d59b000900360b8852b000a08ac3ec8085009a00fc3a685b10e82339465d91cf056600320ebc50f2679068628a93dd034200146e18d29138600fc6d287490f4621e40e6c04d0b6232fa0d0d4110a2a001419c81c5039a0cdc0eb8dd31b2a351c11f803f041a1d043a487690f460a249f98e2b0456357404d804f1c864f04151868d1a2606842208814851336540b88da919820acc16c84e10511075e33680df000a075c9e087d902e214ac9e585a71695075e0eb85150ace0cec19b82a90fb2176c32341d78a2a159c002833b066e08ac2ed864701360ce436481d7038a073419d83370c364f0448985cd054617cc14e81a11c0a0d741d283ff13190d760b88d2b186a0d72336c5150ace19b42ed80050e120cec19b8b748e130cec19b806d073e2a5a336c7d904560aa22edc09b136e19b228ac5150bb6026c38489b71a951c26128824f1a55176e042804d0b62330c1268ce08a2b05c428a852b000a0d44384822b0fb20214026803f1b4a16c43a0874519ca330c65d8ce1243a19942de8d750bb650aa384c005007214543848d4b1b4a1d243d188798a1e21e2384c515000a0ce419e87090a8e152c11b8d2115fb0e7c1dc4709800a00e428a850f15f914560028339067a374c72787c10a2a351c01f824d041a1d1490e92171ca61f6404d8709177e3652647ce0502411f663ec85b1009926de12589b71bad31a620987a69893147c40d889706bd30f622d9422805b00b4010811d11a1303e0938c0e97f32ccc224843d232d239658f88e5088e46922bac50f0ae9258e924821711e3568447847bf848a22da10fcc03029e30aa006c7bf001a087a442d5712789215e0ca8e4910ad1afe44289628c3f1a3c35f42338056187a014c02904652eb60e58e7a93ef16c473a492b8a1e52ba25bc4b713ed0e0619c892a8047008c1c043ed89760fb25d4c31b195d26761b0899c96ef1564946409384fa024a5abc047016e18de0c685b10c6d2cee19c8d8a933f155466348758cc221d2307c6c50c1d) (ReplayFast.packedGroup 6 0x1cfe05385730d4913763578d02876321ac426439b85ea08ea1aac39b075d00461d88e6315563cdc1ec8f431e8a142c2d683b11cc62aac79b83550a46002c1e683d71e763d042a486630ada20048ec8f0b1e863d1428585ad15563cdc0088f2086ab2aac79b83b11cc60f341eb8355150d0046008863287633c2c5558f37154e3d147a1850b0b5a084459c8f210e8613740088d7a86ab2a941ee40818a921ed490e83b1096215b2008cf430a563d142d6839d1e723cfc44293c71e7a002c0fe80111cc6020412786f306aa1cfc7a0401187ae0f347a080111e750a261cf8288955b1a041ba4aab95563c2a553cf0b154e3cdc555c489073e3d0a553d4e3154b0e9c79f4a9f8c3652a20d2c1f503492a6600f8dce952b2e9454c82d117192a4629b82c48fab1b843ea4a858816013a53dc31106060b4461c422782a6089a53cc127275929c62f9863914bb17ccaa041a794ba16142be81a70be62e2c194802a94bb13240d384598be6226212ad58700f9069e12a84c90652547c0d38d6f113a02bc8dd82c8828f16cc0a341a7a60e069c22c48af8cee1a0c1ba4255a6da04f41948255099222bc1408157275d22be9b6813d04e2339a09ec6e5065204f20d6c14b044a06b242ec8af0af215fc27b885d171510762c2857d083928a640786eb1215287613782168c93429477f8241205110ee21d86488e13016c02e87089433376c410935900b62d5a506c27d003624820a0ca1d0282283250ac74709c248524a8c2ab063a14c20e3c1c7097e12cc538443d887610f400548979bb6010451b81870326122a2a7c8b10a9d1856045935e8b4325446be45398c2a00a2103c3290bee06a62e682070352225c58441a989924e0c29c82a3035114e605a93070be60a0429c83cd26c60ff4151882b296638d416483a308e611ec6738a0121a244041268fdc8a730a0405a80af14f64c1c2f985cd040e0f7415188a310b614e492485a10a0e0ef46738969140114e6103930b052a2ed4018805f0a71200e401868f0d1a284e9d7802b02ad200e33a8681034e1a3c07d88030cea1a040d383750a3e17bc05d480399320a02200d37d14a1069e0d3868d0d1e28648db85830b8e1b04015851f0cea17cc2be89a91bba11ec20083cb07fe2852200c5f30d1e1a3450c851f005615f46ee847b0b8e19d44d4892d034e46dc2c186c108024db440141a78d1a1a3c50c81a91426171c360802b0cea07cc0d3857d1352561c0368cd51c060f7a50cc0b307b20f4c2c185c70d821a3c015851f0cea17cc2be89a91bba0fe423d8a1587522942509c5c70d1e00ac34693631aaa55fc309930d07a606a2508c0ad06e9275e13e801b112d1676ac389568177096405d859c8d0b099ca4046798d0a19e41ba49b9a04e111c78e48fb8bde17dc45048e586520aba128c2510822284a410c05d26b1203e04c84808eef2c7c47282491f05189e47d82dd101d0ab659f8d5a834314a47cf41418db227740f58125059e275c0a087df102e068450f82ad116e516450b42ad8dce0c9c0fa8bc3143212bc50b41a18c0226e20a0c9d70c020b3c09286d903d61c943bb882102824d54313811105061764156832506460c5c13d826f143e22dc5078a1b14161bec32187e30341275e50889d70e4a014a4ebca110f22549a4dccdab142d04ae09583330fbe1f6c3e586ff289a05ea4d9cb45136631c242ec67510b9153613e801b0a9a15ec40d454d93ae09f400d86e9137218bc2a6885d018229744dd958093af26e431785c98b9203ea4e8c3110679270e23e84789373216453c80fa936f0c9491949a98a3e1a042be85890a0d151630586310a8a11ca4d2d46b06be204a4cfc68d06be26fa31bc05d00b618da495d1d9125506660cc80e6931b00e491349818c86308a4b1c0ad0e091bd646786f4834b056418c81a492af4e041404939849a08fc94d400592ae2404514800508222f4a002caa71272240451480bb13022f3c1658bc1082a102c4b18bdd17ae15ec2c080051c4126064808a29154e079c49c80bb1301255e4808a29154e079c49c80bb12ae2f3c4c0c6eb082a102c5ee8bd712c616642b3857b0b02160c5b388ad17c20dd431f8da12a5e2c3a4abcaa712ae1b844c0944117b126064808a2908222f4c49c8901145210542058bdd17ae16643c5496392722404514841508162f74abd8bd692af0c0449c8b6706220c3c1818be1161e2f242f986530992303249cc9631272258c4ab8aa713022f7c4808a2908162f5c2cc88632a8a107c5f08bd909620df45ed83bb1bc926064b18bdf154e0b4449c496397ba240420a8a2892af2f4c4808411145124ee02f8e00927309ec5e74913806210a43db490184e2244a20ec9010839244e0368bd304fa103c5ee490f995a284247bc9630e75235e58b8a32919b1d3466948c99f0e39ac1278f1691332e1c3824893874e376a2d0c5a104d921f65fc8b33001610ec7bc41ab8356356c6f248658d1e1d3a002c005155921760028c4890af001442b4853800a3232427c0051351202e002880a905b0014704408f800a023a413c00518151a560028694902b001457f4805800a38da3f7c005190d064600281908fb3001471e413b800a04ea322c0050c891f0e0028e488f8300146a4475d800a28523a7c00513711cbe00288d68e3300144e84709800a37ca380c005176d)))) (q (q (ReplayFast.packedGroup 6 0x1dce60e8ab705962fa2351c4eb09ea346a2adc55d05461a8a16cc609122906ee0dd8edb006e3fea0ddc03f106d028e3718a10806b028c01a81bb074e0074019806d00360e94279811d27020b641ff81c32af2156c91440a3806a06ec1d2806d00360b641ff81c32702028c42e855b8d3e0a02051c03503760e9403683a70066007400d84f305b20fe42ab811d0202040c1cb861b0146221c1dd83cf04fe25b42318489006e3b6a231d0291f4a3f2c7fd87732031028e2ab806d00360d6c0518afa85b3006c70b41bb8c720b6401a806d0036356405181bb115a387a16cc03500ce007401982df167e03b407f82a524860bec2cd84fd09ea01b416c8d0f26f90b662cd84fd09da01b400d86eb069e070c16c83fe806b007423180350ab603649ac455b80360134733403588c6007401980d1006a1e6431c805f0eaa0a942ad80ef109d156e01583bf1471118e3dd80d1003a00cc01a805f18fa156c23c84630ff203bc34a8183109d1fe6a3881851091156e31885ed0bea0a940158cff0ab636d4051403581a200d42f685f5054a00ac5c047bb8066006c0378e0500be13ce70b8e00806b4fb4ac3401d933a18bc3d593c7003a0f249f6803505ce30241fc40358f76267431787ab278e4fb4abc83a705a900763dd899d0c5e1eac1d393c700664f1427584ed09e64fb442c801d006a0f8cabc87f907760b523fcd3c509e60e9c13f82d50ff2008449d47f992422aac7024035806a00ec01b8e6c806b3a1401a8f188faf09541ff80d916151eee4ce862f0cb61eaea56803b16bd1d661d18d5a815b1b8c05681508c5f2f9c73e80351e1d06b63b087810359173613e88968ac318bc31886c4809f013c2048766802b007c00a819301d6061c245450b81a235bc03492c315ce0efc70844e384a254a4500439b8ac20e6a0a2d4f5028a08fc1258ea887df261c90142d580fa29420abc0810796055c1ec83a3074e0e5c88b91291d96447c7f480371b2e41020c6c02b24c6022c0c0818d01da00c41f78265076902060ab83a3074e44a4895850b19ee445c86b83d7079a449c88f82d51afa02043fc445598aa0fec2e585cd1bcd0da61b4858688432244089828c84eb0ef462a415782ae4f4c1574157808a4f4ca388157016628620abc045105613b42759515005609d4032827102ae284c1e4845503a203f4018889f04f208dc67e807d1a1a1d547288e1d08421c4c323445584ea00ac0ab81f309c6115213ac0452a2a01bc13a87ab1da109d6410804500de016c0c293d304ea2254893912d1d961d647f44275808a381413a47ab808a54549e9805f1fde44dc88d9133006e0e743ad90d2814302843a944a189421eac502902a8f5709344bf475b8c464b9a39bc24f17ed1a1e39a876504c119ee347801b12ae49540e188fb07fd15fe33a8aac81cb16142be867b0d2600ac34380e5123a15fca1880ba8aff1a4c01580e5125a160c3ad82811b9249522bcc89b081e2c8a1bdc41518ed03961ed85830eb61a4c34680e506f609bc51482511bb634d21bdc6930b0616142be875b00561a1c346887b013103962c185850afa1d6c072869300561a345c58ce686ef103c208886e81cb0394349802b0d0e1a342be858510f60ddc1bd809889cb2244500830f18a50dee03683778d1a1a1c2be86930056161443d826b890200ba072c02f0af215fc349802b0cf603ec6ee885d08f500be01784e521b500be7ee826b0b4e43fc0728511005e0f341ec90ef07ae440487e8a8727be0e5c39b90e4805f43fc0728ec1005e44041b783a31b5a4392017c04501ca20ac135803721fe144401783a321ca14a41a983970b4e2cfc139853f01e24da481e87f506f641d2017c26b0b4e108487f8ddb18120e5c87285291fba144429f87f523c60ddc017903d08a60f2c87743779fba40f42108c0921ca376c1cb826b0b4e43fc28886330fea1ff48f1874b08a6030c90f402f92b6022c017426b81ca0114415842121fe0e5c1d190e506ee28047ee851104d644044ad85ad079a0f5c87790fd0e6f0fac040903d0f56114a135c0e508420ddc5008fdd04d60f6476089cd0482027c83a8891065211421bbc3a3045641d41bb8fdd005e09041ec8ec086ef0e8c115907521ca0e5c1bb9101079643bc4b8903c86ef509c87f426ba1fe139486d83771fba14441e590ef07b23b0439b84e521b60114072882b0f7603941bb8fdd0842139486d83d91d82090483a801b139a234c1e583d51c9a43f487783a321ca09ac1b383eb0fad1eee57290ef0b4e0ddc27290db008a039481e87bb2a292b961bb84e50796436a1bbc4e521b60ddc1e690ef21fe44042d680e5207a2a1c3ddd3df072e1eec87243779fba43fc88085ad0a161084760895b14362ce41bb8c010a8e01c46e7907489cb3f749058488884343fc06f80eb1fba3b045728511012641d412080770842436c90584e488432b94049907501d63b047ee80df079643bc21083e908a92b967ee80eb1d8200dc06f90ff2202142c2d6895b15ca43bc1388c0115d510362068c5895fb476490e91ed0ae12bae10b907495c7060c0c781da95b72a7420a89dc86ef0ddc10847ed8cc6152c3f6443d887a46842248f7e956300ec1268d78955707cc4684aa789d6356a552c2431b3521ae10892fb1d191ed635b868109f226a215ed509164e2e5a15cc2b90579) (ReplayFast.packedGroup 6 0x22cc23d8b910dce0c9408b84c70ca222dc1fb86990d3632d45bc892d05460b1208bca9d0142014c5d788b31722186c23d80bf1766208c20d84af170a464ca878604817f014c5d780a10bfe2a740f584ad0986205c5d58bb30fbe1f2c53c40a180a62ebc54e81271772028437581b9116e045c5dd80bf170a0c6c0a184ad09862eac5d9814d0926499c3ef87db0f961f4425b41438ca617cc34c40bf822e2eec5dc81b9116e02843758053175e2a74093814b017e0c942f9817b1756124c5d984c30d5502fe5dc81b9116e052c1988117177602843758053175e2a740f5812729861a7c19285f3143606fc0bd84d523f61f7c3ed80bf0f961f445d18d6302862eca0bdc4ad09661a643288bb2822f2ee40dc88b701422a740f586d30df612fc3ed87dd0f021cac404817b02960c3432182e50ba2120c08b92f5052220ec2de85e507e21e9a0bdc053175e1bec3ef87cb0da61bac5c28317029e0b6c5bc8a1b066605ec20c826f00a62ebc54e812716da02f4a418bb314fe4c6a0dcd53b014306e45c88a9d03c60c04050841f034e0b2c5dd8b79060e33f45c240a183c60c040dc85d31766028437185f32091078e5c88053175e2a7493281b90dc2049c0f180a181422eea0f1c1a7241906e645b81b9097a2eaa0dccb9124ca06e420f4143896e2eaa029c0531539028625d8baa80a7014c5dc80a1059e096a050cbab0142138c0f1814326de2eea0a1c431014228041be839700a631845dc81eb068636ac25d93b70bba18a45bc85fd02861f7c65b81150f8a1064419844c8863173c050c0a104f22e42050c0531772549c3c8872525862f1c5bc405383c610c423582791722182c02981a71cb62eec09a80a1170a0c1c9c38baa80a72e6c3fb8c190f22142c392805316f1174e2578baa8b9f2e6c2088a1a88d70944218c4750b9e54d40368a0083c722dc2188bbb08d62e440f18b79059612fc20f41e388622eec45b846b172235943c788090f1a1e043ca87311756507c0f1446b975622dc2188bbb097e077c1f681130fbe1f74392872b24f62e1445b811303be053c5bc8125027d10c645b843108d6174ca968b908ba72eac2e9928705962e14a0f8b7888d72ee445b8bab02262d1c3ef872504b60cb6167832c8863185c5bc860b116e0fde5dc82cf024a3184a2c8baa84b74b0c5bc41e3916e2eec2608b910daa2c940f18b850656190c93d82e508d619ba0dccb9111362c940dc93a51b2106e60e48a9d01430b441658bb904b62de2048d38112fe0ea4050828103724fb41ff81c30122256a0dcc3a901220262050c97f0c4e155c0358067079e0eec1e985870a124e0400d856707ee0ffc0e188d10502256c1a680a107520e5c13f847b2b3a06e44ce861c83730c0415b8c291bc20c5c0f28e810db210c40dc8a3c81430ffc0e880b92702186c3c587cf04fe1bf430e8b89000a303c19a8c29179a3a04050809f11e6299a4adc34f0dd602621fbc6271a1a01ac033938112b60fdc4cf89a786960a024cfc8a70555189e4bf83fb07f203544ad83a900d62cfc04883f927da0ea435d89990036189c5bf89e88c4f0fe49f683a90d820fec0e882ab296652e423d44319712189c21882cf013e2c6a4ced4b3055525fe29083cb07fa0fe44ad946b12db0c94140495ba7da02624a1c0e51285255e5778af10ad22a6a3b5d1550ed644fa456c8ad0c7524ee4f889f513ba278c1a489de923314a448ac5110dbd234e6b2925b258d12de25b86a714f1180e25f8603013e045a44fc67709952236024882b01120bfa2a7c01b0a9d21be27a89a6905b0b141498c5c8f774fb457d44a58a5214ac82a415b82b61292365c6cb0f76090c1278ea68fdf1bc442580f68f870efc1f040a19d0a3bfc73680a11ddd1c7638e802e8ebb0e7c1d7475b84fa006c374854d13b11c66370888c812301b404846c99dc22e0c76e46a38b322832143c517050d00b600c802c88cf182431d4107820e119a317c99d0c5d1a4e27d86a2840f200c103466d837e2eb20c1c1d10305008e01080228c8b347438c46138a1e47e2307c64503b5154e27e875c89a7154c36444638d72183a1adc44b160d06ee2c287ee830707043e140918086196c0cc80912ada323c1d28183053e048407f87a9003611ec63186b90d82184c0dd81f9109e2ddc17f832b0d2615dc3368b050e5106ee1cb87a91a3a0a7c152826f064a0d2c9b4871907f20eec1e7827f12da06ec231835b2142458477d8b9f2049118e8148eff214a2e7c8b1435b8c46118c58c875b20a9060e1cb8d1d053e0a9430d885927da0d6c0c1826f064a0d2c38c83f907760f3c13f896d08c612248b1904d216a08a48b04183824203fc0fc884f16ee0bfc437832a81230a7c0cc801b0cb6010c08e882d033a4d64018818308ea4744269809107bd060e4169359074a006c021811d0062063c0ce818306460ca414f82a503320c0432d8d0d11b20f7c04881db02460e5c23d9211163a18dc4b6843f112b26b41a0820290df006c20e485d851e0b0a2e4c32b05da0aaa2e3c82d1a390dee1bd8a58890f171c2e441c7838e1b0c20984868dbf35a436f48498d1a2c9c35b899e900b1d5435d92c888cf119c48c9524832320140c8483782ee38a2415c08b292918de5428a32831b010430a8b4f0c6e06322acc5591b8e08da3fcc41118851eee77e82412145)) (q (ReplayFast.packedGroup 6 0x6dc0a58c9703e630cc0a9c3172b3d05260598b51005a29a4029809f193a052418a8ae9045a20743f081b50bf5052664f8ae9193a00b4534841118da0524628954505020d9ca948c9282931b640598b51005a29a419282e324aa09bc60881bf000a0ccc09280bd2906325c6b18366816700b45348347193e02cc6288367082231b457481530292324c20f84ad062505260168a69082231b41938367016631441a38c9f024e05240a9955d0222107c25684b110b6189c64b4153805a31440f68a68829300b453487230e4a1f1c3ef8149081a325a059c02d14d202cc2088c6c816709bc0168367064e0d1c5f68ae9193e1b4c0168a6903de001405e8335193a0fd425684c509aa325c3ed80b319321bfc0a98c33029e46cc60882830eea4d521fac8bf03ea0554a8f8c990d662fd21a3d36d005a29a42088c6d034e2ba41b38c5105021fdc3c887cb2a524e0464983712a8a4b5464e891718210c9e0168367068e327c193832126f90d1e5748323060200b46288a69082231b41b38053068e49943c884ad09621f2c64b830307764d046498805024e0fd2189c4b10606325a0f9c8f30776325a0f4cc9f0da600b4534831303d21e54a8941e9897e1f8c94441498fbe00b453481ef257a0eec0028335017a1c0c0a48d63193e1bec6ce8b51095a2014181934107ea324a059cae9024604940938c1119264844a7b837d10822d842628302805b09e4628890100a6185c201802d034e493c97487f7186616ac640402d880607cc0598617098a232c480805315d231440f488bf193e1c2c3c687610bbe30cca39802d023e32044638627877620122efc4c50bbd100e0298ae918a207a45a88403193e307c38544038c2e18a464084030c4d18a603d89d28c4f01b4636461780a6314464b861716a20c3c25992648c2f325c0298c510c2e189c2ef8c328c4f4dd4480461780a6314425684c9193e185618892648c0719444db430386fa0eec9a042e3860609644808a6915d2079c3018c510c2a2d440d392c305c61fdc6498cdb1939185618180530c06314412c890114d2027c1f2840b192e4af4640460384de0c0e002830318a24db40a7925529862d4461981bf14d2014c1128309013e102c9b08c811ac6325a181cae9122e32741688d85005d07b60f680df067e23b457482d1193a0a04171c60d28620b2402991d103a20a0c1478c33060602ec48b826d193e088c171870a8177387405d45fd9e4e08746b345e58f524da22e9c9ab1df506f60de833c8b9f3bd4741821d1d2917062f38a368b7b19ec4bf454586fa189a271c6bd05f9075e29581d689bb017c3ec44cd93322c02263d0851fd64fa476644b78dc64cfa24dc6ed1085124e45c881e88d701143f4444d8dd622b221ec0eb0c2910c61e683f88837130404f94348833078437d91eb0c0510362588d9c87ef38146ed801b00de228c463805f26310fc653589eb05a2291a1cccbed09010d4e9f484131b350bde384935883ff13b427e855718a902de1cb89a1040a02dc9c08e0503fe16641ff81d11bca133423c84810a8a216205bc34304e602dc102839705ee085c6ed936907c10bde1cb8205126602dc3ab839905ed07fe0ff820505010d0e1cb82d485ef26bc1cf899a83ff09ec05b8205072e2984128822b12d6126c1a689a1072e33e433f8635090102de0ff8397040a02dc14082e5a7020b5205bc397134208140ff8a191bb6010405b801b03ea0944530822b126654bc19186b311120abc7008939109205520ffc75b03fd08161cb827d05aa09f4ac3859f0b3608140ff93ed0a3e2fbc142c58700561072102d5870b36167c35d86c1293e03bc07480eb151626841cb806900ca09e4115896b16560efc28583e70c8e081414242cb91d6238c165888e850b1aec265847908fa5484484882511d6195c9c342059cf20a120ffc397090226820ecc411081e27c208dc713194625da07ad4231c650386055824f1b79030e375955880e740bc061829123620b9403980e1008a3c1401b80f522f60d4c1ce852920c6015c6cb87af2322515c08d801b26b2376c00580310dbe2d24078840d0e8242ac2b18d9f03fd046e13e8271042e42ac120840d00a503d61488f0505ca01cc07091ab278a13ac2768e5101ea4d6406f8c01215609c408d40f585ca03848d58291278a13ac6ec83e91ca213b40398045001603d48d783c923220ff45a4874123ca3584855806f0237081434a40f5a356038444291a1001603d4782843d02de046a0e9c1db091e35fa070d1b12b3645a2061c07305ca351203ac39d1b2d01ce039800b0076418c02f917b23560b9429991b105220e743d78d53199a1bda039c07322d2007c2e3805f22f6074c0ec91b0803f016c02e801f00e901ce02d805d003e01cc03ac0eb16ad01ce8d58d1d02d24f1427685c7052246c4831811100be45ec00f82e51e0a074c061866700ca2d543a0807700ea01cc8e790ab256a373c1ce80e10b82279a172d02f05ca36fc8b442e5874e46aa148c51728c5096e290806d06dd078e23a8638837300ac6f4417b98ee0b4462141438b4a253a08bcb53140502fe28f8acb0b0d028618e8cfc80a72a740298baf014217fc05f8bbb17560fb445985dd06861f7c5c88b790f96053c9d58a79170a10645d985d1116e54bc26284dc817f2eac05f80a10c362a740298baf05ee) (q (ReplayFast.packedGroup 6 0x9ec08c92c92376056c32a905a83b30f2c13e816c838f0db41ec8583079615ec2c0827d0b6616d413d83a31bca0e9c00d802f0c6e18444e487c11a3505b61d380d90a4201142bd801b10360f641d18de50b6616d413d827302da068e31b802e82db2724493891c81b30264a7140c183b2279a04cc52101b202649ef85bc8133026435986c107aa0f641e580d914020e8c1d393cd14c60a3401781a705a205b462987a904de0c9469a409981b20f6400d80c1013215fc3da82a30cf61a3c4018a0102ae0e9c27289bd09222dc204cc0d90afa006c2908b8b01320f2c1d183f9074e15f4290867d0d1224740178325009d030606c83cb01821d54500857d07aa0f6400d852107460e9c1b4816d100623920b6c89114c60d9c146842100223dcc7358f6b02da0b4404f83eb064a2912060c0c101b20f541ec83cb0396068c95194b307460e9c1fc8367112221f4150816c81b3040c528894b01820f540f983d907961484a35876308a209449a480d9038e0a844e041f387aa1484a35810307b20f2c4a581a30eaa2942081c1032a1214842c3946b0796006c11e81f30eb20fe211ec3d907aa1484228836718fe280444880d90982270415082a50181040e290946b06da0f641ea83cb0036040c06c8a0117ea04742664103902654ec17a8c7f12ce10ea06cc3cb0a420f5408183d908a2161ca35801b047a1d5416f80d91472068a11ec36718fe13643248a9314c654ec6d98c5282070f54290876328d60f2c081827f269224c2081c52107962c9c22883d507b2040c20e946b0c920114a8a823d06ce273c4cb423d87b20f54290946b0796545425189cf047a21f2251ca9314c60e9c31c441d8036012c0808e0f06ce31fc448829f09822702081c3d907aa14842288b270ec60f2c00d80c109ae012c20e83a10206128c13f8996883b03041ea841d09ae0f6427483cb055214343dd8de50a1e15142c7864904f6370413f458f87aa27ec32d91a48a8b188c2a28d4d16b1151613d8dc104fe174a287c3cb1bca34541e58de52716239c1ea865b132d14361ea841d12fe0d9c63f8a01112213043248a9314c6196c31c44e98cb600ba26bc94b01811076060806d12950306155852129c60e5c03680c107961adc20e9503102651ac228835f07aa0e8c26c8b2088770d9c9c38c52883b538c060806d05ea0e8c33d42f580da006c44383a303fd0306a7185b30b6a13e420e83a12a060bd416c80c0883b538c036801b0af6160c40d82f4882f159c19e835b120620e21adc4e91b61033613e840d04f6366201ccfcd1f82135c01c857d0b0a03347e283cb0876006c1ad841d1716105c15484f70c461a2433e8a630b12315221dc0cd1f8a0f6473b80390796161426b8fc10126069c7d6843b0d1e163c3df8fc2887701b420b8623087609e46338cf117fd10ee43882e6883b03347e280390796135c7e0801b083a0d6c20b82a90c46298c1fe896c86b703347e283d91cee00e41e584d710061a3c2c78fc3116e224412283fd1c4a3eb2066c039019a0d6c40180e72a0600e21adc0cd007219847e084170c460d6c78481a701cd03361b0803901ca3f2c3308fc11cee10ec34784170c4611142f180cc887739dc01c80e51f9600ac7e18173055219d440188b7048a3eb430f88e11c4a0f7c4d488f0807310ec01c8fc10b56105c4a58fc5073e14341ed8e770a8a21e2286c0390b56135c21d894b1f8a0e7c20b8fc10c463f2c2228c6f10b231c462f89b31abe378a21dc5ab055500e601c850f1f8900e62d584171f820e5c28684d7164e10ec73b803906ca15163ce91d90d423e5a21dc397082e14347e0862307b63f2c2228d270f421fcc155854508763f1a2a2c3d31f82105c31184d700da49642a281e3190516ae28f84d7102651ac3b1835f1f91163e346868f1f9605cc7e144d789ae143e32d8fc889af163c73b85b50b663f047e2850f10f20e7c3ce91d90b4e135c29f86230a4e105c27c80c08b1f0f647e2839f0b0616cc2da854d07b63f2c2c785a70aea3e5a2c7c4450e9e105a109c6b50425146e4ff8a4314b6234c52a42918a360a42273d0091f7625c47d3449fab0e313405b418b8b1e062c2654487a58610cc9ab9252881b11fc017435d893e0d72201d2e71632415a1d8c84d0762217a1fac121154638c423d42f58a4217e424388128207040c46f9252816709e4059418d81d60632178c2f505e20aa21a3c06d0131091e1238b028677224c9af42c185820caa199c6b70a3e2692193c01b11f61ed433d4313855e0aac18b93f085c70d6405942b58ca2569a116c97727aa1c4a0f9c4fd077a33b207cc0f9298d07b69fc847b10322ad20f4c4e70419070618f8a7c829304b459f40b3815a285c0598a03029229b46c0802d062a15a41b3840f14a6070418b848314790706375834f0382210424189b1147a299c1dd959e837f0c6c32985f310c206de072860482930c942f9801b10d221642c28943014502ce056802d0dd6285c13782bf26da001451e8a6d069212b415a8367081e357c1dd8a532486216435b833b268102b620a802d836e327c0598b51005a29a4029809f037e31441f28c97029222fc2f980ad0e0906fe0a481b7193e22fc2f9832512c612da0dbc14901662d440168a6900a6027c33086d3062a0d9c20881e918da31444978ae9192620749d08127036a) (ReplayFast.packedGroup 6 0x2a349619335187d03261129211026230fc09380c9187606ac05e8a4300f6561c548839283570cd434340c9866a0324a3987650e6905ee0f382f902f605ac4a7828f0ad6486418f948d0ab2072498381ab2995079e0d8816b1c7206f4414817b129e13c402a8ac1183a51a44068b2e82f705ac4a786b91bda05ea0d8c09d293905ee41483351c7218fc04e894f03ce07140d8817b05a2163436b8c1d044a13c417c865118824b3c3c187f10bfe4b0c61f41b1988a31dc5ea81b11859079e5608ad503622ada0e2cb23034e254a0dec055188906ae0d5806900ca253c074869501de0b0c642884e835705ac04e828082d7253c04e827102d60284200416b929e09c40fc92c302d60a3c67e81c50d260b142c586c1013a01542ce833c82d7027402a937d067902760b5809d04fa253c02a8a43158230fc0f38127081630ec13985991052233c4c38b091c72311c0d58b2f1abe51a46208981183a254c11341ab84fa290c4b789730b4e10646f68c1c82d7015413e85130b32253ca0f8c1d04fa290c6228863188e38e4321830b11862b3a02ac94f02d607dc1688055037a279a02ac1f7129e05aca0f82d115a217fc1478131035620a40f8827d15aa309471c80d100aa384456c83bd053507de4a7816b051e04c4a0f81ab03ee09f463b8c671c7203447088217077615ac63a8c7b0ad224320fbc37b037b02744c38dec82d706ac414838f129e05ac1688c2d037a2cdc1bd9365017a02742cc88cf1c722c244a9954726ea31ec3c68c75270e06b46af8b3c837b09f463381bd18ea4dd45ce41bd81a22cac4e986c10d661aec03d8d6f0fb2357c63d921116860a0c72f416b835607c456b8ab7037a09f40b58c2515b201ec4e98d2c837b2b5c0d581f1166e279c205809d159a233c71c8d2d1abe271c567927f150106ae1388b37082a09cca4e405584b20c442b4858d0db60b4419791c110221e343c786230fd620243398641095a0154569416b85a209f456a82711052543471c40cf8a3e056c34786252a120a2a05fc0cf29c202fa067c5f30d1a200c33a868f005602fc036815b0cf605ac2be806b00ce06f40d584f72a06019c035802b019e0ad445a8577021a2cfa067c06700d62d840678b3f053a2c3411940cf804e033a0decaa30f52039c3db872883571a3c01582ea813301b404c40bf817e0ea40b5c06d02b6026205fc0bf27a602da05fc68f005615f433a815b0d02202c0b581bd035602fc2e1894f081906f60ad81f714a106ae347802b02b621c4ad482ea82d7056c33d88712b0d056e0ad809d813a06ac13e816b005e006c2bd881b26ca09ec691833c813b06ac2c1858102d609f400d857b103616d42d9809d0ace37941ff822b07760f2c1e983cf03a2175c3a786fd132231c45cc8c6b14a607bc25889b12136091477941ab813a02dc2c0836e82d716cc0b5809d09021ba43dd84f918b905ae2bd858104fa006c43640fb8a5214ac82340cd982a082454780371db9027604e83a50199027611e8dd909d603349e2853700be09f4ab9827b01f602740b582ae813b08f46ec8537019a03ec31f827b0b6a13ac9e2858309ea33bc02f827d2ae625e46ed8e051b9e0274256827d120606f40d5835a837b09f40de835a813b08f413d827d0a9a17641c685830e5202741538301082d08f611e80cd074a11e211ec2b7131e4b0c2da80cd0b3208f413d827d00be55cc1d285830aaa1ae400d891b0e9e33cc4a885c8856f033413e83a51c0908f61d2837508c213720ecc0f3252e136c63240cd82b6033413e801b0b6616d40ec8aa70b0615ec40d805f0b7633ca0ecc0cd04fa017c0ec851f19e5076602f827d26b207620f9cd350c8d07662c180cd19b20f120d5c9d10ead01e609a807923f903360ad805f184206aca7180cc835709f400d84630bb503360668cd90b6a308413d805f04fa006c2c0857b104e16ec0b540cd8b6a017c3ec939d1ab619f492181ab077648dc1768469019905ae0ec815b0b0609f400d816b065617240fc82f31bb612320b5c7bb03b21aec357815b04fa07cc11e82d9033a12040b58359056d0b663dd827d0d761abc240816b13220ade567841107e108f60ad81f30b9a1eec35c827d098a0f7c1dd8637071a20b20f9c7bb04d507660ad827d1c09056e2bd858304fa006c0ad85b30b6a09ec0ec84f703e60dfc2c48387137601ac1d2823d005e219414c82150c6d0a6601882990242172214cc31d11b2197a11ec1f303b20e9403585b50b1226ec13d82730b6615ec2c0827d003608f41e783db102a0aa401789cb139226f4323423d83e607641d2806b0b6a16244dd8383070e0dfc13d85b30af6160c2c0827d00360f142dd94710e020aa451c8299005e18dc14788c483e707640ad85b3120e0b6467541d982b609ec13985b50b6615ec2c1858104fa006c283887f093213fc27c82ab05520c0468d806700d625ec0ec83a903e628e446c819d1a1a11ec28a81230c6e10fc44a82b683e70cac48885e505fd07662c1806704f616d42d9857b0b0209f400d850709f21264154806b12f609cc1d281d906562cec488876d05fd076603580670b6a16cc2bd858104fa006c28384991a3613e4155887f04f6047435181a2838f1a9c31e415b8af609f400d815b074e206a0adc3a703b20f641ea8583079615ec2c0827d0036071c95c8157078a))))) (q (q (q (ReplayFast.packedGroup 6 0x50a03dcd0b0a15013607494d3009a03ac138807b00fa036417383cb042e4b32074c06d090209c4074827904fa1bbc02680eb04b601f406c806d0e264b3407789270cda08ac961859081b309f406c40e984f20134041827d0b490136041806d009903662078052810701b4135404d84f2032201fc0eb0b8100360ab91111fda003410d80d9226a00fc244815b02ae44447f694fb016e50142208447224644bc9e18535109100fe0ab911101063b3c00680d9226a086c7f6803f226612841f383e1009a0e5ca7d80b700be1cdc220912306a630f422d8219020e421c00c815c809b020c899815722223b3c1dc8fec801b055c88880831d9e3fb4006804d01d20ee4899404d82ae0132074c083024603a2041c13f22660f4c8908145210e1544041815722223fb40068139072e1ec41f59119074a44a20a2c13f22660f4c0a2815722223fb4006937107fa2984244413f827e01040ab91111fda00344be8573031a086c06c9405226a11042239123225e44a42e584c5032a062442b8183296609943074145827e0104006815b226625f400a8572827f01040ab800d01d20e5ca1e80b681d33fb40ab8c4b2221036610d81572222112ca028fec8127056c06c400d82ae444406f80eb1d9e00340499087299a3fb2006c0eb1d9e03bc074813f222244cc1f38fed09421cdc006821b247e110489a813b224504fe7f691110a3a037c0758ecf07c23004049908682730f4c0ad8a512242055c88883e907fa4dc48438551010604e4ac094f082731ec47f6412382460512006cfed226612847678139210e00340ab9110827306347678fed2266084428b84a1006e391c890821702ae44441f383b9072e09c417b41239fda056c04980d922221224026c397009a02da040c01b008215cc2714015813a0054112949104fa0204017864700ce01ac10a86a30137363c2058a94810304f40ad88cf292209f44818015044a11ec96186470102357c15c8b730136107c5ca409b883e2e4c72a8b8e8103243c68a8b590f3e04e43ca87e3276d005600a949104fa020496182250036027431b859906fa0ffc05c815b004a0e9c1158987119e069c3ea80671466240c6af8d0d001e5634a598a39054e0c0408a809b01c64ab438b8867120a1f846ce41158c5e077a00ac09d005e0e9c00a811d013a056c1398b3f015e398200ac011013a00bc1d283a7072e056c2d38015045604543634015813a02049618d93005e0e9c1d2815b130e04fc09184ed002a25a46e586ac802b056c04e802f119e0e9c040831d002a067c4ae924907c100561d3827d0036056c40f83e7011a010400a8913078d048e04e802f02b6261c04083a5044a524413e801b02ea0a9c180832910324fe42fc8df1238e10ac09181a9095a124c67d41a992061c6470584d5252628d20bac15b04fa329c15081a8827f524413e801b02b6149415788e505560c0418e93f108e62d8c09181d1108a109c1018341157226b40ba8aec822b045401e848910963f8208dc19d07c504560ad8d768103056c112847b130e233c01781a7013a0e5ca48827d003602049928d5f022a0e8c08d8041015e28e44518273001e271440c950f04722a0c6808d108237056c96683e117fa1c4a08ac59902b60ea41158431259902060ad822508f6261c017809d292209f431b80a11ade0b14149864f044e1b34040820f04060454139822c822b0a7c15089c510fa05c438e83d7049e293a040c22508f6524413e802f0c6e02840ad8987058a193c1648123042a069c481809d072e02049c58abf14f647043c88273167e1c9411680af027e0a7c15092cd0e3e293c08a8ce3130a093c201408182b6089423d8987292209f40178637058a02840d38903013a0e5c2d382d1114a47043c68781023601140408ae7053e0a8405787ab02e21c7412785ce8237193c141847b013a0e5c0ad85a728f613d44bc811b02e21c7414f94a70bfa090c55c943f15d9089e0ad8987072e08bc2db816b07510896374827d0036056c4ec420fa71229320c8cfcd1d6a093c86440dd832208da047c08f01ba16fa0fbd2cd278e25aa0d7c777001d0646211832a813b064413e827b035e07dc0178227013907de0c88480835f09f40d78a190322056c4af827d035e20840c8827304f6376c11a8481005e21746cc41af832209f413d8ddb02b6169c0d7889703ee02746cc92c3044a11fc3be862f044e4b346e784f51ab6403c771820f049e1d0c8ba91a712564572113c4111b1d089613e827b032207dc6cc8ddb02b601144c38ae6835f09f413d819103ee02746ed82af04e6006c0ad89871b32228c9618cfd05920104022847f046a065c05b94fb048e308445781ae83ef09ac0c8c75b02b607dc0c88c212af107de0ad83ee832311e413e86e904e638146ed801b0c165564961817b03ee1f248ed8033039206440ef820910a61d5a104c15b119d077e0ad81df12c107de0ad87a506ba056c1af88530b2a36ec47741f1860204644608cb305764f820f3c0f7073e25820efc15b0b4e03dc3788355076107160ad8842837b056c13e85e9176106ae00d88dd2592179a0bdc6e9279905ae35989d7279a0dac04e4131851e0c7c15340c982d6253c4148e39036216340de81e705f2069c0bd81c500aa0ac45608b2f03be3074112814b01920a0c17087850f0e1f2c3b2825f2602) (ReplayFast.packedGroup 6 0x6c2494551805647d2235c02b08d50976015825c83db006c0f642bd80360af22a7c02b0c6d045e015811683a7006c0e9454d805624ea175c01b05d5151601589a6812300ac04845378056153a29ac02b12cd113e015844e8147006c051451d80361dba22ac01b08a909d600d82748a2b006c70b4513805620aa287c02b15b50dde01583768a1b00ac487450b80561cfa283c02b0cf514160158a188a0300ac44b44ff8056301a103c02b040d13ee0158d9889f300ac41044f78056235a278c01b135113be00d896289d7006c47d44e98056203a272c02b1bc1094601582508673006c19c44e3803628e2028c01b00a1137600d8cec89b7006c43644d98056136226bc02b161513460159358899b00ac67944c780563a02260c02b292912c600d8ab4894700ac604449f80362e2a24cc02b26dd124600d86588377006c0dd448d80562a4a242c02b120511fe0158db888fb00ac32244798056314a134c02b04d111ce00d88dc88d3006c5fa4463803627a2230c01b0f6d116e0158bcc888b00ac673443f80563812218c01b1c0110ae00d8920884f006c47c441d8036231a146c02b0519105e00d8ddc814f00ac053440d80563602201c01b196110060158b7487e3006c62a43ef8056179a1f6c02b18fd0ece00d8c2e8727006c48e438f805622421c6c02b10e90d9e0158366870f006c5bd438380362b7a1c0c02b17790da600d85c286bb006c49b435b803625ea1aac01b09090d4e00d8770868b006c4c54341803621ea044c02b01110cf60158a00866b006c45e432f803622ea186c01b11710c1e00d88b4860b006cabf42f9803622c217ac01b11550bce015937c8163006c05842ed805628ca173c01b1141061e015818685c300ac6ed42df80564daa16dc02b26850b660158a628597006c24642bb8056498a15cc01b0c990ade0158572856b006c445428180560a020fcc02b03f10ac601589ea853700ac4f8428b8056288a037c02b00dd00c600d8030850b00ac50b427d8056287a13cc02b13b909c60158a3e84d700ac50742638056290212fc02b1475096e01589e284ab006c283424b805628aa123c02b13f109160158a0a847b00ac5104233805628c2117c02b14c9089e0158a26843f00ac52f4219805627d2107c02b148508160158a5a840700ac5124201805629aa0fec02b148d07ae0158a3c83d300ac52541df805628ba0eac02b13d906c601589e0835300ac4f941a3805629da0cfc02b13f906560158a06831700ac4ed4189805629ca0c1c02b14e905fe0158a2c82eb00ac4f2415d805628220a2c02b14dd050e01589ee827f00ac524401b8056006a09dc24303d2075209cc17f07f9049618c91b3057d048e60b88fe82134b0c345843309fa13bc2828d1a820f00ac021864481f300ac00d860718fa2e02075c6b70c3e26a2070c5690191031615980571c8902ae05580e1018901e604e80eb002a130c0838abb0f760054075827d0986041c55d83d702b6149458489d70b2e1b940e2866101f251ec03c827b034503e655d847b04fa34245a6839707ae0f440ad85a704f607e426883a50a064b0c22f8637002225d45b1898920e62d6401d80f8820f09f400d815b119e25540588b0881df056c37a40eb82b609f400d8b0901621bd2074c4812b45037e05781f90a0503660ad898681a307f4100825281930274042c0c9010a00bc67c80d10e0a31e2068c0c915aa034406c8b41005a1b4ca339459061a049410f40d9aa760212068c0c9005a00bc0428e690976297463c40c9805a03445a080d90192310a06cc0850dd6036463c85f308ad036604286eb15aa00b40688b41022612f40f583ed0fba1cac93d8c2b062e0b6c52b8b9b062a106a068c0852a7600b40d38c790976310c90d9265060e028461540c9a502014a042cc7701a2310c36d80c9168200b456a81b1022622cc042801118e60494601941f242230ac1d9829f05460c141a2804b219e111486a40d184d603245a08c77005a2b5408982cf1806053c615814b24ea0c2402940c998ee00b456a80c918f2177413581b1059e300c0a78b9b1b1a30aa064c1a704d5020e1108321040e1a7203ec24d04963b7a03dcff5042e3eca036c7a9046901a6aa0848080cb0d3448540638b5a1d72026d3d307c100ae075804d00da01f406880ef00f609548e282e718fa0efc28580830c720194034888100c600ac0c587e707cd01a61da810905550196026806d00f6095463e8083189e2164138807d05ce085c1df80d1238a03bc075827900ca01a413e80df0f2e54242808d5b110211f41c0832b04fe15e4263408380fa01ec17383bd009a01b412a8c7d01d609f404183cb17de1e5c2bf802b0579020e03e806d009a01ec12a8c7d0a1609c41738217077e03448e280ef01d609e403280690106032431d93cd06ea0f9c4e1889e819318c413e92cd005e014c2078a96810701f4036804d00f6095463e850b04e20b9c10b80d1238a03ac077827900d200ac33c80830c622fcc152948f24524e4c412856f259a0b2a041c4fb005631f431d93cd1ca2062c1f3407b84e203bc03e80d101d6013413c806500d201b413e86c10d661aec3cc93ed0b36167c9e6807b07c20f9c1f983bb077e085c09d849f114e476c23c81c90b8a0bfc131407b8cfe147c142404d810609e4026806d0192081403e807b04fa)) (q (ReplayFast.packedGroup 6 0x3546c3408582b65424655806b00ce0eec239406182b62c9c1e585210ec64d12010c06902b61944344832505024af401080610b120264a3d406187520f2c0228067060e1c9a02ccb3f00d6019c10a835308c10086347857d0b0a127c23d4013819e004a00cd2651669004e00984c50986056c0298019082a11fa00cc4c5002622dc0f2815b00a6130c25685670dba135420a87dd04d652f413e400b80163ccc1148f248027130c0ad8b270042006492c84330556130c0ad8b270042006492c83d507b618bc0348397086603c4a8484c5079e12b42b385d910260ccc28f83a928f6033c153861b06e20fa41c18301065602e419f80b3010a19cc41a88090ebe03ac2b380d106a21224017803904ae094c03b80930f721dfc00982d302520acc02c40218042058c59f806880430184261815b164e494c1e784ab0d6e0082030c4c52729008600c83cf23e2130c0ad8b27098a0f5415582af053a0c04195834d0396008417181268043056ca84812308f500661e791f10986056ca848019004e008421384630a3e1ae442c889d0baa0c0403084c307aa056c23d81cb024f271427240618986056ca8483cf00420064213851f08c647c401386b9113a175418088590d7618841ed83d5022211ec0e582e509ca0b644a08dbf00c1033e261815b164e13141e78165031e47c4acf8317052a496406782aa810b130c04284c5079e12b420686dd081213543ed87dd0ec21cac20a815d043208bc08992bd02f208cc0da814b0b1a09841318223031e042c8f84085898a12b40ad802d00a602140ad84c5079e12b42b38153024e0e34932959f062e07a20a9c15b098a0f3c2568567081a49945618b3502a62ca2093c1e502b600b4093872b0fba4eda093c09f03ca056c01683cf095a4a9420d8abd24ca567c18b8ac8810b10340ad8b5d15f232840c18411024e02145dd809f286a0fb4396872b01221f2c3ee83710a5a13520e5c4c5095a056c2b386d9081a072c0f584c702b6090420a815d294a0862120cb5d294a2be20f5c15b186e105413141cb89aa1f744049257276a1774016841503d5063e32e816524a60f7c25341678696063c0fc41398a3e02fc19940eb99963fe2049c2411ac23e840eb901080d3056c09c8b2701d601a404982d50592059c15e8359090e072a15ec5c709a1059e0b38069005e056c09c9509059218e4593843f057a356c9618e2909f50af603480eb0a02056c31c825105aa024c11580b705ca0deca02817082cf01a4017815b059218e416a80eb008610fc17084d107ee107415e805f09f61514595816705950b260ad82d50272542459380eb0a3e2fbc182827507fa0b22172ced913263fe2164c281069a19fc63e8812857b4e0402f84d08397056c18984251a5e0a0209cc0eb02b604e41928280827303ac21f82e1027206ee0ad8d2f05a904e633e86890afa1614946894926d2099c310826f03760e4c19081f90b6103ae0ad813903960a0415e8d2f2702017c07584cc857b056c16a41cb827215f403482e104de08e49b68d8702b626f4128413985ca0af428f813902b62c9c03482a709a6072c0e181d100b637e42a8843f053a0b2469f86b1016e53e41a7884689a704e4153815b057a147ca35858708a209b4140843f09a6204a172c15b057a147ca35845102722b74172826d05010b960ad8bed10250af6157813982b62c9c27c850509ae024c17084d100b6017c0c282bd09b61b0435d8d0705924e3c6b54069890201a40ad81390a3e158209cc481087e01a40ad84f309a21334a848b27106e0a041728dd9027234ba279c48127da056c02d805f09b70ffc16a42e582b60b921f9c41504050f7e1e7922e80d301a42c2857d09b60b84072865b02b6200c2bf8d8707be0fcc28382d489af3474268449b923e3b021d0d0fd2916468a1c4c2d905a20a32199c15b066507fe0ad8367012302440ff88868707056c2c3946b12990dfe6c383de841f0e2410742ff82b617ac33a84f10a0d09de1d2938080630e141c1885500610296052801083e71fe40f441019df245dc03990231b5a46a2012c1f302b6009424d89870b322c24080957b072e09dc1d4801506fe00bc163862f06b61f0c17f435b805e00540ad85a7259a1c4c3e682a1058a13dc2e742ff8c8e085415642c7aace361a13bc1f302b6126c4c385992af6011400a83a30862029c1158027005e2b9c966864683e7056cabd81f304ee11ec1be83d11bc909de13b81f307420f246f24277802a056c2cc8b09245107ce0ad8599004601ac1d284d7002a10c405383e6820309dc0e286ed0d62056cabd859900460bfc02186a304e600540138101005e0b1c6a181f285ff0714358815b2af61664011847b2b1a0df4686833484ef071437686e50d5e056c2cc802300860d6c00a82730656350c14f82ff042e08ac1d183e08283469c8108f8704ee417a09dc03b0275006e00d84f281d7006c075402b8056050206fc02b01bd15ae015888c810700ac04140938056024a040c02b0101026e015809a811f00ac047451b8056146a081c02b0205030601580c0887700ac21d416d805605b20d5c02b0355033e00d80ce884300ac210429980360a62193c02b064d0cee015833a8ab3006c4e4437b80560dea171c02b05c50fde01583f683ff006c0ff4555805655ca17bc02b05ed113600d844c8927) (q (ReplayFast.packedGroup 6 0x441d391090a221d4c3a0874723c61ef43f980e921d622140e690f881d3004c884839d08a640fa00fc3a7008a0bdc268801f2a2d00c6224803081cb168c06d826d07fa0bcc04b8148815b071412e40a38be6226442c93ed0145006653882250032116c00980d7064a0894029832908b212b420a80e48033035c194832500260c0400c80ad08b212b4072926503d10396242801301ae0c042f986e30dba499426a819f02ea05443ee8113027e1cac64840ad8026035c18085f30dc607f49328151022d006605680d7064a0ca4009830108b212b407284150031039604f801308b212b406b832506020a04072811104ee05f414640e581ae1b8c2f986350c0e245c194831f15420aac05393f1074e23d206bc5f3002612da06ac3e7014e0fbc24940d38082361c15b8944816709ec0594055867e0152068c1b70ab9033e0ad81c0809f13b402740bf8026101205ac0132ab500e601c8fce8107004c041409380be1552042c013245101a60ad89d480c32fac4914059861206b2027c4fd04e900c628b8211142a4b02009c0590026056c034806100d200c402c80130666056c23a83470602013c2b382d907da0e3c146848d27ed00c6034801300620744027815b010a0f4c1ec83db01ce4adc049851f0eee0d9a049c08507b2013c009803101ce0f6c1e9805902b654240e881c908a251ac1aa826d050224bc4098777017d02160098031025e2cfc02c815b164e004c0188135026604bc0e4804f002e1ea404284ed0a42147c6ac8347163a38a414c83df035e00ba042c1d10392056c228893d0b0d00c602780312ada004c23786b9009e01a401887a901ce02141be805907462cfc07f883c806301a4009808500b2056c593804f006247f4203846f10261ae41d18af506b20f7c25380be8063004c03480590062056c497881325860c4a018c08500d20e8c0098465070a0df402c815b164e013c14081f900d6074c13480d301ae142c01884290e51021602c815b00d2004c0278cdf08da341423888130d820d1cab6831325be0a041958231167d013e02c815b009e0c740ac8df90a3e0214027815b00b20c740ac8df90a3e004c0f18068809f056c02782810646326435786b12a7607d402c8b27002626fc04983d307b602d405781ab02aa0ad421a84e908dd024e02c815b164e013c140953b137e0c8c64c86b103ea004c274809302aa46ec43992ca8127056c027828106460164593953b098a01644df815b068e004c6b580e90551013e137804f07b601640098093136a4b0c0ad8b271ad6147c228946b04d9024e02783cf07fa0c0406a4091882a0bb2027c26f00260164048809302b6013ca3580cf01a22c9c96180e5054e0f14305870e81cb0c04009952901ab01640ad843b07d9034608e811f0d49033e02c815b0026013c2c3855728d611d419984e906461bbc96186c50aa61174067816d06e60342067c05903fd013e28f801303c654a402c815b0ace0d1c1808323090a4b0c16c847907da013c24681c71071024e02c81bb0123056c228852111c101660ad809300260164329857d0b0a4b0c20b8281012219f42ea40938afa004c2c2841702b60164140809101261b8c34480848127056c02c82810afa1614009836901ca105c048869900b20ca4a4d830102b60a042d185850afa004c20b8091093e0b641b38479071e1b648e087950fc62d1a048c6810cea1504175405980b20c9492a81c302b613bc373858501ca004c0dc83472b2a0b52030c37d0121008657c830b1579004e010815b164e0184010801302b610bc034809308f654ec05984cb01a2039c06740d186660abc30e83cb02d9033e0348021012611ec0ad801300c254ec26587a90cb60e9404887288127024c0348013085e00840ad81030c720184010801302b6033c2658991017f02fc01640cf82b60c8c1a340bf8c7209fc1d084150401024e010815b00d2542400980610a3e221c2fc83052a76132c04983a310de0dfa049c15b02060ea2030c15b050201a403080930c7209dc010815b01330cf41f684791b660d9a049c02102b62c9c03080bb0a3e1adc1af84511a5e00840ad9509020651ea030c02102b61bbc0348061164e542428f86b70d8a186410a8539167d0186030815b0042542459386ef01262cfc10a8098812701840ad80212a122c9c04980288133186436280938a4211eca3d406182b60084a848b270dde036c2d193810eaa0efc1798d2f05e20ab410a86d0804301840108325063e056c17940618042056c0308327010b0d1c03440618b0a15f417f849e804300840ad857d0b0a018402c834705a901660ad805880c317cc24f40598d6e0162010c15b06020c94194949b0042014c23c801302b61b848e087950fc61cc4042806111520512042c15b071d018664a840b19110086192815b08f20c0419484ef255e1e543f1801302b610241c782d9082a087c25988168027004c034802100c2021404983c3055237fc157409382b62c9c9a28859068d02160098069004201840ad9509164e1adc182934480c3194402c815b181a0d1a02cc5850bde13c405f4021802601a4010806100d2056c0099509164e01ac0338307065e02149a68461167e016492c8d9f021502160ad950900262c9c034806b00ce0c1c197887680c301841d4815b2a12021435d865d19560bcc8e284910646) (ReplayFast.packedGroup 6 0x3bc0a88037006601a414987a9299500de1b6836b07921562007c00f013a0e5c01280d9041209ec7f08015044a153c1628293051e00dc431816b006500de0f8832b001900ce0ad8863298a275a007c00f006e0eac0ad83e1013a056c01983a7234d003e00a843d04f60054053815b0066012c03c832b008e3e3c00782a1126a01841eb87a522ca2cb48ce4061802a00dc1d5815b041215ac1ee400f8066056c7c7803b00f200543ad91092362301446687490f4648048b283d7235a112400740478412011a025c01500f2056c0198037001a09ec02590a7047e04643ad82d7052e48f48ee8741041614242fc82908097005421e4033802a00cc03c85a7006e15246db82430096003404e8041087a0e5c012818720ee122406c820904f6423c0bd89830a9d00ce2d380370a9236dc025800d0e42145c0ad810b1d8609ec0198e6f16921d043a28769243a15b433080150f9a0cac15082d7032201b469840338b4e00dc025800d02b60eac08d80370a92169c390804b001a36dc085815b1d8609cc030827b053e06441528f0306560b5c01987410ed255ac036c2b31d2d00ce139827b29a200cc04e802501d101860d3831f00d9012e2a4824d1b6d00de2d38037001a012c126806100e201dc7758b391cae09cc2c98547213208dc11c866502c2463c151820905f501de6c48037001a012c12685a71b6e164c2a5866901520f248504071806e0034025824d0a2e082c3a2921d023d018601b800d0096093428b85a700c23dd4105803b1b6e1d243a28aa50a8e1c3490e9099023e003477580711b4d012e01b800d02b646346c490a7047e012c7c793b30e921c3403b8deb1e0101de9d98745243a056c1e683d1022e2fc48d6404b82b6012c780808d002a0b6a025c15b1b12429c11f80770cce05cc8d683c922ca012c244403782b600dc8c68d8901e20f3406c810b04f6056c884817b013a009404d40f182b600dc8c6916501e23e3ca028489088e110422591ad234e46748d88497110602da078c03702b645948c68d8901e2042c62583e700970e5c17b40378b4e012c6c48061006e03c408580a9050e152c4038b390e96305476e40f187a206f2054c0611b12423c6258397002a135a01bc0611b12169c1e483cd021602a42a590a11d5200dc37982a5215102a62d38db680c336242d3806107920f3408580a90a9636da054c10b21423cbc754816f002a22da030cd890a2e169c03083d1021618bc1068745243a512484780f1189501860ad85a700c2090c09b8f2f1cb2423a030c51700c20a1c403874b182a0442030d0a11e5e2fc4847404b8a2e43c4025824f04863bac84c827327aa2fac16b82e91eea42fc5a487410ed234c415990588097145c2d3804b1eea00ec5a48db7154a1d04270854721321da4139942d046e0b3485f404b809646242d3819d041209ec0238eeb1672151c2a590990f52373a023c079008e0224030404b82b612b41ee80a91eea09ec256815b009608241f18079030e0182054c5170b4e00ec5a48db7154a1d242a390990e1a372c775816f015201c60388dce823f169ca24922b0ae21be42a3811f07a2372c84c411f9b96428208bc15b22ca1df42d394492456423c6c4914a822333247b1410b82b62582078c3970139004619e80112a7611e41b386390be603c2008c011022200bc1c4810b08f20c8c157410b871211e419180ea80230cf40098011005e0e2423c83230206086c7c3824d1e2d040e05782d5023a2cfa008d53b0206004431c410386ce54ec23c833d065203c66d983ec81d703c4009833d01d60b544bb8713011637ec9ea40f181d609bc078801106ce1084103853502ad03c623c8343005e03c4a7c401188f20264008821b01e30e242f9853481d7026415340e983f211f2065c0e7015e138a04cc2d5013203a4033804301da0d9c14685f7054a17d427183ed05b20e3c3f2847904de032a04cc09905aa0e9c00987a911b20a9405783e1158e113a074c09901260b541d380670086004c19a82a509c603a423d83f503da12c435c86c1260e03ac15d83d10ac903ae00986b5089d03a616a806709c60a9404c83a7002617b4073849d07c2113c1af80bb042d0266021801301d2490c1518099054a03ac3d4812101fe0bec0738235089d03ae15280e90be60d9c5f680ea813309bc07485f3013103ae1f684791b660cf2074c28d05b20a8c01782d108f209bc146802f05b20a9416884790026032c092822d0679032e02180130f52048407f80e70e0e113a001c01f0006032c074805f1a8a004c4b240e98196437c05b80e88007007c065809d003e032c7ea85e101d602dc02f84d11a8a004475e8053082609e40018113050903ae00f90df019603a606485ad00264382065c01321be43842d683971faa17844358ebd019635dc0c680110076087481d40cb8b5a0e5c065801119921d1457e874281970e5c4358ebd0b5a0634837828710024764319903a803f007c01780e901d60e9c0788fe1079a0f2476191050062004426880cb1a3900c6331803081e303ac2d683a701920e741e683c9094612d475f90e7049e1ce2075d3c7221616b4075839d094643b2075c3a7019103a61d3809d08d60b5200fc013003e43cc01780131fc60f347628037278a0e9c88484a321d60e7454f92e6803f00bc00983ab278e01cc00f80131fc6)))) (q (q (ReplayFast.packedGroup 6 0x18c2ba803d10a20cd47884033802604e4033806b074a0e9c1cb8107031e06240cc83d1006606ac0e282490c2615d40d041ab9ffe3fcc8008ffb0fda3eca0ccc77d03323fcc05a8f9d039e3fd20ccc199076e1e7401e91d9075e072a0cccf1d1e0e3c44789843700c506261cb83a7074a01ac09c80130a4a019c083818f0efa062440f84c5005a361c21e8d171a1a2c540d583af038e3c720c4c08d07a20c341dd83c11b0e062412a85270d9e14fc1a087fb02521e8c05283b70006188c800418f80a618bc1f087ef1b3e4922083c053005a041ca3880cb07c20f9c39d84c50065041e3be81c9033218cc1f387f50ff606748f191cf0f460744a2b8e4b07d209640c7810683a3402c7f9898d1cfd07267ce8fa71a2e06640e9413983a20e941d383970b5a04e4009877d103e0f840e4900b202627dc78e8fa906ae0eda0f9c259281104e60e885ad00ce0e941d3839703fa04e4009900b1f5207cc74483d103c61e6c1b180cb137107ce1d281d10b5a004c8058fa9074e07f40f9887883fb004c0e441d1874a0e9c7fe813903a23a1c80481fd1f4d04e692381390b7107f61cb852f03e7078c3cd41d19fc20e9480483a71ffa019c1cb8fa703da2cfc6c381f107a60f443be902503d20d8c0e8879a83e33e9c8048e1b20222a342f884e7056609641158fcd09fe041426741ed811a022c59841eb87d204f20f4c44708723c6c19a901a83c70e5c0e841db842a04fa0e9cf9f105e39ca0e8d1e30812515a0e6d4cf0b5a44fca2b904e83973e7c7d48d7d1f4d07266678ffe838f3c4421b8f12838b129439e8f18816b03ec29f4083a6da132405a808300260714194873a838b020c0e2813c810713240419248838b34bc09340b5811a019c6c380b5040e0ca406582a6831313f421683c680cb017c6a2404980920e9c1e6813307fa049a024c3a700924bc4032833b074e0e62051c54f014605be0b7818924ca05820e1c1090ad205720b1c1630251070610c85690245038607081ba835b06b40b041bd84b2049a0ddc20503731054064413180a6011e20a824480231ac457340098012060c33b8683264600442fb85ef264617cc15182e707e21d5436881d10585004600485ef075213ac34181830eaa070c0e886770be61b440048e1307fa1a342fb81310a76011a004c5f3090200441eb81830d221a3433081b70372566c8c2800d0012469a0dcd10f228e4574004c24d001106de7fc901f1c7e0e7c064400987d2145c8f787ff100e47943a5800904190046348868d0021060e33b86830d221a342f983c907a217dc0c181b7077a13ac17583690b1211dc05b8713019238fc6258ed92276456c6d6915c836f04cc0c1c68d0d221a0c33b83d10792130c2f981830b120ea4019873b08f6263c09e41838bde17dc1758bb5077a060a008c71302e5003e00780108207003c08140eb801e03aa04cc00f013100860078020835f003c10741ad801e0e22072c00f01c9030600780c08357003c210419f801e0dea016c00f0059065600789568323003c2a6418f801e1512029c00f00a5062600785348307003c227417f801e07ca0bec00f0a1d05ee007837682f3003c2724173801e09420b7c00f09b105b600784c682d7003c24c4163801e12320b0c00f08f1056e007844482ab003c6184153801e0a320a4c00f0abd051e007838e828b003c1b3413f801e1d9a09ec00f067904de0078670826b003c1a14133801e0b52097c00f05bd04a600782d8824f003c1404123801e0a6a08fc00f04e1046e0078b28822f003c55e4115801e2aa2088c00f15c1042e0078af68213003c0ca40f1801e2bba077c00f156503b60078a8881d3003c5f140df801e062206ec00f03050366007817e81ab003c5e540cf801e2c42058c00f15e502b60078bc48153003c494409d801e2492044c00f159101ee0078b5c80f3003c5ad4077801e2be2038c00f18b501b60078c1a80d3003c61b4061801e2f92025c00f1949011e15c856504a900de04b80ec806708ac56340259c06115a00cc01916f9005617781da801f09ec007809d004a00cc10480d9002a480c01b801f0a9e07c4162894702ad00de1398033013a003c00a803703f203640128397020e18bc901835b013600ba01bc09d002a07e4033806b004a00cc104815b04e6361c053808909fe023428183dd06722c7401b400f813a0094019820902b609cc007801500d6019c1d38d87014e07e404484ff01aa037c19c845f006f04242d8400f813a00941cb815b04e6003c2d38015074e0e940fc8037008e14a45a5804b1ffe3e7469e84b900f5012e2d3800f0a522d2c0ad891510d6041c7b24047801e056c0238ff310d64502023c00f02b6169c5a5852b1f3e0ee482b4037813a0e941d3800f02b600dc73f8e931dce0a2476a403782b602741d3877d072e003c2d3942907c2027400a81f9074a0e9c012839704e6085c3fe874b0ff61e8c0ad877d002a09cc00781070c5e04541b28da51cf900ce06c815b04e6003c2d380790dca218c21181c50b2e00cc064839d006e011c61086f12902373c00b92f1019d011e00785a701920e7c0ad80b701ee2a641c840378dca02b2019c8631b7600cc06c88630dca071403c815b04e604f40588147019e03bc18080dd095a2574932850c8067036443186e5038a108c03c815b034e153ca4680b10d0a) (q (ReplayFast.packedGroup 6 0xabc18b89b3037603241a4841504bd008603b802080a30eec09940378dd64fb401b403f81ce07d41918c9903020474359803f010e0b2a01fc0af00a20ffc081403d800200fa00bc317002e056415f86af05fa063400b826f02b20afc35782fd0f662fb402b8819055d005e07382af014e00f435d8d87002e0b84000846901d500ae0298415005501de20a802280c7105403d40578dce0c6c32980130d2e015c103822080af194c18d803d87de0202010c06300ee014c01080ed062a008c04f81e100fa00b43698153018200f402b80b1077601fc0788d9d19ea020c0a580ef029e045a03fc3bb06fa3434ac78429167d015e029806300ee008407680230da60c5404f93a0807b008c029806300ee00840768153013e049c04492bd282e02c2010c07d00c601dc02980210c2a0222010d53b03ea018c03b802303de01f401680530216205c2ee87df0fb61f743e587610fa22024191805700421de41a7812504de1ac435786b3052a0454a9080bd0446085c130930128661aa408880b1086a19ac01e819501825634a9a4057805a042c19185dd004607bca5f86410c8602c408b84c500ae0694151913080fb018c03b84bb0059018e0168063097a12bc04680ec80c7054c060807d01da018c0b5407d80a601fc06b80c100fa02c4011809f07ca0c94044407f818201f40588153004607bc009810b102e1f74395807f01da027c1f292a50112045c373814f01a2194c5d485ef030613ac2fb83751c26137430c407f834e4db420f8088807b17fc0d94023807a05d4011818b05624a0413c403d84f2008c0c5807f028612cc09186dd03ca004c0a68097038216a42d682b111521f6c3ee87d10e5649cc19280d7035200f412d855d029e176493581b0807b008c0c5807f028612cc198864b0c5a110c01e40978026008c0c581e50182025c10c815300fe050c09186dd056222a43ef87cb01460c2412d8ba90aba053c2f785f7030606c426e81dd03a9028e0098325000244aa04bc023031601fc0a184b30c822aba03fc07f0562004c13c80230316130c301928102e901fe011818b056212f40a980c107764af4093819102ca197418b82fd2b3e0df4115407d8986004c0a9934b00f9008e011817504f201fc10c8311270e0ac203fc02302ea069c04b82b0807b048c36b807f0c0217fc0a980c1036200f40ea4023a6da0864137952f0d660ac425d819102a603040928023052a01ac2154097883e12bc046c15325d2050c20a80b081071f7c3e592d506e20fec1fc80b90d7604aa03ec3bb1ac605442618daf02be0c0ca114075897a00b2031c08307f9015e18c95a0807b0df4ace403782ee14c2019c5d50d2d00c60538084801700340008013072e00dc38e800b007a0e8c02b91a90066126c29e8031230a0f248d140338002003400982910e3a0e5c1d18057006646a431c83d7079a0e848c28ab10cc6055c09d909d0a26125411581ad017e05b202bc6230b5a24648bb4033806646a429e88e907ae3bd201ec0570c4612248af4037801a00040098397006e00f402bcbfb05ba456a01ed4a71aa62c6446684df0e8e3ca446d9060806f000431c8179000218e41d180450002004c01b8129007708ac966812e806f0aac15783cd07ae061c43e810d01ea52cc6828dcd095100ce8d49185079223a2006c001005d002e0528f8480030e9c006800100260f82000c001072e002c0098489074e003400083a500662e8403e8ec9221a36b48894033872e014c066874123c607ac0e6400b801a00041d283a7072e002c019800300260f9c0ce82a5053e55b46fb86c910d6413c3b590b6806736fc000400b80020e5c244800b001a0e9c00983e701ee00cc1558183074e04f413b80850646049a019c2a105060e9c3be8001001a2f9c106874123c6014c03583a5072e149409e83e91a1a013c13b94cf070e049c2d685af07020d140be862b025d002e1cb83a70002003403583a50456025c2b18e2726ba252459f84890006004c47e8213021e051c09e8153028a0ad45d0811308f6341c1af800a801b003404683a50002019c186806b1b0e0be401983d11b460f441cb8215024e4e04051803a8067019c065400d801a039c0cd8032801b00340008037006500ee2448002806f0f6c1d283a7072e122407d80370b5a24547ad8f251eb210dc03a4037a29a3d948a09051007601d2019c013103d00360098001074a0e9c1cb877d001a207c4fb8489229644fc1f5904f1ec6515c3d68b48801b0e9c3be800100ce0e941cb830d00660034625913f209e082c0f187408067014c006c489011a4594121824d211e003410b822b0a86064c132848e8003019c1d283a7072e04e4029801300023ff48048fe11f4e14cc02b803303da2cfc6c381f107a240940f4802c80673ff43be8e8707c2258429781f3042d0006009813900a6019c03583a5074e0e5c019800107c200b401b862f0fde085c1158097249223f4683826f093a2cfc0968bd106be04fa01bc2a50e7600dc47b40018066004c09c806700d60e941d383970002207c4fb819880031df4046830d1b0e00040018fff1fe602d407d8f9d0b421fd402b82b323c6473c7e283791c9604141f48259024e07d429b4001811a0c341e880630a5250a442586130fea000401e91e3239e0de41f480991e2a2354783810d018a1f4a031d00b1f3e) (ReplayFast.packedGroup 6 0x49c1fe809a806b0204008826f27a60b8421f8013055e0aac18b8035046a120401c4011887e0b8401e80411b0e140404080172a5e004403c403d81060204137801307c2120410b8039a59a05ca01bc01301ee05ca01ac317006d00b600f807b006a00b401c82d1018100d6099804517e6145425187d6805b122402a8002804700f40118001072e027c0f08169082a00b413780050f3202f4071871100b2011c02580350b9d012e01e809f004600b41378005017a0784071871100b2000431c80eb062e0552023c017058e0552016c415007a00b404f81e104de001401080bd01c61c5438887170e4a01643f0883f009601a45e3814f00d900f60168137024e008c03581690002003402887990a1618e404f8415007a011c9b392ad0f2a06d439880751915011e093801302c2036c1fe93812b2247141de83a307660f9a016c023000200b4023800d0c720142023c02d00261b9c2ae83250d2e0abc01f873b04de2562016c5f3004600340288325005a008c000816901d613ac163402d80460004026402584de0012011c4110371001e03b802c800b049c0118317008e049c03080250cc22fb403284bf000e24bc002806f0996023418a8001224d02365b48d7316d5001e012861b000e2d94208824480cb033c20a824680c3011c093806500c206fc20a8232808f049c011c0470126008a038c0ab12c2188c0034047808e025c032806100e20c045f6808d16260c245b740618c3601842f98053000e000431c407180ca011c038809d064a035a04ec0650c36001c5b7407180e200045be4071808e54ec00280711625011e04b8047004a186c00380010c7217646c68004808f025c0238053004a186c00380010c7217642e8953b019d025e145841501a9023606b8065811a1054074812700ca0094046841500c1019604680650127105408a4065864a02340098093059e04c403284150159024e0468411005e00040dc408d83be0094119801302d6091c0938325004609140028b4702261f7c392832d047a01960a792c308f608b2012c013012603641228569024e0194012832322560c2c145807f802e1c4a032c0d90ad2198412381e5062a120c4d889a3011a103c145824b0bb2080c18b92bb00fe0192049c097024e024c20a8013022a0c8c0298025005e0b3c05680a10459024e0498415019d024e0938093082a0274054841901a9024e18b814f002e024c04bc41501d1024e0988415013e0c547478115015a3aec159877a811b102420a822681130e04029408780021204041c61b000e05ca040c173002b0054093407980f20aba03ec0e50c8d01ee0d7840f02fd01e6a8582a680ef046c03c81090c860c2c461407380c60572038c6dd097a499c20a80210fba098c089944480cb004c26580651c4501be98d8065842e567a02ed45d01750096000802480a30144093403d861e00f2028c015035a03940ad401580a2009412c805d000e004c38f802f0c4601941508015054a23243d580f300de40843c4905e80df004c46487ab000e1c7c017862300ca01bc9e981b680df093c02b4065802605c4039824f0935005600a8fc880bb1404028c025009a0104037805f270204ca026c0130e2500f618a8070804b355c00340158026430c1278eb2800f013401e8007087e0b84028801500ba0ba411d84f509fa0a74961860d1ade356c2a880b6802b00940938265007a006402684f915c6059c00a832a80bb00f401291d1009a0b84028935d024e099c00382ab06be05ec01740579d661e4c74a4051804a049c0038d2f026900960038051007e009402b805d002603dc01e86eb0c6a258463e833680bb004c0fb80932599015e028804d054a009401e86eb000e004c31a93ed018614943038609176a541405b402580a200f4375802480a301341a5803d00a21bac0038013008a4f342a884a30a020b8435f860700ba016c245826f0b7e1ccc0fb82aa80a300f4a9d80510be6013418b800700260b8428082c103cd0146026834b007a1bac0038859018618d40bb860705561ccc2c880b6809b001c02680510092019405b4051809a00f402080071a8a017c5f989a0809b004c38980130e7600f400382e11a0e01340218093087e10c409a404d854e0abc1cd835e807b001c01cc40f0822037a003c19f007a29c4a9d812704b206ec0708013007213e428282f5030a2b8c250804d1a721444003404d80263fbc8138311071500e60cf803d2a7629c409381bb01c2004c01c82af0bea0dbc0268fef062206ba026c0130efa0964026800709124142026c013009900e601c803d033e29c418e80e10026140400e805125ce1d3458c874920ae1e8c2518d5120a10146170801312c208ec276836f009b12248b24039807a067ca9d8a71063a06ec0708169002640ac78e8501003a004c7f18fa9024e0964242804d00e617d4150836f23a200e47ff877305662b0c25d81d8809b1a843fa87fb239e1e8c72585192016128c7ff403d833e032400980570be600f43cc8133058e01341d58051077a1b0c03b84150a3501de009826f0dd6085c23383b30d9500f60cf80570be600f49e380850265015e0cf93ed0c7200f402b84d7003a0064093803d0026038415792df0f9a25841d886a503ae2c640228ffe80af067c064801304de1bac31a801907e6015c268802500b6149407c813280af))) (q (ReplayFast.packedGroup 5 0x4c31c80192a7602cc2ec802100c610546c6811b062e01fa002c569002d000e0438014800300040048080800306f4040806b0002003400980110c7200142f68d59006a186c0338397003e0a8c007877d0006182c49f89070052138a001c2a3261a000c00e802b132a006a00fc5ed2486004c00881bd054e00b40138295002a25dc00f9249018e03aa00ac0130016014a002cb7d006a1afc8e887cf000a33f404582a3032e046400a40058ea2001201ac05d000900ce12c822c805300a400240038006335a018c003075900b641880048057000c7d1401f84ca001200ec003203d006e0018fc8802f000c810401580063fa2008c009000218e4150800f16fa356400b83a8801f000c000800d0946407c8108fa303f61684802400b800638fa004c0350019000e001800d0002004c0058043001e09bc01f800909460dac0088015167e048468681a70132058c0804015807e03f410a802b259a1c4c115834b011d004601f80130c721134152804f0e2604f2004c00b001e00fc13780030026019c00484e306461f0c04a813c8013000c007826f001600fc0008043024203fc10a800908fa0d2c04c94708013004c1f380850ab60c9400486e70065003e001800d0002019c0058127001e128c9c0801109c606b431c87991c81004609384a32702003400080430022026431c400f8006019c00580cb0016000c006801300ce010c00784e30f8606b40338001006218e2007c00b00060e5c2448127001a004c021812103f208541da826501ee014c20a84008007002c0078e03003e004c268805b0a0a0b84001826f02e604cc9988070801f004c00584d100be1414007800307c2287401b40118242076c10a80908007002c268805f087e003c001800b008600b4099807b016e006c02a400f86c20052005c011001e09bc01080010072002c29183a3008a004c006801d00760b3c01e80eb064a0d340a485f8807b148c0098d0d009e08ac22a8387079a4b34044403b8252148c22a83cd00750076007826f0022000400580390a460e8c00983970c361e64921844d125e1c6ca9d8141009e04f4126815706960c5c069872f2599003e0088127001a00d400880390746000400587991c82004c1cb861b02824e0412c800d027a093412781570542007400784c0803b007402b8e6a807300441cb84890002004c8ad94a722ba412c2d6821c806b0144093807d035900c63cc8013158a00641d480172a76113449784f50a3a00c41ca40178bda049c0b7840307f9005605b84888023004c0088045006a0f340248bf3002a005c022843f05c214041378235055e01e4291835d15cd00561e6801f002a) (q (ReplayFast.packedGroup 2 0x1c0128005005e005c000801d001a188c19183170386002c06e85d1023d001601080090346001406f40098002009431c953b0166176400b800d03860c040898030800f00040018087004a00240008013001e000420a8023002600341918317000e01ca007c325001b000403f8032801300040018023010e) (ReplayFast.packedGroup 0 0x200940098087000600140078000800b000400980870006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35322 : (runProg 6 (evenMask 217) (s35322,get4 s35322 0) p35322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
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
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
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
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h44 h48 h68 h76 h84 h86 h88 h90 h102 h104 h106 h112 h116
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35322 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R Z7256 u82 82),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4760,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,Z5612,Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R Z6584 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z212 1),Z4040,Z7438,(R u1 Z212 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4911 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5820 u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3214,(R Z6911 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z440 65),(R Z4302 u86 86),(R (R Z7680 u44 44) u92 92),(R u65 Z440 65)⟩,⟨Z1500,(R Z5080 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2536 113),Z6134,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,(R Z7034 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z702,Z4544,Z7807,Z702⟩,⟨Z1798,(R Z5353 u86 86),Z1798,Z1798⟩,⟨(R u102 Z2791 102),(R Z6292 u83 83),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3589,Z7162,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R (R Z7285 u44 44) u82 82),(R u65 Z25 65)⟩,⟨Z943,Z4800,Z943,Z943⟩,⟨Z2107,(R Z5656 u106 106),Z2107,Z2107⟩,⟨Z3082,Z6628,Z3082,Z3082⟩⟩,⟨⟨Z264,(R Z4084 u76 76),(R Z7483 u116 116),Z264⟩,⟨(R u90 Z1321 90),(R (R Z4951 u76 76) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2339,Z5861,Z2339,Z2339⟩,⟨(R u63 Z3232 63),Z6936,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4348,(R Z7709 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1536,Z5127,Z1536,Z1536⟩,⟨(R u113 Z2573 113),(R Z6174 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3420,(R (R Z7056 u83 83) u92 92),Z3420,Z3420⟩⟩,⟨⟨Z718,Z4638,Z7842,Z718⟩,⟨Z1846,(R (R Z5390 u86 86) u106 106),Z1846,Z1846⟩,⟨(R u127 Z2850 127),Z6412,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3637,(R (R Z7180 u82 82) u83 83),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3883,(R (R Z7348 u44 44) u83 83),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,Z4848,Z1082,Z1082⟩,⟨Z2145,Z5712,Z2145,Z2145⟩,⟨(R u63 Z3127 63),(R Z6688 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4142,Z7611,(R u15 Z314 15)⟩,⟨Z1366,(R Z5002 u76 76),Z1366,Z1366⟩,⟨Z2367,(R Z6056 u92 92),Z2367,Z2367⟩,⟨(R u127 Z3257 127),(R (R Z6977 u44 44) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4452,Z7739,(R Z588 u44 44)⟩,⟨(R Z1627 u24 24),Z5154,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2671 u20 20),(R (R Z6216 u44 44) u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3488,(R Z7114 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z743 79),Z4676,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1905 102),(R Z5436 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2929 49),(R Z6480 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3703,(R (R Z7215 u82 82) u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3998,(R (R Z7391 u44 44) u83 83),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),Z4880,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2223,Z5762,Z2223,Z2223⟩,⟨Z3177,Z6888,Z3177,Z3177⟩⟩,⟨⟨(R u40 Z368 40),(R Z4254 u86 86),(R Z7650 u92 92),(R u40 Z368 40)⟩,⟨Z1468,(R Z5033 u76 76),Z1468,Z1468⟩,⟨(R u49 Z2518 49),Z6094,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7000,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4496,(R Z7763 u116 116),(R u79 Z658 79)⟩,⟨Z1712,(R Z5314 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2744 113),(R Z6254 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,Z7133,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z760 15),(R Z4738 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5493 u106 106),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2987 u26 26),Z6538,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3761,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R (R Z7262 u82 82) u116 116),(R u1 Z7 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z4767,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5627,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z3049 127),(R Z6592 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4048,Z7442,(R u65 Z225 65)⟩,⟨(R Z1257 u26 26),(R Z4918 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2302,Z5829,Z2302,Z2302⟩,⟨Z3218,(R Z6915 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u65 Z449 65),(R Z4310 u86 86),(R (R Z7685 u92 92) u116 116),(R u65 Z449 65)⟩,⟨Z1508,(R Z5086 u86 86),Z1508,Z1508⟩,⟨Z2541,Z6148,Z2541,Z2541⟩,⟨Z3375,(R Z7040 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z706,Z4560,(R Z7812 u116 116),Z706⟩,⟨Z1808,(R Z5362 u86 86),Z1808,Z1808⟩,⟨Z2806,Z6310,Z2806,Z2806⟩,⟨Z3595,(R Z7166 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7289 u82 82),(R u65 Z29 65)⟩,⟨Z1037,(R Z4806 u106 106),Z1037,Z1037⟩,⟨Z2122,Z5662,Z2122,Z2122⟩,⟨(R Z3095 u44 44),Z6660,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4100 u76 76),(R Z7487 u116 116),(R Z272 u38 38)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z4963 u76 76),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2345,(R Z5942 u116 116),Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R Z6943 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z529 15),Z4359,(R (R Z7724 u44 44) u116 116),(R u15 Z529 15)⟩,⟨(R u90 Z1545 90),Z5135,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2597 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,(R (R Z7063 u44 44) u83 83),Z3451,Z3451⟩⟩,⟨⟨Z722,Z4646,(R (R Z7847 u44 44) u116 116),Z722⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5398 u86 86) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u40 Z2862 40),(R Z6438 u116 116),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3644,(R (R Z7186 u82 82) u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3903,(R Z7356 u83 83),(R u65 Z68 65)⟩,⟨Z1086,Z4854,Z1086,Z1086⟩,⟨Z2155,(R Z5725 u106 106),Z2155,Z2155⟩,⟨(R u63 Z3138 63),Z6696,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4158,(R Z7630 u116 116),(R u15 Z320 15)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5009 u76 76),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u102 Z2394 102),Z6066,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3261 127),Z6982,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z618,Z4466,Z7744,Z618⟩,⟨(R Z1631 u24 24),Z5166,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2706 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3495,Z7118,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z747 79),Z4700,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1955 102),(R Z5447 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2943 113),Z6494,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3718,(R (R Z7222 u44 44) u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4006,Z7421,(R u84 (R u68 Z179 68) 84)⟩,⟨(R u88 Z1165 88),(R Z4886 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2235,Z5767,Z2235,Z2235⟩,⟨Z3197,Z6895,Z3197,Z3197⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z4266 u86 86),(R (R Z7657 u92 92) u116 116),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1478,(R (R Z5039 u76 76) u106 106),Z1478,Z1478⟩,⟨(R u49 Z2524 49),(R Z6102 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),Z7010,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z671,Z4508,Z7768,Z671⟩,⟨(R Z1737 u38 38),(R Z5321 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2768,(R Z6262 u83 83),Z2768,Z2768⟩,⟨Z3553,Z7139,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z764 15),(R Z4743 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1977,Z5588,Z1977,Z1977⟩,⟨(R Z2991 u26 26),(R Z6550 u44 44),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3765,(R (R Z7243 u44 44) u82 82),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R (R Z7269 u82 82) u116 116),(R u1 Z12 1)⟩,⟨(R Z889 u26 26),(R Z4788 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5635 u106 106),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 Z3057 127),Z6608,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4060 u76 76) u86 86),Z7451,(R u65 Z233 65)⟩,⟨(R u90 Z1264 90),(R (R Z4939 u76 76) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2316 u47 47),(R Z5838 u106 106),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3222,(R Z6922 u83 83),Z3222,Z3222⟩⟩,⟨⟨Z459,Z4322,(R Z7694 u116 116),Z459⟩,⟨Z1515,Z5099,Z1515,Z1515⟩,⟨(R u49 Z2545 49),Z6156,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3392,(R Z7044 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z710,Z4578,Z7817,Z710⟩,⟨Z1814,(R Z5370 u86 86),Z1814,Z1814⟩,⟨(R u63 Z2824 63),Z6334,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3616,(R Z7171 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R Z7294 u83 83),(R u65 Z34 65)⟩,⟨Z1063,Z4812,Z1063,Z1063⟩,⟨(R Z2131 u106 106),Z5684,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3109,Z6670,Z3109,Z3109⟩⟩,⟨⟨(R u102 Z286 102),(R Z4116 u76 76),Z7584,(R u102 Z286 102)⟩,⟨Z1341,(R (R Z4984 u76 76) u106 106),Z1341,Z1341⟩,⟨(R u48 Z2351 48),(R Z6036 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3249 127),Z6961,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4368,Z7729,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5140,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2609 49),(R Z6196 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3456,Z7081,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z728 15),(R Z4654 u106 106),(R Z7852 u116 116),(R u15 Z728 15)⟩,⟨(R Z1892 u38 38),(R Z5406 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2881 u24 24),(R Z6450 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3661,(R Z7191 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3974 u76 76),(R Z7360 u83 83),(R u1 Z101 1)⟩,⟨Z1096,Z4860,Z1096,Z1096⟩,⟨Z2203,(R Z5735 u106 106),Z2203,Z2203⟩,⟨(R u127 Z3153 127),(R Z6704 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4168,(R (R Z7638 u44 44) u92 92),(R u79 Z335 79)⟩,⟨Z1413,(R Z5015 u76 76),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6078,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),Z6990,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4476,(R Z7754 u44 44),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5175 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6232 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3501,Z7124,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z751 79),Z4724,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1959 102),Z5462,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2953 113),Z6520,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3733,(R Z7226 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,Z4020,(R Z7425 u92 92),Z194⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4897,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2240,(R Z5773 u106 106),Z2240,Z2240⟩,⟨Z3201,Z6900,Z3201,Z3201⟩⟩,⟨⟨Z406,(R Z4282 u86 86),(R (R Z7664 u92 92) u116 116),Z406⟩,⟨Z1482,(R Z5046 u76 76),Z1482,Z1482⟩,⟨(R u113 Z2528 113),Z6110,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,Z7026,Z3317,Z3317⟩⟩,⟨⟨Z690,Z4514,(R Z7787 u44 44),Z690⟩,⟨Z1765,(R Z5340 u86 86),Z1765,Z1765⟩,⟨(R Z2776 u38 38),(R (R Z6274 u44 44) u83 83),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3560,Z7146,Z3560,Z3560⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4748 u76 76),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u40 Z1984 40),Z5597,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z3002,(R Z6558 u116 116),Z3002,Z3002⟩,⟨Z3773,(R Z7247 u82 82),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R Z7279 u82 82),(R u65 Z21 65)⟩,⟨Z937,(R Z4794 u86 86),Z937,Z937⟩,⟨Z2083,Z5650,Z2083,Z2083⟩,⟨Z3068,(R Z6618 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z244,(R Z4072 u76 76),(R Z7465 u116 116),Z244⟩,⟨Z1273,(R (R Z4944 u76 76) u86 86),Z1273,Z1273⟩,⟨Z2327,(R Z5845 u106 106),Z2327,Z2327⟩,⟨Z3226,(R Z6930 u83 83),Z3226,Z3226⟩⟩,⟨⟨(R Z483 u26 26),Z4340,(R Z7702 u116 116),(R Z483 u26 26)⟩,⟨Z1529,Z5117,Z1529,Z1529⟩,⟨(R u49 Z2549 49),Z6166,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z7049 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z714,(R Z4624 u106 106),(R Z7837 u116 116),Z714⟩,⟨(R u40 Z1819 40),(R (R Z5375 u86 86) u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u127 Z2840 127),Z6344,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3620,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R Z7331 u83 83),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),Z4838,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2141,Z5707,Z2141,Z2141⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z6680 u44 44) u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z300,(R Z4128 u86 86),Z7595,Z300⟩,⟨Z1355,(R (R Z4995 u76 76) u106 106),Z1355,Z1355⟩,⟨Z2358,Z6044,Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z6970,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z568,Z4430,Z7735,Z568⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5147,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6204 u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3463,(R Z7109 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z735 15),(R Z4666 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,(R Z5415 u86 86),Z1897,Z1897⟩,⟨Z2912,(R Z6464 u92 92),Z2912,Z2912⟩,⟨Z3670,(R Z7198 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z3986 u86 86),(R (R Z7374 u83 83) u116 116),(R Z113 u4 4)⟩,⟨Z1129,Z4866,Z1129,Z1129⟩,⟨(R (R Z2214 u44 44) u47 47),Z5750,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u127 Z3164 127),Z6712,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4180,(R Z7646 u92 92),(R u79 Z344 79)⟩,⟨Z1452,(R Z5020 u76 76),Z1452,Z1452⟩,⟨(R u49 Z2510 49),Z6086,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6996 u44 44),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4488 u106 106),(R Z7759 u44 44),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5186,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),(R Z6244 u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3521,Z7128,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z755 79),Z4732,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1969 102),(R Z5488 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2965,Z6528,Z2965,Z2965⟩,⟨Z3756,(R (R Z7230 u82 82) u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4028,(R Z7432 u92 92),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4905 u76 76) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5787,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3210,(R (R Z6905 u82 82) u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u1 Z423 1),(R Z4290 u86 86),(R Z7676 u92 92),(R u1 Z423 1)⟩,⟨Z1495,(R Z5055 u76 76),Z1495,Z1495⟩,⟨(R u113 Z2532 113),(R Z6122 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R Z7030 u44 44),Z3324,Z3324⟩⟩,⟨⟨Z694,(R Z4526 u106 106),Z7793,Z694⟩,⟨Z1788,(R Z5349 u86 86),Z1788,Z1788⟩,⟨Z2781,(R (R Z6282 u83 83) u116 116),Z2781,Z2781⟩,⟨Z3578,(R Z7158 u44 44),Z3578,Z3578⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z4753,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z2024 u104 104),Z5605,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3012 u106 106),Z6566,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3795,(R (R Z7252 u44 44) u82 82),Z3795,Z3795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R Z7259 u82 82),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4761 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5614,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u63 Z3036 63),Z6586,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4042,(R Z7439 u44 44),(R u1 Z213 1)⟩,⟨Z1235,(R Z4913 u76 76),Z1235,Z1235⟩,⟨Z2295,(R Z5821 u106 106),Z2295,Z2295⟩,⟨Z3215,(R (R Z6912 u44 44) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z441 65),(R Z4304 u86 86),(R (R Z7681 u44 44) u92 92),(R u65 Z441 65)⟩,⟨Z1502,(R Z5082 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2537 113),Z6136,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3342,(R Z7035 u116 116),Z3342,Z3342⟩⟩,⟨⟨Z703,Z4546,(R Z7808 u44 44),Z703⟩,⟨Z1799,(R Z5355 u86 86),Z1799,Z1799⟩,⟨(R u102 Z2793 102),(R Z6302 u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3591,(R Z7163 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,(R (R Z7286 u44 44) u82 82),(R u65 Z26 65)⟩,⟨Z1023,Z4801,Z1023,Z1023⟩,⟨Z2108,Z5658,Z2108,Z2108⟩,⟨Z3086,(R Z6654 u44 44),Z3086,Z3086⟩⟩,⟨⟨(R Z269 u38 38),(R Z4092 u76 76),Z7484,(R Z269 u38 38)⟩,⟨(R u90 Z1324 90),(R Z4955 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2342,Z5867,Z2342,Z2342⟩,⟨(R u63 Z3233 63),Z6937,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,Z4352,(R Z7720 u116 116),Z512⟩,⟨(R u90 Z1538 90),Z5128,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2575 113),(R Z6176 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,(R Z7057 u83 83),Z3432,Z3432⟩⟩,⟨⟨Z719,Z4640,(R (R Z7843 u44 44) u116 116),Z719⟩,⟨(R u68 Z1848 68),(R Z5394 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u127 Z2852 127),(R Z6430 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3639,(R (R (R Z7183 u44 44) u82 82) u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3885,(R Z7349 u83 83),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1083,Z4849,Z1083,Z1083⟩,⟨Z2146,Z5714,Z2146,Z2146⟩,⟨(R u63 Z3128 63),(R Z6690 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4144,(R Z7625 u44 44),(R u15 Z315 15)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5004 u76 76),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u102 Z2382 102),Z6058,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3258 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4458,Z7740,(R (R Z589 u4 4) u44 44)⟩,⟨(R Z1628 u24 24),Z5155,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2672 u20 20),(R Z6218 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3489,(R (R Z7115 u92 92) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z744 79),Z4684,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1906 102),Z5438,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2930 49),(R (R Z6482 u92 92) u116 116),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3704,(R Z7216 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,(R Z7397 u83 83),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),Z4881,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2224,Z5763,Z2224,Z2224⟩,⟨Z3194,(R Z6889 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4262 u86 86),(R Z7651 u92 92),(R (R Z374 u4 4) u24 24)⟩,⟨Z1469,(R Z5034 u76 76),Z1469,Z1469⟩,⟨(R u49 Z2520 49),Z6096,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3291 127),(R Z7004 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4502,Z7765,(R u79 Z659 79)⟩,⟨(R Z1733 u38 38),(R Z5316 u86 86),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6256 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3538,(R Z7134 u116 116),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z761 15),(R Z4739 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5506,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2988 u26 26),Z6540,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3762,(R (R Z7236 u82 82) u92 92),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R Z7263 u82 82),(R u1 Z8 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4784 u86 86),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5629,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z3050 127),Z6596,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4050 u76 76),Z7444,(R u65 Z226 65)⟩,⟨(R Z1259 u26 26),(R Z4919 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2303,Z5831,Z2303,Z2303⟩,⟨Z3219,(R Z6916 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z450 65),(R Z4312 u86 86),(R (R Z7686 u92 92) u116 116),(R u65 Z450 65)⟩,⟨Z1509,(R Z5087 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2542 49),(R Z6150 u44 44),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3376,(R (R Z7041 u82 82) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z707,(R Z4562 u106 106),Z7814,Z707⟩,⟨Z1810,(R Z5363 u86 86),Z1810,Z1810⟩,⟨(R u63 Z2814 63),Z6312,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,(R Z7167 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R (R Z7290 u82 82) u116 116),(R u65 Z30 65)⟩,⟨Z1038,Z4808,Z1038,Z1038⟩,⟨Z2125,Z5669,Z2125,Z2125⟩,⟨(R Z3096 u44 44),(R Z6662 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4104 u76 76),Z7488,(R Z273 u38 38)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z4979 u76 76),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2347,Z6030,Z2347,Z2347⟩,⟨(R u63 Z3241 63),Z6944,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4360,(R Z7725 u44 44),(R u15 Z531 15)⟩,⟨(R Z1550 u86 86),Z5136,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2598 49),(R Z6190 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R Z7067 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z723,Z4648,(R Z7848 u44 44),Z723⟩,⟨Z1871,(R (R Z5400 u86 86) u106 106),Z1871,Z1871⟩,⟨Z2870,(R Z6440 u116 116),Z2870,Z2870⟩,⟨Z3645,(R (R Z7187 u82 82) u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R (R Z7357 u44 44) u83 83),(R u65 Z70 65)⟩,⟨Z1093,Z4856,Z1093,Z1093⟩,⟨Z2156,Z5729,Z2156,Z2156⟩,⟨(R u63 Z3140 63),Z6698,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4160,(R Z7631 u116 116),(R u79 Z328 79)⟩,⟨Z1400,(R Z5011 u76 76),Z1400,Z1400⟩,⟨(R (R Z2397 u106 106) u112 112),Z6068,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3263 127),(R Z6987 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4468,(R Z7745 u116 116),(R u15 Z621 15)⟩,⟨(R u88 Z1646 88),Z5167,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2707 49),(R Z6226 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3496,Z7119,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z748 79),Z4704,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1956 102),Z5451,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2946 113),Z6496,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3719,(R Z7223 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4008,Z7422,(R u84 (R u68 Z183 68) 84)⟩,⟨Z1171,(R Z4887 u106 106),Z1171,Z1171⟩,⟨Z2236,(R Z5769 u106 106),Z2236,Z2236⟩,⟨Z3198,(R Z6896 u44 44),Z3198,Z3198⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4270 u86 86),(R Z7658 u92 92),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1479,(R (R Z5040 u76 76) u106 106),Z1479,Z1479⟩,⟨(R u113 Z2525 113),(R Z6104 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R Z7013 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z682,Z4510,Z7770,Z682⟩,⟨(R u102 Z1750 102),(R Z5322 u86 86),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2771,(R Z6264 u83 83),Z2771,Z2771⟩,⟨Z3555,(R Z7140 u44 44),Z3555,Z3555⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z4744 u76 76) u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1978 40),(R Z5591 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2992,(R Z6552 u44 44),Z2992,Z2992⟩,⟨Z3767,(R Z7244 u82 82),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3842,(R Z7270 u82 82),(R u1 Z18 1)⟩,⟨Z934,(R Z4789 u86 86),Z934,Z934⟩,⟨(R u40 Z2049 40),(R Z5636 u106 106),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3061 127),(R Z6610 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4062 u76 76),(R Z7456 u44 44),(R u65 Z237 65)⟩,⟨(R u90 Z1265 90),(R (R Z4940 u76 76) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2318 u47 47),(R Z5840 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3223,(R Z6923 u83 83),Z3223,Z3223⟩⟩,⟨⟨Z472,Z4326,Z7695,Z472⟩,⟨Z1516,Z5101,Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R Z6158 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3393,(R Z7045 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z711,Z4580,(R Z7833 u44 44),Z711⟩,⟨Z1815,(R Z5371 u86 86),Z1815,Z1815⟩,⟨(R u63 Z2826 63),Z6336,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3617,Z7172,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z35,Z3876,(R (R Z7295 u83 83) u92 92),Z35⟩,⟨Z1065,Z4827,Z1065,Z1065⟩,⟨(R Z2133 u106 106),(R Z5690 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3118 u116 116),Z6672,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4118 u76 76),Z7586,(R u102 Z288 102)⟩,⟨Z1343,(R Z4988 u76 76),Z1343,Z1343⟩,⟨(R u48 Z2352 48),(R Z6038 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3250 127),(R Z6966 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4422,(R Z7730 u116 116),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5141 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6198 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,Z7097,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z731 15),(R Z4656 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),(R Z5409 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u88 Z2889 88),(R Z6452 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3663,(R Z7192 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3976 u76 76),(R Z7361 u83 83),(R u1 Z102 1)⟩,⟨(R Z1098 u24 24),(R Z4861 u106 106),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5736 u106 106),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u127 Z3154 127),(R Z6706 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4170,(R Z7641 u92 92),(R u79 Z340 79)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5016 u76 76),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6080,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6991,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4482,Z7755,(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5176 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),(R Z6234 u83 83),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,(R Z7125 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z752 79),Z4726,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1960 102),(R Z5466 u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2955 113),(R Z6522 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3735,(R (R Z7227 u82 82) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4022 u106 106),(R Z7426 u92 92),(R u1 Z195 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4901,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2241,Z5776,Z2241,Z2241⟩,⟨Z3203,(R (R Z6901 u82 82) u83 83),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z414 1),(R Z4284 u86 86),(R Z7665 u92 92),(R u1 Z414 1)⟩,⟨Z1483,(R Z5048 u76 76),Z1483,Z1483⟩,⟨(R u113 Z2529 113),Z6112,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z7027 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z691,Z4515,(R (R Z7788 u44 44) u116 116),Z691⟩,⟨Z1782,(R Z5341 u86 86),Z1782,Z1782⟩,⟨(R Z2777 u38 38),(R (R Z6276 u44 44) u83 83),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3561,(R Z7147 u44 44),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z786 79),(R Z4749 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2015,Z5598,Z2015,Z2015⟩,⟨(R u90 Z3004 90),(R Z6560 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3774,(R Z7248 u82 82),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3849,(R (R Z7280 u82 82) u116 116),(R u65 Z22 65)⟩,⟨(R Z939 u20 20),(R Z4796 u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2084,Z5651,Z2084,Z2084⟩,⟨Z3071,(R Z6620 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z247,(R Z4074 u76 76),(R Z7479 u44 44),Z247⟩,⟨Z1280,(R (R Z4946 u76 76) u86 86),Z1280,Z1280⟩,⟨Z2328,(R Z5846 u106 106),Z2328,Z2328⟩,⟨Z3227,Z6933,Z3227,Z3227⟩⟩,⟨⟨(R Z484 u26 26),(R Z4342 u106 106),Z7703,(R Z484 u26 26)⟩,⟨Z1530,(R Z5120 u106 106),Z1530,Z1530⟩,⟨(R u49 Z2550 49),Z6168,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,(R (R Z7050 u82 82) u116 116),Z3412,Z3412⟩⟩,⟨⟨Z715,Z4628,Z7839,Z715⟩,⟨Z1821,(R Z5379 u86 86),Z1821,Z1821⟩,⟨(R u127 Z2846 127),Z6346,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3632,(R (R Z7177 u82 82) u83 83),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R (R Z7333 u83 83) u92 92),(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),Z4839,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2142,Z5709,Z2142,Z2142⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z6682 u44 44),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z305 15),Z4130,Z7596,(R u15 Z305 15)⟩,⟨Z1356,(R Z4997 u76 76),Z1356,Z1356⟩,⟨(R u48 Z2360 48),Z6050,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3254 127),(R Z6971 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z577,Z4440,(R Z7736 u44 44),Z577⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5149,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2668,(R Z6210 u82 82),Z2668,Z2668⟩,⟨Z3464,(R Z7110 u92 92),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z738 15),(R Z4668 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1899 102),(R Z5416 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2920 49),(R (R Z6474 u44 44) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3691,(R (R Z7199 u82 82) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3988 u86 86),(R Z7387 u83 83),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1141,Z4867,Z1141,Z1141⟩,⟨Z2217,Z5751,Z2217,Z2217⟩,⟨(R u127 Z3165 127),(R Z6884 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4184,(R (R Z7647 u44 44) u92 92),(R u79 Z346 79)⟩,⟨Z1456,(R (R Z5029 u76 76) u106 106),Z1456,Z1456⟩,⟨(R u49 Z2511 49),Z6088,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),Z6997,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4490,(R (R Z7760 u44 44) u116 116),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5190,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z6246 u83 83) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3527,Z7129,Z3527,Z3527⟩⟩,⟨⟨(R u79 Z757 79),(R Z4733 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1970 102),(R Z5489 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2968,Z6532,Z2968,Z2968⟩,⟨Z3758,(R (R Z7232 u82 82) u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4030,(R Z7433 u92 92),(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4908 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5788,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3211,(R Z6906 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z426 1),(R Z4292 u86 86),(R Z7677 u92 92),(R u1 Z426 1)⟩,⟨Z1496,(R Z5075 u86 86),Z1496,Z1496⟩,⟨(R u113 Z2533 113),Z6128,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R Z7031 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z695,(R Z4528 u106 106),Z7796,Z695⟩,⟨Z1789,(R Z5350 u86 86),Z1789,Z1789⟩,⟨(R u102 Z2782 102),(R Z6286 u83 83),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3579,Z7159,Z3579,Z3579⟩⟩,⟨⟨Z811,Z4756,Z811,Z811⟩,⟨(R Z2025 u104 104),Z5606,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3018,Z6568,Z3018,Z3018⟩,⟨Z3799,(R Z7253 u82 82),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3814,(R (R Z7260 u44 44) u82 82),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4763,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2036 40),Z5615,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u63 Z3037 63),Z6588,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z218,Z4044,Z7440,Z218⟩,⟨Z1247,(R (R Z4914 u76 76) u106 106),Z1247,Z1247⟩,⟨Z2300,(R Z5822 u106 106),Z2300,Z2300⟩,⟨Z3216,(R Z6913 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z446 65),(R Z4306 u86 86),(R (R Z7682 u92 92) u116 116),(R u65 Z446 65)⟩,⟨Z1503,(R Z5083 u86 86),Z1503,Z1503⟩,⟨(R u113 Z2538 113),Z6140,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3366,Z7036,Z3366,Z3366⟩⟩,⟨⟨Z704,Z4550,(R (R Z7809 u44 44) u116 116),Z704⟩,⟨Z1800,(R Z5360 u86 86),Z1800,Z1800⟩,⟨(R u102 Z2796 102),Z6306,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3593,(R (R Z7164 u44 44) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R (R Z7287 u82 82) u116 116),(R u65 Z27 65)⟩,⟨Z1025,Z4803,Z1025,Z1025⟩,⟨Z2109,Z5660,Z2109,Z2109⟩,⟨(R Z3092 u44 44),(R Z6656 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4096 u76 76) u106 106),Z7485,(R Z270 u38 38)⟩,⟨(R u90 Z1333 90),(R Z4956 u76 76),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2343,Z5872,Z2343,Z2343⟩,⟨(R u63 Z3234 63),(R Z6941 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4357,Z7722,(R u15 Z518 15)⟩,⟨(R u90 Z1539 90),Z5130,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6182 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3434,(R Z7058 u83 83),Z3434,Z3434⟩⟩,⟨⟨Z720,Z4642,(R Z7845 u44 44),Z720⟩,⟨(R u68 Z1853 68),(R Z5395 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2855,Z6434,Z2855,Z2855⟩,⟨Z3641,(R (R Z7184 u82 82) u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3886,(R Z7351 u83 83),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1084,Z4851,Z1084,Z1084⟩,⟨Z2153,Z5715,Z2153,Z2153⟩,⟨(R u63 Z3136 63),(R Z6692 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4146,(R Z7626 u44 44),(R u15 Z317 15)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5005 u76 76) u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u102 Z2383 102),Z6062,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3259 127),(R Z6980 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4460,Z7742,(R (R Z590 u4 4) u44 44)⟩,⟨Z1629,Z5156,Z1629,Z1629⟩,⟨(R Z2673 u20 20),(R Z6220 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3491,(R Z7116 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z745 79),Z4692,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1913,Z5440,Z1913,Z1913⟩,⟨(R u49 Z2932 49),(R Z6486 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3710,(R Z7217 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4002,(R Z7411 u92 92),(R u84 (R u68 Z173 68) 84)⟩,⟨(R u88 Z1158 88),Z4882,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2229,Z5765,Z2229,Z2229⟩,⟨Z3195,Z6890,Z3195,Z3195⟩⟩,⟨⟨(R u68 Z380 68),(R Z4263 u86 86),(R (R Z7655 u44 44) u92 92),(R u68 Z380 68)⟩,⟨Z1470,(R Z5035 u76 76),Z1470,Z1470⟩,⟨(R u49 Z2521 49),Z6098,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3292 127),(R Z7006 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4504,(R Z7766 u116 116),(R u79 Z660 79)⟩,⟨(R Z1735 u38 38),(R Z5317 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2750,(R Z6258 u83 83),Z2750,Z2750⟩,⟨Z3540,Z7135,Z3540,Z3540⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4740 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 Z1975 102),Z5507,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2989 u26 26),Z6546,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3763,(R (R Z7237 u82 82) u92 92),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R Z7264 u82 82),(R u1 Z9 1)⟩,⟨(R Z887 u20 20),(R Z4786 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z2040 40),Z5630,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3051 127),Z6597,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4052 u76 76),(R Z7448 u44 44),(R u65 Z227 65)⟩,⟨(R Z1260 u26 26),(R Z4920 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2312,Z5835,Z2312,Z2312⟩,⟨Z3220,(R Z6917 u83 83),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z452 65),Z4318,Z7688,(R u65 Z452 65)⟩,⟨Z1510,Z5089,Z1510,Z1510⟩,⟨(R u49 Z2543 49),(R Z6152 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R Z7042 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z708,Z4570,(R Z7815 u116 116),Z708⟩,⟨Z1812,(R Z5365 u86 86),Z1812,Z1812⟩,⟨(R u63 Z2815 63),Z6328,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,Z7169,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R (R Z7291 u82 82) u116 116),(R u65 Z31 65)⟩,⟨Z1046,Z4810,Z1046,Z1046⟩,⟨Z2128,Z5670,Z2128,Z2128⟩,⟨(R Z3097 u44 44),(R Z6664 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4112 u76 76),(R (R Z7573 u44 44) u92 92),(R u102 Z277 102)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4981 u76 76),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2348,Z6032,Z2348,Z2348⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6945,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4362,(R Z7726 u44 44),(R u79 Z550 79)⟩,⟨Z1553,Z5137,Z1553,Z1553⟩,⟨(R u49 Z2606 49),(R Z6192 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3454,Z7071,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z726 15),(R Z4652 u106 106),(R Z7849 u116 116),(R u15 Z726 15)⟩,⟨Z1885,(R (R Z5402 u86 86) u106 106),Z1885,Z1885⟩,⟨(R u40 Z2871 40),Z6444,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3649,(R Z7189 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3955,(R Z7358 u83 83),Z88⟩,⟨Z1094,Z4857,Z1094,Z1094⟩,⟨(R Z2157 u44 44),Z5730,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3151 127),Z6700,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4162 u106 106),Z7632,(R u79 Z331 79)⟩,⟨Z1401,(R Z5013 u76 76),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6070,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,Z6988,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),Z4470,Z7746,(R u15 Z622 15)⟩,⟨(R u88 Z1647 88),Z5169,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2712 49),(R Z6228 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3498,Z7120,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z749 79),Z4706,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1957 102),Z5454,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2947 113),Z6512,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3722,(R (R Z7224 u82 82) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4012,(R Z7423 u92 92),(R u84 (R u68 Z186 68) 84)⟩,⟨(R Z1181 u83 83),(R Z4888 u106 106),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2237,(R Z5771 u106 106),Z2237,Z2237⟩,⟨Z3199,Z6897,Z3199,Z3199⟩⟩,⟨⟨(R u88 Z393 88),(R Z4274 u86 86),(R Z7659 u92 92),(R u88 Z393 88)⟩,⟨Z1480,(R (R Z5041 u76 76) u106 106),Z1480,Z1480⟩,⟨(R u113 Z2526 113),(R Z6106 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),(R Z7022 u44 44),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z688,Z4512,Z7775,Z688⟩,⟨(R u102 Z1751 102),(R Z5324 u86 86),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2774 u38 38),(R Z6270 u83 83),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3557,Z7141,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z766 15),(R Z4745 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1980 40),Z5595,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u90 Z2995 90),Z6554,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3769,(R (R Z7245 u82 82) u116 116),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3845,(R Z7271 u82 82),(R u65 Z19 65)⟩,⟨Z935,(R Z4791 u86 86),Z935,Z935⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5637 u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z3062 127),(R Z6612 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4064 u76 76),(R Z7458 u116 116),(R u65 Z238 65)⟩,⟨(R u90 Z1267 90),(R (R Z4941 u76 76) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2319 u47 47),(R Z5842 u106 106),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3224,(R (R Z6927 u44 44) u83 83),Z3224,Z3224⟩⟩,⟨⟨Z474,Z4330,Z7696,Z474⟩,⟨Z1520,Z5115,Z1520,Z1520⟩,⟨(R u49 Z2547 49),(R Z6160 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,(R Z7047 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z712,(R Z4621 u106 106),(R Z7835 u44 44),Z712⟩,⟨Z1817,(R Z5372 u86 86),Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R Z6338 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3618,(R (R Z7173 u82 82) u83 83),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R Z7296 u83 83),(R u1 Z40 1)⟩,⟨(R Z1070 u86 86),Z4835,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2134 u106 106),(R Z5692 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6674 u44 44),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4120 u76 76),Z7593,(R u102 Z291 102)⟩,⟨Z1344,(R Z4991 u76 76),Z1344,Z1344⟩,⟨Z2354,(R Z6040 u83 83),Z2354,Z2354⟩,⟨(R u127 Z3251 127),(R Z6968 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4424,(R Z7731 u116 116),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5145,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6200 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z7107 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z732 15),(R Z4662 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1894 u38 38),(R Z5410 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u88 Z2900 88),(R Z6454 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3665,(R Z7193 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3978,(R Z7366 u83 83),(R u1 Z103 1)⟩,⟨(R Z1100 u24 24),Z4863,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z5737 u106 106),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u127 Z3162 127),(R Z6708 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4172,(R Z7642 u92 92),(R u79 Z341 79)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5018 u76 76),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z6082 u44 44),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u63 Z3268 63),Z6992,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4484,(R Z7756 u116 116),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5177 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6236 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3506,Z7126,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z753 79),Z4728,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1967 102),Z5471,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2956 113),(R Z6524 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3739,(R (R Z7228 u82 82) u92 92),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4024 u106 106),(R (R Z7429 u44 44) u92 92),(R u1 Z199 1)⟩,⟨(R u88 Z1217 88),Z4902,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2276,Z5781,Z2276,Z2276⟩,⟨Z3208,(R Z6902 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4286 u86 86) u106 106),(R (R Z7673 u44 44) u92 92),(R u1 Z415 1)⟩,⟨Z1491,(R Z5050 u76 76),Z1491,Z1491⟩,⟨(R u113 Z2530 113),Z6118,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R (R Z7028 u44 44) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z692,Z4522,(R Z7789 u44 44),Z692⟩,⟨Z1783,(R Z5342 u86 86),Z1783,Z1783⟩,⟨(R Z2778 u38 38),(R Z6278 u83 83),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3572,(R Z7149 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z787 79),(R Z4750 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2016,Z5600,Z2016,Z2016⟩,⟨(R u90 Z3006 90),Z6562,(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3793,(R Z7249 u82 82),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R (R Z7283 u44 44) u82 82),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R Z4797 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2093,Z5653,Z2093,Z2093⟩,⟨Z3073,Z6624,Z3073,Z3073⟩⟩,⟨⟨Z259,(R Z4076 u76 76),(R (R Z7480 u44 44) u116 116),Z259⟩,⟨Z1287,(R (R Z4949 u76 76) u86 86),Z1287,Z1287⟩,⟨Z2329,(R Z5850 u106 106),Z2329,Z2329⟩,⟨Z3228,(R Z6934 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R u90 Z491 90),(R Z4344 u106 106),Z7704,(R u90 Z491 90)⟩,⟨(R u90 Z1532 90),Z5124,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2551 49),(R (R Z6170 u82 82) u83 83),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,(R Z7051 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z716,Z4632,(R Z7840 u116 116),Z716⟩,⟨(R u40 Z1824 40),(R Z5380 u86 86),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2847 127),Z6348,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3633,(R (R Z7178 u82 82) u83 83),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R (R (R Z7338 u44 44) u83 83) u92 92),(R u1 Z44 1)⟩,⟨Z1075,(R Z4842 u106 106),Z1075,Z1075⟩,⟨Z2143,(R Z5710 u106 106),Z2143,Z2143⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6684 u44 44),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z4132,Z7604,(R u15 Z308 15)⟩,⟨Z1361,(R Z4999 u76 76),Z1361,Z1361⟩,⟨(R u48 Z2361 48),Z6052,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3255 127),(R Z6972 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4444 u106 106),Z7737,(R Z586 u4 4)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5150 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2669 u20 20),(R Z6212 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3465,(R Z7112 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4670 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u102 Z1900 102),Z5431,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2921 49),(R (R Z6476 u44 44) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3697,(R Z7200 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3990,(R (R Z7388 u44 44) u83 83),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1142,(R Z4876 u106 106),Z1142,Z1142⟩,⟨Z2218,Z5752,Z2218,Z2218⟩,⟨(R u127 Z3166 127),(R Z6885 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z349,Z4186,(R Z7648 u92 92),Z349⟩,⟨Z1464,(R Z5030 u76 76),Z1464,Z1464⟩,⟨(R u49 Z2514 49),(R Z6090 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6998 u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4492,(R Z7761 u44 44),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5191,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6250 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3528,Z7131,Z3528,Z3528⟩⟩,⟨⟨Z758,(R (R Z4735 u76 76) u86 86),Z758,Z758⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5491 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2977,Z6534,Z2977,Z2977⟩,⟨Z3759,(R (R (R Z7233 u44 44) u82 82) u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4032,Z7434,(R u1 Z207 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4909 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5817 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3212,(R Z6907 u82 82),Z3212,Z3212⟩⟩,⟨⟨(R u65 Z434 65),(R Z4294 u86 86),(R (R Z7678 u44 44) u92 92),(R u65 Z434 65)⟩,⟨Z1497,(R Z5077 u86 86),Z1497,Z1497⟩,⟨(R u113 Z2534 113),Z6130,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,Z7032,Z3326,Z3326⟩⟩,⟨⟨Z696,Z4534,(R Z7803 u44 44),Z696⟩,⟨Z1796,(R Z5351 u86 86),Z1796,Z1796⟩,⟨(R u102 Z2787 102),(R Z6288 u83 83),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3585,(R Z7160 u116 116),Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4757,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2027 u104 104),Z5607,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3023 63),Z6580,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3800,(R (R Z7254 u82 82) u116 116),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R Z7261 u82 82),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4765,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2037 40),(R Z5625 u106 106),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3045 127),(R Z6590 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4046,(R Z7441 u116 116),(R u65 Z221 65)⟩,⟨(R Z1256 u26 26),(R Z4916 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2301,Z5825,Z2301,Z2301⟩,⟨Z3217,(R (R Z6914 u82 82) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z447 65),(R Z4308 u86 86),(R Z7684 u92 92),(R u65 Z447 65)⟩,⟨Z1504,(R Z5085 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2540 113),Z6146,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3372,(R (R Z7037 u82 82) u83 83),Z3372,Z3372⟩⟩,⟨⟨Z705,Z4558,(R Z7811 u44 44),Z705⟩,⟨Z1801,(R Z5361 u86 86),Z1801,Z1801⟩,⟨(R Z2801 u86 86),Z6308,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3594,(R Z7165 u44 44),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7288 u82 82),(R u65 Z28 65)⟩,⟨Z1027,Z4805,Z1027,Z1027⟩,⟨Z2121,Z5661,Z2121,Z2121⟩,⟨(R Z3094 u44 44),Z6658,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4098 u76 76),(R Z7486 u116 116),(R Z271 u38 38)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z4959 u76 76) u106 106),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2344,Z5882,Z2344,Z2344⟩,⟨(R u63 Z3237 63),Z6942,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4358,(R Z7723 u44 44),(R u15 Z519 15)⟩,⟨Z1542,(R Z5131 u106 106),Z1542,Z1542⟩,⟨Z2594,(R Z6184 u82 82),Z2594,Z2594⟩,⟨Z3437,(R Z7062 u83 83),Z3437,Z3437⟩⟩,⟨⟨Z721,Z4644,(R (R Z7846 u44 44) u116 116),Z721⟩,⟨(R u68 Z1859 68),(R Z5396 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2859,Z6436,Z2859,Z2859⟩,⟨Z3642,(R (R (R Z7185 u82 82) u83 83) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,(R Z7353 u83 83),(R u65 Z66 65)⟩,⟨Z1085,(R Z4852 u106 106),Z1085,Z1085⟩,⟨Z2154,Z5716,Z2154,Z2154⟩,⟨(R u63 Z3137 63),Z6694,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4152,Z7629,(R u15 Z318 15)⟩,⟨(R Z1390 u92 92),(R Z5007 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2384,Z6064,Z2384,Z2384⟩,⟨(R u127 Z3260 127),(R Z6981 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4462,(R Z7743 u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1630 u24 24),(R Z5165 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,(R (R Z6222 u82 82) u116 116),Z2700,Z2700⟩,⟨Z3493,(R Z7117 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z746 79),Z4698,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,Z5442,Z1923,Z1923⟩,⟨(R u113 Z2940 113),(R Z6488 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3716,(R Z7221 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4004,Z7412,(R u84 (R u68 Z177 68) 84)⟩,⟨(R u88 Z1159 88),(R Z4884 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2230,Z5766,Z2230,Z2230⟩,⟨Z3196,Z6891,Z3196,Z3196⟩⟩,⟨⟨(R u88 Z382 88),(R Z4264 u86 86),(R Z7656 u92 92),(R u88 Z382 88)⟩,⟨Z1471,(R (R Z5037 u76 76) u106 106),Z1471,Z1471⟩,⟨(R u49 Z2522 49),Z6100,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3294 127),Z7007,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z669,Z4506,(R Z7767 u116 116),Z669⟩,⟨Z1736,(R (R Z5320 u86 86) u106 106),Z1736,Z1736⟩,⟨Z2753,(R Z6260 u83 83),Z2753,Z2753⟩,⟨Z3542,Z7136,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z763 15),(R Z4741 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5587,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2990 u26 26),Z6548,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3764,(R Z7238 u82 82),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R (R Z7267 u44 44) u82 82),(R u1 Z11 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4787 u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5632 u106 106),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u127 Z3056 127),Z6600,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4058 u76 76) u86 86),(R Z7450 u116 116),(R u65 Z232 65)⟩,⟨(R u90 Z1262 90),(R (R Z4937 u76 76) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2313,Z5836,Z2313,Z2313⟩,⟨Z3221,(R Z6921 u83 83),Z3221,Z3221⟩⟩,⟨⟨Z455,Z4320,(R Z7692 u44 44),Z455⟩,⟨Z1514,(R Z5095 u106 106),Z1514,Z1514⟩,⟨(R u49 Z2544 49),Z6154,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,(R Z7043 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z709,Z4572,(R Z7816 u116 116),Z709⟩,⟨Z1813,(R (R Z5366 u86 86) u106 106),Z1813,Z1813⟩,⟨(R u63 Z2821 63),(R Z6330 u44 44),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3615,(R Z7170 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7292 u82 82),(R u65 Z32 65)⟩,⟨Z1048,Z4811,Z1048,Z1048⟩,⟨(R Z2130 u106 106),Z5671,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3100,Z6668,Z3100,Z3100⟩⟩,⟨⟨(R u102 Z282 102),(R Z4114 u76 76),(R Z7577 u92 92),(R u102 Z282 102)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z4983 u76 76),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u48 Z2349 48),(R Z6034 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3248 127),Z6960,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4366,(R Z7727 u116 116),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5138,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2607 49),(R Z6194 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3455,(R Z7079 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z727 15),(R Z4653 u106 106),Z7851,(R u15 Z727 15)⟩,⟨Z1886,(R Z5405 u86 86),Z1886,Z1886⟩,⟨(R u40 Z2873 40),Z6446,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3651,(R (R Z7190 u82 82) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3971,(R (R Z7359 u83 83) u116 116),(R u1 Z100 1)⟩,⟨Z1095,Z4858,Z1095,Z1095⟩,⟨Z2189,(R Z5733 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3152 127),(R Z6702 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4164 u106 106),(R Z7633 u92 92),(R u79 Z334 79)⟩,⟨Z1404,(R (R Z5014 u76 76) u106 106),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6072,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6989 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4474,Z7747,(R u15 Z632 15)⟩,⟨(R Z1655 u92 92),(R Z5173 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2713 49),(R Z6230 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3500,(R Z7123 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z750 79),Z4708,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1958 102),(R Z5457 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2952 113),(R Z6514 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3724,(R Z7225 u82 82),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z4018,(R Z7424 u92 92),(R (R u68 Z189 68) u76 76)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4895,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2238,(R Z5772 u106 106),Z2238,Z2238⟩,⟨Z3200,(R Z6898 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4276 u86 86),(R (R Z7662 u44 44) u92 92),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1481,(R Z5044 u76 76),Z1481,Z1481⟩,⟨(R u113 Z2527 113),(R Z6108 u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u112 112),Z7023,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z689,Z4513,Z7786,Z689⟩,⟨(R Z1762 u106 106),(R Z5326 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2775,(R Z6272 u83 83),Z2775,Z2775⟩,⟨Z3559,Z7144,Z3559,Z3559⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4746 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1983 40),Z5596,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u90 Z2998 90),Z6556,(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3771,(R Z7246 u82 82),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R (R Z7278 u44 44) u82 82),(R u65 Z20 65)⟩,⟨Z936,(R (R Z4792 u86 86) u106 106),Z936,Z936⟩,⟨(R u40 (R Z2053 u38 38) 40),Z5644,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u127 Z3063 127),Z6616,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4070 u76 76),Z7459,(R u65 Z239 65)⟩,⟨(R u90 Z1268 90),(R (R Z4942 u76 76) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2326,(R Z5844 u106 106),Z2326,Z2326⟩,⟨Z3225,(R (R Z6929 u83 83) u116 116),Z3225,Z3225⟩⟩,⟨⟨(R Z480 u26 26),Z4338,(R Z7700 u44 44),(R Z480 u26 26)⟩,⟨(R u90 Z1527 90),Z5116,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2548 49),Z6164,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,(R (R Z7048 u44 44) u82 82),Z3395,Z3395⟩⟩,⟨⟨Z713,(R Z4622 u106 106),(R Z7836 u44 44),Z713⟩,⟨Z1818,(R Z5374 u86 86),Z1818,Z1818⟩,⟨(R u127 Z2837 127),(R Z6340 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3619,(R (R Z7175 u82 82) u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R Z7305 u83 83),(R u1 Z41 1)⟩,⟨(R Z1071 u86 86),Z4836,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2135,Z5706,Z2135,Z2135⟩,⟨(R Z3120 u92 92),(R Z6676 u44 44),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4126 u86 86),(R Z7594 u116 116),(R Z294 u86 86)⟩,⟨Z1349,(R Z4992 u76 76),Z1349,Z1349⟩,⟨Z2355,Z6042,Z2355,Z2355⟩,⟨(R u127 Z3252 127),Z6969,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4426,Z7732,(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5146,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),(R Z6202 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,(R Z7108 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z733 15),(R Z4664 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1896 u38 38),(R Z5411 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6456 u92 92),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3668,(R (R Z7197 u44 44) u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3980,(R Z7368 u83 83),(R u1 Z104 1)⟩,⟨(R Z1102 u24 24),Z4865,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5746,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3163 127),Z6710,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4178,(R Z7643 u92 92),(R u79 Z343 79)⟩,⟨Z1447,(R Z5019 u76 76),Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R Z6084 u44 44),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3269 63),Z6995,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4486 u106 106),Z7758,(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5184,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6242 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,Z7127,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z754 79),Z4730,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1968 102),(R Z5481 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2958 113),Z6526,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3741,(R (R Z7229 u82 82) u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4026,(R (R Z7431 u92 92) u116 116),(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),Z4903,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2289 u106 106) u112 112),Z5786,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3209,(R Z6904 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4288 u86 86) u106 106),(R Z7674 u92 92),(R u1 Z420 1)⟩,⟨Z1494,(R Z5054 u76 76),Z1494,Z1494⟩,⟨(R u113 Z2531 113),Z6120,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3322,(R Z7029 u44 44),Z3322,Z3322⟩⟩,⟨⟨Z693,Z4524,(R Z7790 u44 44),Z693⟩,⟨Z1785,(R (R Z5345 u86 86) u106 106),Z1785,Z1785⟩,⟨(R Z2779 u38 38),(R Z6280 u83 83),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3575,Z7151,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z792 79),(R Z4752 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2019,(R Z5601 u106 106),Z2019,Z2019⟩,⟨(R u90 Z3009 90),Z6564,(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3794,(R Z7251 u82 82),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R (R (R Z7284 u44 44) u82 82) u116 116),(R u65 Z24 65)⟩,⟨(R Z941 u20 20),(R Z4798 u86 86),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2095,Z5655,Z2095,Z2095⟩,⟨Z3080,Z6625,Z3080,Z3080⟩⟩,⟨⟨Z261,(R Z4078 u76 76),(R Z7481 u44 44),Z261⟩,⟨(R u90 Z1320 90),(R (R Z4950 u76 76) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2338,(R Z5851 u106 106),Z2338,Z2338⟩,⟨Z3229,Z6935,Z3229,Z3229⟩⟩,⟨⟨(R u90 Z502 90),Z4346,(R Z7707 u44 44),(R u90 Z502 90)⟩,⟨(R u90 Z1533 90),Z5125,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2572 113),(R (R Z6172 u82 82) u83 83),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3418,(R Z7052 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z717,Z4637,(R Z7841 u116 116),Z717⟩,⟨(R u40 Z1830 40),(R Z5381 u86 86),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2849 127),Z6410,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3635,(R (R Z7179 u82 82) u83 83),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R (R Z7341 u83 83) u92 92),(R u1 Z45 1)⟩,⟨Z1081,Z4846,Z1081,Z1081⟩,⟨Z2144,Z5711,Z2144,Z2144⟩,⟨Z3124,(R Z6686 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z309 15),Z4140,(R Z7609 u116 116),(R u15 Z309 15)⟩,⟨Z1364,(R Z5001 u76 76),Z1364,Z1364⟩,⟨(R u48 Z2364 48),(R Z6054 u92 92),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3256 127),(R Z6973 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4448,(R Z7738 u116 116),(R (R Z587 u4 4) u44 44)⟩,⟨Z1606,Z5152,Z1606,Z1606⟩,⟨(R Z2670 u20 20),(R (R Z6214 u44 44) u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3467,(R (R Z7113 u44 44) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z742 79),(R Z4672 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1901 102),Z5432,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2927 49),(R Z6478 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3701,(R Z7201 u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3992,(R (R Z7390 u44 44) u83 83),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1151 u24 24),Z4878,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2219,(R Z5761 u106 106),Z2219,Z2219⟩,⟨Z3175,Z6886,Z3175,Z3175⟩⟩,⟨⟨Z353,Z4188,(R (R Z7649 u92 92) u116 116),Z353⟩,⟨Z1465,(R Z5031 u76 76),Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R Z6092 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),Z6999,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4494,(R Z7762 u44 44),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5192,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6252 u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3531,(R Z7132 u44 44),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z759 15),(R Z4736 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5492 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2979,Z6536,Z2979,Z2979⟩,⟨Z3760,(R (R Z7234 u82 82) u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4038,Z7436,(R u1 Z211 1)⟩,⟨(R u88 Z1228 88),(R Z4910 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5818 u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3213,(R Z6908 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u65 Z437 65),(R Z4296 u86 86),(R (R (R Z7679 u44 44) u92 92) u116 116),(R u65 Z437 65)⟩,⟨Z1499,(R Z5078 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2535 113),Z6132,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,Z7033,Z3327,Z3327⟩⟩,⟨⟨Z697,Z4542,Z7804,Z697⟩,⟨Z1797,(R Z5352 u86 86),Z1797,Z1797⟩,⟨Z2790,(R Z6290 u83 83),Z2790,Z2790⟩,⟨Z3587,Z7161,Z3587,Z3587⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4758,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2028 u104 104),Z5609,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3024 63),(R Z6582 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3810,(R Z7255 u82 82),Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35322 ok35322)
