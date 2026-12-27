import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s35072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 891806189405683748) (lf 57349)) (node (lf 1400995) (lf 9150287701274697891856) (lf 1400995) (lf 1400995)) (node (lf 129207314784459) (lf 8855247898978539700270) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584210991) (lf 990899676537126980) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 117660831105048) (lf 8707664936990316838954) (lf 11476885643)) (node (lf 63225878454323) (lf 927827290380009496) (lf 63225878454323) (lf 63225878454323)) (node (lf 7583932433) (lf 7896107283534492270646) (lf 7583932433) (lf 7583932433)) (node (lf 136905775554777) (lf 107756703236104) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7748434236364146507923) (lf 864786796906020910) (lf 1062970465587003448) (lf 7748434236364146507923)) (node (lf 1531963) (lf 1117004865827602456) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 9150666036628746534988) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 846753699786424332) (lf 3293443) (lf 3293443))) (node (node (lf 85837127537679366701088780) (lf 981890282822516800) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1597507) (lf 9150503880653881835548) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 1062954525352886292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473723) (lf 972858889278357524) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597575) (lf 10939293740) (lf 972880879511109668) (lf 1597575)) (node (lf 32438747488267) (lf 9150368766067990708240) (lf 32438747488267) (lf 32438747488267)) (node (lf 59928551710789) (lf 8855337970971087274030) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248952557) (lf 134154512121919) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321394720901) (lf 878301993364799516) (lf 7969876238833885413418) (lf 86321394720901)) (node (lf 8929061901273753084066) (lf 819750793317302296) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8929206034056095482002) (lf 8855355991966666555450) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 103358120001544) (lf 16846119099) (lf 16846119099))) (node (node (lf 810733704834072708) (lf 878301994975412276) (lf 1099008064067829820) (lf 810733704834072708)) (node (lf 9224227824150619963546) (lf 900805692213264412) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020317460381850) (lf 129755190755423) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490065) (lf 7231889365801174908940) (lf 3490065) (lf 3490065))) (node (node (lf 121508719763613) (lf 927853684363739212) (lf 121508719763613) (lf 121508719763613)) (node (lf 125907840344261) (lf 981880382318559276) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 129755190755364) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 7748434233061047418900) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 878304191582781456) (lf 972892974139195428) (lf 4630683653)) (node (lf 33538124898317) (lf 7896044212248988041232) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871693) (lf 8043645206227906461748) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905641320629) (lf 801717702841434120) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956871) (lf 1116982328255512604) (lf 8707746006181656166450) (lf 9731956871)) (node (lf 134702322573461) (lf 1080962874132037656) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 9150503900445091135552) (lf 65426780905495) (lf 65426780905495)) (node (lf 974959) (lf 909834881834975240) (lf 974959) (lf 974959))) (node (node (lf 31337759285257) (lf 864791194952532022) (lf 7969903275824812474438) (lf 31337759285257)) (node (lf 33538661785629) (lf 7379508363183486566428) (lf 33538661785629) (lf 33538661785629)) (node (lf 778331) (lf 129755190755336) (lf 778331) (lf 778331)) (node (lf 3178789) (lf 1062926485121597452) (lf 3178789) (lf 3178789))) (node (node (lf 516123) (lf 1080981569252753494) (lf 516123) (lf 516123)) (node (lf 118210990497927) (lf 927841584031383596) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742795) (lf 105014769418282) (lf 7315742795) (lf 7315742795)) (node (lf 3391829) (lf 7748479269057321205780) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133852274697) (lf 89620666875928) (lf 129749620293670) (lf 40133852274697)) (node (lf 16040452239) (lf 9150503874056812068880) (lf 16040452239) (lf 16040452239)) (node (lf 113813078204559) (lf 9150512901047276126260) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130775) (lf 1062930883167813640) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 112161125400620) (lf 972885277557686328) (lf 10805715085)) (node (lf 104465887019158) (lf 900825483422728216) (lf 104465887019158) (lf 104465887019158)) (node (lf 1777753) (lf 8043708267617806041160) (lf 1777753) (lf 1777753)) (node (lf 1056881) (lf 134156257165320) (lf 1056881) (lf 1056881))) (node (node (lf 10537361555) (lf 927848738104918074) (lf 1099008066215313500) (lf 10537361555)) (node (lf 516155) (lf 8855274910680699322396) (lf 516155) (lf 516155)) (node (lf 942187) (lf 1062926485121916940) (lf 942187) (lf 942187)) (node (lf 3359023) (lf 8707773006888699510796) (lf 3359023) (lf 3359023))) (node (node (lf 2214830105) (lf 918813493921251344) (lf 2214830105) (lf 2214830105)) (node (lf 48933166948361) (lf 927851479636181036) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722662957) (lf 118760074313784) (lf 62129722662957) (lf 62129722662957)) (node (lf 3342691) (lf 1098993767732101140) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 155655) (lf 3391869) (lf 134151827439652) (lf 155655)) (node (lf 10773348923200854310916) (lf 837748699420786704) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129206509461643) (lf 9150404811357684154414) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194287) (lf 134153572704324) (lf 16175194287) (lf 16175194287))) (node (node (lf 24740957921293) (lf 131948912074776) (lf 891806189405798442) (lf 24740957921293)) (node (lf 92487031301390908245950482) (lf 95660598984728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716463577138528272) (lf 9150503894947532996662) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16712114393) (lf 801734195516096520) (lf 16712114393) (lf 16712114393))) (node (node (lf 29139004497941) (lf 918829992434565166) (lf 7969876248729490063420) (lf 29139004497941)) (node (lf 94905178124558541550665770) (lf 1117005965339246616) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357895706) (lf 9150566958536455831630) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 1062926485121433612) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736230924) (lf 1116998271643877440) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 9150512887853136592924) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 12818104356) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 846758097832951828) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 702640711203520528) (lf 891820483057057828) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 7527082309176361648144) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7315497029) (lf 9150512897748741242926) (lf 7315497029) (lf 7315497029)) (node (lf 7986896947) (lf 1062968272133914712) (lf 7986896947) (lf 7986896947))) (node (node (lf 702640716170477700) (lf 878307490923020316) (lf 1098987172138631210) (lf 702640716170477700)) (node (lf 1482805) (lf 918829986595848216) (lf 1482805) (lf 1482805)) (node (lf 6241804357) (lf 9150566947541339553850) (lf 6241804357) (lf 6241804357)) (node (lf 1711438235333132348) (lf 115454224302088) (lf 1711438235333132348) (lf 1711438235333132348))) (node (node (lf 5838675991) (lf 918833290969448500) (lf 7748542345840383574084) (lf 5838675991)) (node (lf 35738222026781) (lf 981870486713892892) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869853) (lf 105013292728328) (lf 6241869853) (lf 6241869853)) (node (lf 3490073) (lf 1098971776962347020) (lf 3490073) (lf 3490073))) (node (node (lf 121508719730829) (lf 1080976071694614604) (lf 121508719730829) (lf 121508719730829)) (node (lf 8412634141899923931268) (lf 837768490630152236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040039) (lf 105015306240038) (lf 2040039) (lf 2040039)) (node (lf 3195211) (lf 846758097833099284) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 900827137522073616) (lf 134154914824228) (lf 13221666949)) (node (lf 59927477723173) (lf 7527136352371890192400) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629901) (lf 7600959377255090946100) (lf 130306960629901) (lf 130306960629901)) (node (lf 136355885498548) (lf 909804095508938760) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 13892706443) (lf 98966985670700) (lf 7969939293626715226162) (lf 13892706443)) (node (lf 1098981675319574676) (lf 900819985864507416) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311441748167) (lf 9150512907644345892928) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105591) (lf 134153572483080) (lf 2105591) (lf 2105591))) (node (node (lf 48930482233353) (lf 927841589735833654) (lf 1098999268645765190) (lf 48930482233353)) (node (lf 106115557187765) (lf 8043591149838238384156) (lf 106115557187765) (lf 106115557187765)) (node (lf 14832836769) (lf 666609717040283660) (lf 14832836769) (lf 14832836769)) (node (lf 3309861) (lf 8117414146134136815628) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614215221262) (lf 1080983770423492698) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486430125394151096454) (lf 900822184887795756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 972882534281707562) (lf 16846266603) (lf 16846266603)) (node (lf 3424599) (lf 1098981673104015380) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205143287027277830) (lf 100066497314840) (lf 134153035546662) (lf 9740205143287027277830)) (node (lf 1433745) (lf 8043744265628499492880) (lf 1433745) (lf 1433745)) (node (lf 113813011087502) (lf 8855419039062914973748) (lf 113813011087502) (lf 113813011087502)) (node (lf 16577781975) (lf 97859890610184) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570207763) (lf 117658683621420) (lf 945864778902454328) (lf 5570207763)) (node (lf 35737953558581) (lf 1080969471201902616) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882121) (lf 8855401035659521736776) (lf 66526426882121) (lf 66526426882121)) (node (lf 8657969217) (lf 666609714423037964) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627475) (lf 1080966176089964602) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 7600923335263932383260) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 105013292875796) (lf 1990885) (lf 1990885)) (node (lf 3522863) (lf 1098997065730162700) (lf 3522863) (lf 3522863))) (node (node (lf 4362346521) (lf 1080943082922508304) (lf 4362346521) (lf 4362346521)) (node (lf 14564270279) (lf 1117002666804314156) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 945860937725395004) (lf 7315497005) (lf 7315497005)) (node (lf 3375473) (lf 1098999265290321940) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 107756703383588) (lf 1106053)) (node (lf 56628540203047) (lf 927820693310373904) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058123378647646346) (lf 8043618181331607306286) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911023) (lf 134153706922054) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000833945388945089052676) (lf 85764860043292) (lf 1062942977796014122) (lf 81000833945388945089052676)) (node (lf 133602945179827) (lf 105557411594264) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438020456222074355730) (lf 7527136375461634375738) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1007707) (lf 891806189405683720) (lf 1007707) (lf 1007707))) (node (node (lf 3557007381) (lf 963865988708352046) (lf 7969885255928744820796) (lf 3557007381)) (node (lf 103916399648923) (lf 1080983764853276696) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139083) (lf 9150666042126304673878) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326217) (lf 846753699786440716) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186381) (lf 927851485340483656) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 8855419025868775440412) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 105015977410596) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 6936741465019331723284) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 107212047745040) (lf 1062957271447273508) (lf 872488965)) (node (lf 837765199679471754) (lf 8855247882485865283600) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315496973) (lf 7379517383576880857140) (lf 7315496973) (lf 7315496973)) (node (lf 16443662547) (lf 1062970465587028060) (lf 16443662547) (lf 16443662547))) (node (node (lf 918820095354028164) (lf 918841536836894748) (lf 1098999266766716970) (lf 918820095354028164)) (node (lf 33538661834789) (lf 1116988373152940056) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241853461) (lf 7896107289032050409536) (lf 6241853461) (lf 6241853461)) (node (lf 1711438234393477180) (lf 16375021576) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 12282159239) (lf 963877534721294388) (lf 8707809066472044118084) (lf 12282159239)) (node (lf 4094124077) (lf 7379481341585722294300) (lf 4094124077) (lf 4094124077)) (node (lf 6241755165) (lf 12818251784) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 8707664920497642422284) (lf 3440925) (lf 3440925))) (node (node (lf 8117414157133615939724) (lf 963883583041880142) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47834058006599) (lf 963869282075574316) (lf 47834058006599) (lf 47834058006599)) (node (lf 2040037) (lf 108864469516326) (lf 2040037) (lf 2040037)) (node (lf 3490127) (lf 945837291111645204) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4764803079) (lf 963859940119330832) (lf 882798990016725030) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 7527172381168909221904) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062970472097464460) (lf 7600977391653600460852) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023543) (lf 81366276538376) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 100060054863916) (lf 1099008063396741170) (lf 7600842263877932630150)) (node (lf 1499191) (lf 1080963973643681816) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 8855419045659984740416) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056431) (lf 134153706717192) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252200188107210772) (lf 1080971125167358006) (lf 1098999268914200650) (lf 84628054252200188107210772)) (node (lf 864795044787683484) (lf 7527091322972686172188) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 140752254075040) (lf 105012756152332) (lf 140752254075040) (lf 140752254075040)) (node (lf 3260711) (lf 7453367388276404027404) (lf 3260711) (lf 3260711))) (node (node (lf 1564833) (lf 702640708586242064) (lf 1564833) (lf 1564833)) (node (lf 4899528773) (lf 1116994970222805036) (lf 4899528773) (lf 4899528773)) (node (lf 16040943787) (lf 882810542271004722) (lf 16040943787) (lf 16040943787)) (node (lf 3440987) (lf 8707745989688981749780) (lf 3440987) (lf 3440987)))) (node (node (node (lf 5033271307) (lf 105564055535640) (lf 1062958370958917670) (lf 5033271307)) (node (lf 1581201) (lf 85764859985944) (lf 1581201) (lf 1581201)) (node (lf 5302231113) (lf 9150422830154240180278) (lf 5302231113) (lf 5302231113)) (node (lf 2039929) (lf 108856349065224) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 136350381572140) (lf 972888576092618808) (lf 10403094675)) (node (lf 66524816023607) (lf 963880277192015896) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973286937) (lf 9150666034429723279432) (lf 5973286937) (lf 5973286937)) (node (lf 2105585) (lf 7453151215494289850380) (lf 2105585) (lf 2105585))) (node (node (lf 14698373275) (lf 900825489529700416) (lf 14698373275) (lf 14698373275)) (node (lf 11806208975238779568160) (lf 7527172387765978988572) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990887) (lf 860290892853379092) (lf 1990887) (lf 1990887)) (node (lf 3277107) (lf 81366410887188) (lf 3277107) (lf 3277107))) (node (node (lf 1319069) (lf 6641530507245635469328) (lf 1319069) (lf 1319069)) (node (lf 50033081294923) (lf 1117004865827602476) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080994218402152652) (lf 134153035833404) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3482023) (lf 103358119854116) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 120952453529636) (lf 1597573)) (node (lf 10847144907794593103878) (lf 1116971880478507024) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6241755211) (lf 7527136368864564609070) (lf 6241755211) (lf 6241755211)) (node (lf 7584211053) (lf 134153975357514) (lf 7584211053) (lf 7584211053))) (node (node (lf 81000834017453136398098436) (lf 878297595318222876) (lf 7748479281151949111338) (lf 81000834017453136398098436)) (node (lf 133603213631667) (lf 117653515894808) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089990970954113218) (lf 9150449853951027707962) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315739) (lf 97860293378056) (lf 16846315739) (lf 16846315739))) (node (node (lf 810733704834072708) (lf 1080959579020197934) (lf 1098993770416455740) (lf 810733704834072708)) (node (lf 138001260109995) (lf 810733698323677212) (lf 138001260109995) (lf 138001260109995)) (node (lf 1126020867820241098) (lf 12818571320) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260685) (lf 1062926485121449996) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638229) (lf 981894683016511560) (lf 103914654638229) (lf 103914654638229)) (node (lf 4899512325) (lf 837765192095219756) (lf 4899512325) (lf 4899512325)) (node (lf 6912794663) (lf 111063492804644) (lf 6912794663) (lf 6912794663)) (node (lf 3227973) (lf 8707628896098669903892) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 878300893047848976) (lf 134153706717220) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 7600878292670588829712) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871749) (lf 7379562419573154644020) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846315731) (lf 666609712007053320) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 981874339434151964) (lf 1062947375842525234) (lf 5301739535)) (node (lf 31339638464533) (lf 918833285130780696) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544200349672228290580) (lf 7600977398250670227520) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1056863) (lf 972880879511109640) (lf 1056863) (lf 1056863))) (node (node (lf 31337759301653) (lf 1116991674574110772) (lf 8707854102468317904964) (lf 31337759301653)) (node (lf 4362575925) (lf 9150368772665060474908) (lf 4362575925) (lf 4362575925)) (node (lf 14832853149) (lf 111063492804616) (lf 14832853149) (lf 14832853149)) (node (lf 3359007) (lf 909804095509299212) (lf 3359007) (lf 3359007))) (node (node (lf 270351) (lf 1080977173353726030) (lf 270351) (lf 270351)) (node (lf 118211393167559) (lf 837769590141796396) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974473) (lf 120959097602086) (lf 1974473) (lf 1974473)) (node (lf 3342673) (lf 134150351159316) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355835527) (lf 1080953530431176720) (lf 103358120001574) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 8855337954478412857360) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302214727) (lf 9150503893848021368884) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 882786895388639240) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 105564055535660) (lf 134153035546680) (lf 1140957193)) (node (lf 65424633159703) (lf 918836583665713176) (lf 65424633159703) (lf 65424633159703)) (node (lf 972895731106496662) (lf 8043699260418551283784) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1958079) (lf 134154512121864) (lf 1958079) (lf 1958079))) (node (node (lf 1946378251) (lf 900827140340645946) (lf 1098999269451071570) (lf 1946378251)) (node (lf 103916332548252) (lf 7379535384781250838556) (lf 103916332548252) (lf 103916332548252)) (node (lf 876645) (lf 945860934504169484) (lf 876645) (lf 876645)) (node (lf 3244331) (lf 8707745985290935238668) (lf 3244331) (lf 3244331))) (node (node (lf 1237135) (lf 819734300642705424) (lf 1237135) (lf 1237135)) (node (lf 4899528713) (lf 963875879145439276) (lf 4899528713) (lf 4899528713)) (node (lf 9224444023324234301610) (lf 134153237839922) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3318163) (lf 7748542319452104507412) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476770955) (lf 112163272884248) (lf 134156257165350) (lf 11476770955)) (node (lf 131954281660560) (lf 837755296490422296) (lf 131954281660560) (lf 131954281660560)) (node (lf 5302198289) (lf 7896071254737473241142) (lf 5302198289) (lf 5302198289)) (node (lf 1693419988264353848) (lf 129749620129800) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 14161207443) (lf 819750800632234030) (lf 1062964968028782648) (lf 14161207443)) (node (lf 66524279119897) (lf 927853678659469336) (lf 66524279119897) (lf 66524279119897)) (node (lf 16711885015) (lf 9150512914241415659596) (lf 16711885015) (lf 16711885015)) (node (lf 3195139) (lf 1098959682334261260) (lf 3195139) (lf 3195139))) (node (node (lf 51129237020685) (lf 927847087293972544) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705568800) (lf 9150485866255372320796) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925315) (lf 945860935041040404) (lf 1925315) (lf 1925315)) (node (lf 3277113) (lf 882786895388770324) (lf 3277113) (lf 3277113))) (node (node (lf 303139) (lf 7526974222785304559632) (lf 303139) (lf 303139)) (node (lf 99740291233316286277107722) (lf 1080981565829988396) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1957999) (lf 945863680263340100) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 16374874148) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 909820588183601188) (lf 90117)) (node (lf 1466531) (lf 783705503087034384) (lf 1466531) (lf 1466531)) (node (lf 120410282221707) (lf 9150395804158429397038) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449731119) (lf 1062957277017636932) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 119859854393368) (lf 1098976177022189610) (lf 13624369291)) (node (lf 32439284424723) (lf 963856087935844376) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583899665) (lf 8855337975369133785142) (lf 7583899665) (lf 7583899665)) (node (lf 16712130777) (lf 108856349081608) (lf 16712130777) (lf 16712130777))) (node (node (lf 1220629) (lf 878307492130979886) (lf 134155183292472) (lf 1220629)) (node (lf 33539064487979) (lf 963883575726948376) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278219) (lf 8043744299713359953998) (lf 51133398278219) (lf 51133398278219)) (node (lf 3318163) (lf 882782497342259212) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280084) (lf 981891934036115520) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 7896134290838605381660) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1062930883168428052) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 1062930883167944724) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 89619861536784) (lf 990895278289027108) (lf 1204363)) (node (lf 90068884532267570048622626) (lf 6715425569931664982032) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 42336231399437) (lf 9150485876150976970798) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974509) (lf 134154513014866) (lf 1974509) (lf 1974509))) (node (node (lf 112709673787525) (lf 837759151358033948) (lf 8707746001783609655338) (lf 112709673787525)) (node (lf 8929043885775664726162) (lf 837765192095219736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6241853523) (lf 9150503897146556252218) (lf 6241853523) (lf 6241853523)) (node (lf 1130536563082215610) (lf 107756703383560) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 98966516703364) (lf 837768497676632116) (lf 7969885260326791331908) (lf 98966516703364)) (node (lf 9224227823600260169882) (lf 918820090991181852) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 16376127583) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 7305676342096147333132) (lf 3277077) (lf 3277077))) (node (node (lf 103914386137229) (lf 927853686511222860) (lf 103914386137229) (lf 103914386137229)) (node (lf 112713432342661) (lf 1080959575597105196) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 16376127524) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 7969795161945964691476) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 864780748316999696) (lf 134154512121892) (lf 4630814725)) (node (lf 59927477723179) (lf 8855274904083629555728) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306960629957) (lf 8855301945472603127860) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905641205941) (lf 76969572139016) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11745239183) (lf 1116999920441557020) (lf 1098986073163857970) (lf 11745239183)) (node (lf 134702859460757) (lf 1116991671687872536) (lf 134702859460757) (lf 134702859460757)) (node (lf 103366625961301253300994070) (lf 7896134310629814681664) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 974943) (lf 945863679390810120) (lf 974943) (lf 974943))) (node (node (lf 48929945329673) (lf 878307492667850806) (lf 1098989373040967750) (lf 48929945329673)) (node (lf 4094074925) (lf 7527082315773431414812) (lf 4094074925) (lf 4094074925)) (node (lf 778327) (lf 129749620613128) (lf 778327) (lf 778327)) (node (lf 3195173) (lf 134149814288396) (lf 3195173) (lf 3195173))) (node (node (lf 778267) (lf 1080981571400237142) (lf 778267) (lf 778267)) (node (lf 127008023109831) (lf 1080963973643681836) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 882810541734133802) (lf 7315742763) (lf 7315742763)) (node (lf 3424597) (lf 7969840197942238478356) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9739988966106397196292) (lf 107212852920344) (lf 882808885621522470) (lf 9739988966106397196292)) (node (lf 131403384971407) (lf 7896134284241535614992) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717199) (lf 8043744285419708792884) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130743) (lf 134150350864392) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662170764) (lf 112163272884268) (lf 990899676335603768) (lf 87970662170764)) (node (lf 135252682399922) (lf 918839882200645656) (lf 135252682399922) (lf 135252682399922)) (node (lf 5973401673) (lf 8855365006862502707272) (lf 5973401673) (lf 5973401673)) (node (lf 1056833) (lf 666609713080860684) (lf 1056833) (lf 1056833))) (node (node (lf 10537361547) (lf 963877535123947578) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 9150422815860589019164) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 134153237528588) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408175) (lf 1098989369148653580) (lf 3408175) (lf 3408175))) (node (node (lf 2214830097) (lf 927820693310210064) (lf 2214830097) (lf 2214830097)) (node (lf 5973286921) (lf 963880277192015916) (lf 5973286921) (lf 5973286921)) (node (lf 7584194637) (lf 129755190755384) (lf 7584194637) (lf 7584194637)) (node (lf 3244397) (lf 8117540251321749930004) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 548871) (lf 3416479) (lf 97860293378084) (lf 548871)) (node (lf 10773348927598900822020) (lf 864770297587662864) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8634058124478226456770) (lf 7084387489496965791790) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943823) (lf 909835989198389318) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 131954482479128) (lf 909820588183715882) (lf 42333143965709)) (node (lf 92487031319405306755432466) (lf 98959536521240) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1513271052548505616) (lf 9150512902146787754038) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 17249018073) (lf 93462246801416) (lf 17249018073) (lf 17249018073))) (node (node (lf 1946361877) (lf 918841538044854318) (lf 8707746011679214305340) (lf 1946361877)) (node (lf 94905178124558541550665754) (lf 981902372551442456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439179) (lf 9150666037728258162766) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211529) (lf 134149814124556) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 1116999922857476160) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 8043744272225569259548) (lf 1614019) (lf 1614019)) (node (lf 1941733) (lf 105014769303588) (lf 1941733) (lf 1941733)) (node (lf 3440961) (lf 882786895388786708) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 878287698908119056) (lf 909834881834975268) (lf 1597587)) (node (lf 102816082649227) (lf 7600869285471334072336) (lf 102816082649227) (lf 102816082649227)) (node (lf 5167947789) (lf 9150666020136072118318) (lf 5167947789) (lf 5167947789)) (node (lf 7718199347) (lf 1062968266563772504) (lf 7718199347) (lf 7718199347))) (node (node (lf 7526974222789667537028) (lf 900809546141335580) (lf 8707809052178392956970) (lf 7526974222789667537028)) (node (lf 33538930286643) (lf 927837185984806936) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241804309) (lf 9150666026733141884986) (lf 6241804309) (lf 6241804309)) (node (lf 1711438235333001276) (lf 118753161838600) (lf 1711438235333001276) (lf 1711438235333001276))) (node (node (lf 5838921751) (lf 918841538447507508) (lf 8117477227315245695044) (lf 5838921751)) (node (lf 4362575931) (lf 1080949679992438812) (lf 4362575931) (lf 4362575931)) (node (lf 6241869901) (lf 12818087944) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 6936777489418304241676) (lf 3522841) (lf 3522841))) (node (node (lf 6936696433977169445004) (lf 1080976073842098252) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026930679425286276) (lf 864790088797028396) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892553) (lf 12818251814) (lf 1892553) (lf 1892553)) (node (lf 3244363) (lf 882786895388934164) (lf 3244363) (lf 3244363)))) (node (node (node (lf 107762072780933) (lf 918823943845543952) (lf 134155183292452) (lf 107762072780933)) (node (lf 59926403915789) (lf 7600923328666862616592) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464516) (lf 8043681235024925491252) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1117027414004498612) (lf 972854491231649800) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11745222791) (lf 98960543219756) (lf 1098993769745367090) (lf 11745222791)) (node (lf 134152566751380) (lf 918834384642424856) (lf 134152566751380) (lf 134152566751380)) (node (lf 135804250415315) (lf 8043744292016778559552) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105583) (lf 945864778902454280) (lf 2105583) (lf 2105583))) (node (node (lf 48932092846089) (lf 927848737836482614) (lf 1099008064738918470) (lf 48932092846089)) (node (lf 106115557187741) (lf 8855247889082935050268) (lf 106115557187741) (lf 106115557187741)) (node (lf 17248788641) (lf 105012755988492) (lf 17248788641) (lf 17248788641)) (node (lf 3326245) (lf 8707709956493916209164) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 1117012567442522202) (lf 1319067) (lf 1319067)) (node (lf 8486466154191170060422) (lf 918836583665713196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 1062954526829281322) (lf 15906726091) (lf 15906726091)) (node (lf 3490135) (lf 7305793440084505690132) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205143287027277828) (lf 107214597963800) (lf 891820483057057830) (lf 9740205143287027277828)) (node (lf 1974447) (lf 8855401004873196158992) (lf 1974447) (lf 1974447)) (node (lf 130855776895118) (lf 9150566944242804670516) (lf 130855776895118) (lf 130855776895118)) (node (lf 16577781943) (lf 3758391304) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422740499) (lf 119857706909740) (lf 972886377069330488) (lf 3422740499)) (node (lf 31339772813337) (lf 1116998268757737496) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 9150548940839411433544) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249018097) (lf 6936642381429482881036) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 1080971125435793466) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 7896071240443822080028) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 860280997248581652) (lf 1876163) (lf 1876163)) (node (lf 3162419) (lf 8707854071681992327180) (lf 3162419) (lf 3162419))) (node (node (lf 4362346513) (lf 1116971880478343184) (lf 4362346513) (lf 4362346513)) (node (lf 14564270277) (lf 927853678659469356) (lf 14564270277) (lf 14564270277)) (node (lf 110016382146554406048989228) (lf 972882535489667132) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408241) (lf 1099008061383475220) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 108856349229092) (lf 1138821)) (node (lf 56628003266567) (lf 963849490866208784) (lf 56628003266567) (lf 56628003266567)) (node (lf 8634058124478159274122) (lf 8855274920576303972398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 972888583004946506) (lf 16040714415) (lf 16040714415))) (node (node (lf 81000834017446539126980612) (lf 89620667007004) (lf 134151827554346) (lf 81000834017446539126980612)) (node (lf 102816485367955) (lf 109955994976280) (lf 102816485367955) (lf 102816485367955)) (node (lf 133605361377491) (lf 7600923351756606799930) (lf 133605361377491) (lf 133605361377491)) (node (lf 1007675) (lf 945849385739436040) (lf 1007675) (lf 1007675))) (node (node (lf 83417800140907063963435012) (lf 963877534318641198) (lf 7969903270327254335548) (lf 83417800140907063963435012)) (node (lf 138001394393267) (lf 1117012562409111576) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733373595) (lf 9150666044325327929434) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 882782497342275596) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230797) (lf 927851487487967304) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 9150666010240467468316) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 107764957872164) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 7231889370199221420052) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 783715955024183312) (lf 134153572483108) (lf 1409359877)) (node (lf 1053944579064422562) (lf 9150395787665754980368) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458639373) (lf 8855256909476329340980) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662515) (lf 134155184103516) (lf 16443662515) (lf 16443662515))) (node (node (lf 918820095555379332) (lf 927831143905607708) (lf 1099008062859870250) (lf 918820095555379332)) (node (lf 29140480991253) (lf 819754091852234776) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973254165) (lf 8043681241621995257920) (lf 5973254165) (lf 5973254165)) (node (lf 1056891) (lf 882808885621522440) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 981883685752750132) (lf 1098993770953326660) (lf 14429642887)) (node (lf 4094124061) (lf 7527055294175667142684) (lf 4094124061) (lf 4094124061)) (node (lf 761885) (lf 105015977410568) (lf 761885) (lf 761885)) (node (lf 3473693) (lf 1098976175008923660) (lf 3473693) (lf 3473693))) (node (node (lf 8117414155484147122316) (lf 981897979403911246) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98530627489893313900199942) (lf 981883680853491756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876169) (lf 111063492804646) (lf 1876169) (lf 1876169)) (node (lf 3178833) (lf 972858889278521364) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617368583) (lf 963877532305375248) (lf 891806189405683750) (lf 2617368583)) (node (lf 1433647) (lf 7600959357463881646096) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 7896125296833490157620) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147507) (lf 765693303332175880) (lf 8121147507) (lf 8121147507))) (node (node (lf 1187857) (lf 107214597963820) (lf 882808885621522488) (lf 1187857)) (node (lf 31339772796967) (lf 1116992771199516696) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 9150666030031676768320) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056383) (lf 972888576092618760) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252200188107210760) (lf 1116992774085738550) (lf 1099008065007353930) (lf 84628054252200188107210760)) (node (lf 105565801365684) (lf 7896026204447548293148) (lf 105565801365684) (lf 105565801365684)) (node (lf 17181671584) (lf 882810539720867852) (lf 17181671584) (lf 17181671584)) (node (lf 3309863) (lf 7748515293456293724172) (lf 3309863) (lf 3309863))) (node (node (lf 1269911) (lf 79167790186512) (lf 1269911) (lf 1269911)) (node (lf 48933166964805) (lf 900825483422728236) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250187) (lf 882803389875388466) (lf 16846250187) (lf 16846250187)) (node (lf 3473755) (lf 1098986071150592020) (lf 3473755) (lf 3473755)))) (node (node (node (lf 5033517067) (lf 107215269134360) (lf 134154512121894) (lf 5033517067)) (node (lf 1974465) (lf 783712100156669976) (lf 1974465) (lf 1974465)) (node (lf 7583948877) (lf 7379562420672666271798) (lf 7583948877) (lf 7583948877)) (node (lf 1693423836756623448) (lf 111055640756232) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 12013707411) (lf 136352529055788) (lf 1062960569982206008) (lf 12013707411)) (node (lf 66524279136281) (lf 981894675969933336) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901657) (lf 7896134317226884448332) (lf 8120901657) (lf 8120901657)) (node (lf 2105537) (lf 7748299120674179547148) (lf 2105537) (lf 2105537))) (node (node (lf 8043618171440365453450) (lf 900827140743299136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806492703664705601592) (lf 7600959364060951412764) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892547) (lf 846758100181942292) (lf 1892547) (lf 1892547)) (node (lf 3326259) (lf 765693303332306964) (lf 3326259) (lf 3326259))) (node (node (lf 12953329809) (lf 6862891436130552741904) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385855918146) (lf 981897974504865836) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 131957302051020) (lf 909834889686761540) (lf 131957302051020) (lf 131957302051020)) (node (lf 3539313) (lf 107756703236132) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 129749620293668) (lf 1138823)) (node (lf 10847144912192639614982) (lf 6862972500923845558288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7315497035) (lf 9150449847353957941294) (lf 7315497035) (lf 7315497035)) (node (lf 1657395039200723052) (lf 972892981051457618) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720907) (lf 810737553593761820) (lf 7969840210036866383914) (lf 86321394720907)) (node (lf 133602945163411) (lf 119852807585816) (lf 133602945163411) (lf 133602945163411)) (node (lf 981902380672499858) (lf 7527172404258653405242) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315707) (lf 882803388063301640) (lf 16846315707) (lf 16846315707))) (node (node (lf 85771907383428) (lf 1080971124630487086) (lf 8707836083671761879100) (lf 85771907383428)) (node (lf 7010609527555859234970) (lf 819740897712635932) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 990912328639266970) (lf 107764958093380) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293453) (lf 6567806579146423091212) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682645) (lf 1080973872671359048) (lf 121506840682645) (lf 121506840682645)) (node (lf 6778626117) (lf 900815587817930796) (lf 6778626117) (lf 6778626117)) (node (lf 1958119) (lf 115461539381284) (lf 1958119) (lf 1958119)) (node (lf 3293509) (lf 1098971777499217940) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 819744752043212816) (lf 972888576092618788) (lf 2483134469)) (node (lf 33538124898341) (lf 9150404794865009737744) (lf 33538124898341) (lf 33538124898341)) (node (lf 112713566560397) (lf 7527136372163099492404) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315699) (lf 76968229961736) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239499) (lf 981891931620196380) (lf 134152364425266) (lf 3154239499)) (node (lf 33538661720085) (lf 927840484519739416) (lf 33538661720085) (lf 33538661720085)) (node (lf 1531274456747098132) (lf 7896125303430559924288) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 1007735) (lf 1062952873400696840) (lf 1007735) (lf 1007735))) (node (node (lf 31337759301641) (lf 1116999922052169780) (lf 1098999268511547460) (lf 31337759301641)) (node (lf 35738221912093) (lf 6715425576528734748700) (lf 35738221912093) (lf 35738221912093)) (node (lf 121510733389981) (lf 115461539381256) (lf 121510733389981) (lf 121510733389981)) (node (lf 3408159) (lf 945832893065134092) (lf 3408159) (lf 3408159))) (node (node (lf 778273) (lf 1117005968225271886) (lf 778273) (lf 778273)) (node (lf 127007486189767) (lf 864791188308672556) (lf 127007486189767) (lf 127007486189767)) (node (lf 2040009) (lf 129755190755366) (lf 2040009) (lf 2040009)) (node (lf 3162451) (lf 7231970434992514236436) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355901063) (lf 1080971122617221136) (lf 107756703383590) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 9150485859658302554128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449731147) (lf 7896134304032744914996) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 891794094777597960) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731785) (lf 107215269134380) (lf 891820483057057848) (lf 2214731785)) (node (lf 93694038668630720082395158) (lf 981886979388424216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108004270019068054) (lf 8855355999663247949896) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153058960071049406) (lf 1062968266563715080) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 3959660571) (lf 918836589504331834) (lf 1099008065544224850) (lf 3959660571)) (node (lf 105565801316508) (lf 7527109337371195686940) (lf 105565801316508) (lf 105565801316508)) (node (lf 942181) (lf 972882532268441612) (lf 942181) (lf 942181)) (node (lf 3309867) (lf 1098986070613721100) (lf 3309867) (lf 3309867))) (node (node (lf 1564823) (lf 837748699420622864) (lf 1564823) (lf 1564823)) (node (lf 48933166964745) (lf 1080969471201902636) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 105015977410616) (lf 1941613) (lf 1941613)) (node (lf 3514795) (lf 8707773011286746021908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624254603) (lf 113260637044760) (lf 801734195918815274) (lf 13624254603)) (node (lf 1466419) (lf 864776894657298456) (lf 1466419) (lf 1466419)) (node (lf 7583948817) (lf 8855301946572114755638) (lf 7583948817) (lf 7583948817)) (node (lf 13872528070710259286072) (lf 16374857736) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013756563) (lf 878301994572759086) (lf 134154512121912) (lf 12013756563)) (node (lf 66524816023577) (lf 963882476215304216) (lf 66524816023577) (lf 66524816023577)) (node (lf 136903762043081) (lf 8043744298613848326220) (lf 136903762043081) (lf 136903762043081)) (node (lf 3219847) (lf 76968364376076) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569877) (lf 927848738507571264) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559201) (lf 7600977378459460927516) (lf 12953559201) (lf 12953559201)) (node (lf 1925283) (lf 972858889278578708) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 891794094777729044) (lf 3359035) (lf 3359035))) (node (node (lf 319523) (lf 7600761199080276983824) (lf 319523) (lf 319523)) (node (lf 120410416455883) (lf 1117010363385823276) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211051) (lf 972885284470063172) (lf 7584211051) (lf 7584211051)) (node (lf 3424633) (lf 93462246801444) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 972870983906312228) (lf 155653)) (node (lf 10773132750418740527108) (lf 810727101253910544) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129207314800843) (lf 7084369475098456277038) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 1062957271447494724) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 131948911812632) (lf 846770192461004842) (lf 13624500363)) (node (lf 92484965266054652776169490) (lf 1080949679992307736) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1513271052682756168) (lf 9150485880549023481910) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 17249018101) (lf 115454224154632) (lf 17249018101) (lf 17249018101))) (node (node (lf 29138736029715) (lf 900815593925050414) (lf 134156257165368) (lf 29138736029715)) (node (lf 32439015923739) (lf 981897974504865816) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961290) (lf 8855401038958056620110) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326211) (lf 891789696731217932) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280076) (lf 1080969474624847936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 8043708243428550230044) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 134153237594132) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 134150350995476) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 107212047581200) (lf 1062952873400696868) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 7084360451406527102992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710733) (lf 8855355985369596788782) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105585) (lf 134154512228434) (lf 2105585) (lf 2105585))) (node (node (lf 112710479126669) (lf 878304192388087836) (lf 1098986072626987050) (lf 112710479126669)) (node (lf 8929061900174174208146) (lf 864786790262095896) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973368901) (lf 8855401027962940342330) (lf 5973368901) (lf 5973368901)) (node (lf 7315628093) (lf 108856349229064) (lf 7315628093) (lf 7315628093))) (node (node (lf 1237015) (lf 878304193998700596) (lf 8707755023276515573828) (lf 1237015)) (node (lf 1548349) (lf 927827290380140572) (lf 1548349) (lf 1548349)) (node (lf 6241869901) (lf 105012755791880) (lf 6241869901) (lf 6241869901)) (node (lf 3375385) (lf 7969759128750899150860) (lf 3375385) (lf 3375385))) (node (node (lf 121506572181645) (lf 963882483530252364) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026932878649893058) (lf 1116988373152940076) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16712081639) (lf 16375341092) (lf 16712081639) (lf 16712081639)) (node (lf 3342663) (lf 8707664924895688933396) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 878307490117713936) (lf 990910671452045348) (lf 10000375941)) (node (lf 59926403964941) (lf 9150422809263519252496) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 9150449850652492824628) (lf 121509793800333) (lf 121509793800333)) (node (lf 136355885498596) (lf 846753699786227720) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13892722831) (lf 95668450738220) (lf 1098987172675502130) (lf 13892722831)) (node (lf 103366241173652) (lf 837769590141796376) (lf 103366241173652) (lf 103366241173652)) (node (lf 103367511432038939215151126) (lf 8043708263219759530048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 115457138689183988937637950) (lf 972885277557686280) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48932092846101) (lf 900827140072210486) (lf 1098993771087544390) (lf 48932092846101)) (node (lf 4094074909) (lf 7600869292068403839004) (lf 4094074909) (lf 4094074909)) (node (lf 778319) (lf 16375341064) (lf 778319) (lf 778319)) (node (lf 3227941) (lf 7231970430594467725324) (lf 3227941) (lf 3227941))) (node (node (lf 778263) (lf 1117010368419266646) (lf 778263) (lf 778263)) (node (lf 8486466157489772093634) (lf 1116992771199516716) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 882798991828877354) (lf 7181262891) (lf 7181262891)) (node (lf 3359063) (lf 8117414150532183326740) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205138888510980100) (lf 10939105304) (lf 891816085010481190) (lf 9740205138888510980100)) (node (lf 1071961176664260750) (lf 8855364976076177129488) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405532684431) (lf 8855401024664405458996) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880279) (lf 2550431752) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 113260637044780) (lf 1062957271447273528) (lf 1204243)) (node (lf 1107989974220161174) (lf 927847081589604376) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901719) (lf 9150512912042392404040) (lf 8120901719) (lf 8120901719)) (node (lf 8658034801) (lf 6272559594774731063308) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550643867) (lf 981886984287633466) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 7379562406379015110684) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 134149814607884) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 1098993767195230220) (lf 3457327) (lf 3457327))) (node (node (lf 4362346525) (lf 963849490866044944) (lf 4362346525) (lf 4362346525)) (node (lf 119310502125765) (lf 981894675969933356) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584194605) (lf 16375341112) (lf 7584194605) (lf 7584194605)) (node (lf 3342701) (lf 8707836061681529323540) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 155659) (lf 3441021) (lf 134152364376100) (lf 155659)) (node (lf 88255274414894044026257412) (lf 900799095143497744) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8043708269824413548682) (lf 7379535394676855488558) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943791) (lf 972886383981690950) (lf 16040943791) (lf 16040943791))) (node (node (lf 42334217707533) (lf 136350381572120) (lf 945849385739550762) (lf 42334217707533)) (node (lf 102816619602099) (lf 100059182366744) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728595) (lf 9150666024534118629430) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284696) (lf 846770192460890120) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3556974613) (lf 927837191689322542) (lf 1098986073834946620) (lf 3556974613)) (node (lf 94905178124558541550600218) (lf 1080981565829988376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139091) (lf 8855419057754612645974) (lf 138003542139091) (lf 138003542139091)) (node (lf 3227913) (lf 765688905285812236) (lf 3227913) (lf 3227913))) (node (node (lf 103914386186389) (lf 918844286085726280) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 8855401011470265925660) (lf 1630403) (lf 1630403)) (node (lf 2007269) (lf 105015306240036) (lf 2007269) (lf 2007269)) (node (lf 3473729) (lf 134150351011860) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 89619861700624) (lf 945863679390810148) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 7896017190651223769104) (lf 129205167055019) (lf 129205167055019)) (node (lf 7315628109) (lf 6863008549512073887796) (lf 7315628109) (lf 7315628109)) (node (lf 16577896691) (lf 134154915668056) (lf 16577896691) (lf 16577896691))) (node (node (lf 918813498284261508) (lf 900827138327379996) (lf 8707836073776157229098) (lf 918813498284261508)) (node (lf 31339638579237) (lf 981880382318559256) (lf 31339638579237) (lf 31339638579237)) (node (lf 5570600981) (lf 7527172407557188288576) (lf 5570600981) (lf 5570600981)) (node (lf 14020102023849020457020) (lf 120952453529608) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 12282159251) (lf 927840490224205876) (lf 8707773037675025088580) (lf 12282159251)) (node (lf 4094124085) (lf 1116978477548273692) (lf 4094124085) (lf 4094124085)) (node (lf 6241869853) (lf 12818104328) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 7231925394598193938444) (lf 3375389) (lf 3375389))) (node (node (lf 8117288054694580748428) (lf 1117004870861127756) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026932878448541828) (lf 900818886352863276) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712081637) (lf 105015977410598) (lf 16712081637) (lf 16712081637)) (node (lf 3293515) (lf 891794094777892884) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 927831143100301328) (lf 134156257165348) (lf 1105927)) (node (lf 59927477723149) (lf 8855301925681393827856) (lf 59927477723149) (lf 59927477723149)) (node (lf 990904631520952460) (lf 8855337974269622157364) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 134706416615604) (lf 1062926485121237000) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13892706439) (lf 107214463729708) (lf 1098997068280299570) (lf 13892706439)) (node (lf 1098981675319574676) (lf 927841584031383576) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 119311441748119) (lf 8855401031261475225664) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105535) (lf 972886377069330440) (lf 2105535) (lf 2105535))) (node (node (lf 84626873552489231146975240) (lf 963877534855512118) (lf 1098993771355979850) (lf 84626873552489231146975240)) (node (lf 103916399665309) (lf 9150395794262824747036) (lf 103916399665309) (lf 103916399665309)) (node (lf 17181671640) (lf 105012756004876) (lf 17181671640) (lf 17181671640)) (node (lf 3162407) (lf 1098981672567144460) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 1117024659922944112) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 981886979388424236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 134153237774378) (lf 15906726059) (lf 15906726059)) (node (lf 3359067) (lf 7453367392674450538516) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138699) (lf 102265520603160) (lf 1062957271447273510) (lf 1138699)) (node (lf 12953444497) (lf 9150548910053085855760) (lf 12953444497) (lf 12953444497)) (node (lf 130855776862350) (lf 9150666023434607001652) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577650871) (lf 103358119837704) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 131952334995500) (lf 1062958370958917688) (lf 5570453523)) (node (lf 66524279136309) (lf 918844280247222296) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882073) (lf 8855419050058031251528) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105593) (lf 7231790286609372577804) (lf 2105593) (lf 2105593))) (node (node (lf 12550627467) (lf 1116994973108994106) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 8855301932278463594524) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 860285395295158292) (lf 1876131) (lf 1876131)) (node (lf 3195187) (lf 1098999264753451020) (lf 3195187) (lf 3195187))) (node (node (lf 10805813393) (lf 702640709660016656) (lf 10805813393) (lf 10805813393)) (node (lf 118760746303684) (lf 963882476215304236) (lf 118760746303684) (lf 118760746303684)) (node (lf 1080994218402152652) (lf 990895278490615868) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3441009) (lf 93461307244580) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 111055640920100) (lf 1204357)) (node (lf 56628540137479) (lf 981863889644126224) (lf 56628540137479) (lf 56628540137479)) (node (lf 1679437) (lf 9150422825756193669166) (lf 1679437) (lf 1679437)) (node (lf 8855513644349823500462) (lf 1062960575552520266) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000834017453136398098442) (lf 85766403620892) (lf 7231970447087142141994) (lf 81000834017453136398098442)) (node (lf 133603213615283) (lf 112155286667288) (lf 133603213615283) (lf 133603213615283)) (node (lf 120410953375891) (lf 7896071256936496496698) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332443) (lf 972870983906312200) (lf 8255332443) (lf 8255332443))) (node (node (lf 99516339626131) (lf 981880387217866798) (lf 8117513251714218213436) (lf 99516339626131)) (node (lf 103916399583387) (lf 1117024657037197336) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003407855819) (lf 105012756471820) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195149) (lf 891789696731234316) (lf 3195149) (lf 3195149))) (node (node (lf 121508719730843) (lf 963880284506996808) (lf 121508719730843) (lf 121508719730843)) (node (lf 5167980613) (lf 810743593928343596) (lf 5167980613) (lf 5167980613)) (node (lf 16443547845) (lf 107758515421220) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 7305676346494193844244) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 878297594512916496) (lf 972886377069330468) (lf 2483101701)) (node (lf 1053937981793255562) (lf 7084369458605781860368) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551661581) (lf 9150404814656219037748) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 134155183317084) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 927848736091652124) (lf 846774590507515954) (lf 1171471)) (node (lf 33538930286629) (lf 864790088797028376) (lf 33538930286629) (lf 33538930286629)) (node (lf 6241689621) (lf 8855337980866691924032) (lf 6241689621) (lf 6241689621)) (node (lf 1056887) (lf 891816085010481160) (lf 1056887) (lf 1056887))) (node (node (lf 14429905047) (lf 981891933230809140) (lf 8707836088069808390212) (lf 14429905047)) (node (lf 35738221977645) (lf 7895990175650529263644) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241755165) (lf 107764957872136) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 846753699786588172) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615890572) (lf 981897981551394894) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 98531217785703672605851654) (lf 1080962874132037676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081609) (lf 115461539381286) (lf 16712081609) (lf 16712081609)) (node (lf 3211601) (lf 990873288056438804) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2617434119) (lf 981874338628845584) (lf 1062942977795899430) (lf 2617434119)) (node (lf 25841409253391) (lf 7896107262643771342864) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097415308) (lf 8043699249423435006004) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121147495) (lf 81367618715656) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973581) (lf 102265520603180) (lf 972880879511109688) (lf 1140973581)) (node (lf 30239992635415) (lf 864793387331960856) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 7600977402648716738632) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023663) (lf 1062960569982205960) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 864793393975787578) (lf 8707836095766389784658) (lf 1269787)) (node (lf 864795044787683484) (lf 9150404801462079504412) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 17181638816) (lf 882782499154460684) (lf 17181638816) (lf 17181638816)) (node (lf 3326247) (lf 7969876222341210996748) (lf 3326247) (lf 3326247))) (node (node (lf 1269903) (lf 783705503086870544) (lf 1269903) (lf 1269903)) (node (lf 40136939708425) (lf 918839882200645676) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 972882534818578482) (lf 16846250155) (lf 16846250155)) (node (lf 3490139) (lf 7748524305053594992660) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9597722763) (lf 109964249595928) (lf 134154914824230) (lf 9597722763)) (node (lf 1974417) (lf 810733698323546136) (lf 1974417) (lf 1974417)) (node (lf 5302231057) (lf 7527136373262611120182) (lf 5302231057) (lf 5302231057)) (node (lf 1693423836756623416) (lf 115454224138248) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14161191059) (lf 810743601377476654) (lf 134153975185464) (lf 14161191059)) (node (lf 35737953542169) (lf 1080973869248479256) (lf 35737953542169) (lf 35737953542169)) (node (lf 66526426767385) (lf 8043708269816829296716) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162371) (lf 7969660049559096819724) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 918839888039215168) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 7896107269240841109532) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 882810540257738772) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 81367618846740) (lf 3359031) (lf 3359031))) (node (node (lf 1319057) (lf 7084252365015470014480) (lf 1319057) (lf 1319057)) (node (lf 99739700883462732043010058) (lf 1080977167783411756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130307833233612) (lf 909834883244310596) (lf 130307833233612) (lf 130307833233612)) (node (lf 3252619) (lf 108856349081636) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 16375021604) (lf 1204359)) (node (lf 1400875) (lf 7895990169053459496976) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 7527172397661583638574) (lf 5167996941) (lf 5167996941)) (node (lf 16175194349) (lf 990907379560972370) (lf 16175194349) (lf 16175194349))) (node (node (lf 112709673787531) (lf 878300893853155356) (lf 8117414162626811232298) (lf 112709673787531)) (node (lf 133603213598867) (lf 131948911886360) (lf 133603213598867) (lf 133603213598867)) (node (lf 1089988771729391762) (lf 8855337977568157040698) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846250203) (lf 891810587452260360) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966516703378) (lf 1116988376039227438) (lf 1098997068951388220) (lf 98966516703378)) (node (lf 9224227824150620029098) (lf 837755296490553372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126020867820241050) (lf 115461539487826) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326221) (lf 765688906225369100) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 1080973874818842696) (lf 103914654638221) (lf 103914654638221)) (node (lf 5167947781) (lf 918829986595848236) (lf 5167947781) (lf 5167947781)) (node (lf 2023655) (lf 118760074313764) (lf 2023655) (lf 2023655)) (node (lf 3342661) (lf 6936777493816350752788) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 878301992559493136) (lf 1062960569982205988) (lf 4630618117)) (node (lf 24741897609229) (lf 7084387473004291375120) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629963) (lf 7600923348458071916596) (lf 130306960629963) (lf 130306960629963)) (node (lf 16309182643) (lf 76968364179464) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 1080953531236483100) (lf 8707709977384637136946) (lf 5301985295)) (node (lf 103915996995733) (lf 963869282075574296) (lf 103915996995733) (lf 103915996995733)) (node (lf 1761367) (lf 8043699256020504772672) (lf 1761367) (lf 1761367)) (node (lf 1007727) (lf 134153035546632) (lf 1007727) (lf 1007727))) (node (node (lf 18143619751945) (lf 837769597188259894) (lf 1099008064604700740) (lf 18143619751945)) (node (lf 4362575917) (lf 6862999529118679597084) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 118760074313736) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 972854491232010252) (lf 3490079) (lf 3490079))) (node (node (lf 221207) (lf 1117005970372755534) (lf 221207) (lf 221207)) (node (lf 113812943986823) (lf 900819985864507436) (lf 113812943986823) (lf 113812943986823)) (node (lf 1117024664420122824) (lf 16376127526) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3342675) (lf 7305757411287486660628) (lf 3342675) (lf 3342675)))) (node (node (node (lf 108861718642823) (lf 1116982327450206224) (lf 118753161838630) (lf 108861718642823)) (node (lf 11745452175) (lf 7600977371862391160848) (lf 11745452175) (lf 11745452175)) (node (lf 100949364644899552838074382) (lf 8043708256622689763380) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712130803) (lf 945837291111350280) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035172900632860393480) (lf 109962102112300) (lf 909834881834975288) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 1080966172666970136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108004270018969750) (lf 9150503904843137646664) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2105473) (lf 134154914824200) (lf 2105473) (lf 2105473))) (node (node (lf 6107144219) (lf 918841538850160698) (lf 1098999269853724760) (lf 6107144219)) (node (lf 1564735) (lf 7896044218846057807900) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 972854491702034444) (lf 876647) (lf 876647)) (node (lf 3391789) (lf 8707754992490189996044) (lf 3391789) (lf 3391789))) (node (node (lf 1564815) (lf 864770297587499024) (lf 1564815) (lf 1564815)) (node (lf 5973286981) (lf 1116998268757737516) (lf 5973286981) (lf 5973286981)) (node (lf 7584194667) (lf 107764957872184) (lf 7584194667) (lf 7584194667)) (node (lf 3162467) (lf 1098989369685524500) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11476787339) (lf 113262784528408) (lf 7231925411090868355114) (lf 11476787339)) (node (lf 32439284441139) (lf 900805692213133336) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583932489) (lf 9150449851752004452406) (lf 7583932489) (lf 7583932489)) (node (lf 1693423836756377656) (lf 93461307244552) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 14161240211) (lf 837765199141748782) (lf 1062968266563715128) (lf 14161240211)) (node (lf 11511056563710617616408) (lf 981896874993221656) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 16711885001) (lf 8855401037858544992332) (lf 16711885001) (lf 16711885001)) (node (lf 3227907) (lf 765688905285795852) (lf 3227907) (lf 3227907))) (node (node (lf 51131384569869) (lf 963875884313002048) (lf 51131384569869) (lf 51131384569869)) (node (lf 17248559293) (lf 7896125283639350624284) (lf 17248559293) (lf 17248559293)) (node (lf 1990851) (lf 972882532805312532) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 909808493555646484) (lf 3391803) (lf 3391803))) (node (node (lf 352291) (lf 7895909104260166680592) (lf 352291) (lf 352291)) (node (lf 129206509478091) (lf 1080983764853276716) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584211047) (lf 972885278027612228) (lf 7584211047) (lf 7584211047)) (node (lf 3449251) (lf 846770192460890148) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3375485) (lf 1062942977795899428) (lf 90119)) (node (lf 10773348927599370608674) (lf 819734300642869264) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 120410416439435) (lf 7527091332868290822190) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 134153573490756) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 131952334995480) (lf 882798990016839722) (lf 1155085)) (node (lf 92487031319406406334308386) (lf 1116978477548142616) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1513252360850833424) (lf 8855355989767643299894) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 141303956283609) (lf 16374874120) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1677893651) (lf 900827139535339566) (lf 7305793462074738245692) (lf 1677893651)) (node (lf 67623924949035) (lf 1080977167783411736) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961242) (lf 9150548944137946316878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 972854491231846412) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663780156267462668) (lf 1080971125838446656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 8855364982673246896156) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 134150351478804) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 81367618863124) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 734172510832263184) (lf 134153035546660) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 7379508356586416799760) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241755205) (lf 9150503890549486485550) (lf 6241755205) (lf 6241755205)) (node (lf 1990771) (lf 990910678095855704) (lf 1990771) (lf 1990771))) (node (node (lf 112710479093893) (lf 864780749122306076) (lf 8707755008982864412714) (lf 112710479093893)) (node (lf 8929061901273685835922) (lf 900815587817930776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973368853) (lf 8855419042361449857082) (lf 5973368853) (lf 5973368853)) (node (lf 1711438235333132380) (lf 111055640920072) (lf 1711438235333132380) (lf 1711438235333132380))) (node (node (lf 3691192343) (lf 900827139937992756) (lf 1098987173883461700) (lf 3691192343)) (node (lf 35738222026797) (lf 963856087935975452) (lf 35738222026797) (lf 35738222026797)) (node (lf 761947) (lf 76972189384712) (lf 761947) (lf 761947)) (node (lf 3424537) (lf 8707628891700623392780) (lf 3424537) (lf 3424537))) (node (node (lf 121508719730837) (lf 981896882039767116) (lf 121508719730837) (lf 121508719730837)) (node (lf 918844288368394372) (lf 819754091852234796) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1974503) (lf 105014769303590) (lf 1974503) (lf 1974503)) (node (lf 3162443) (lf 1098976175545794580) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 900809545336029200) (lf 1062968266563715108) (lf 13221601413)) (node (lf 33538124849165) (lf 7379562399781945344016) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 7527172400960118521908) (lf 130305886822541) (lf 130305886822541)) (node (lf 1117027414004498612) (lf 882782497342062600) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11745222795) (lf 107214061027372) (lf 1098989371698790450) (lf 11745222795)) (node (lf 134153036538034) (lf 864791188308672536) (lf 134153036538034) (lf 134153036538034)) (node (lf 103367511432038939215052822) (lf 8855365002464456196160) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105595) (lf 1062957271447273480) (lf 2105595) (lf 2105595))) (node (node (lf 31338296188937) (lf 918841538581725238) (lf 8707836089169320017990) (lf 31338296188937)) (node (lf 4094009373) (lf 7896017197248293535772) (lf 4094009373) (lf 4094009373)) (node (lf 17248788697) (lf 860268902083624972) (lf 17248788697) (lf 17248788697)) (node (lf 3260709) (lf 7969840193544191967244) (lf 3260709) (lf 3260709))) (node (node (lf 516111) (lf 1080983768276009050) (lf 516111) (lf 516111)) (node (lf 7896134315035445444742) (lf 864793387331960876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 945860936517435434) (lf 16040960235) (lf 16040960235)) (node (lf 3408215) (lf 8707709960891962720276) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205143286557491204) (lf 95668450738200) (lf 1062952873400696870) (lf 9740205143286557491204)) (node (lf 1581231) (lf 9150512881256066826256) (lf 1581231) (lf 1581231)) (node (lf 130855776895174) (lf 9150548929844295155764) (lf 130855776895174) (lf 130855776895174)) (node (lf 16577880247) (lf 93461307228168) (lf 16577880247) (lf 16577880247))) (node (node (lf 3422724115) (lf 113262784528428) (lf 134153572483128) (lf 3422724115)) (node (lf 135252682399894) (lf 963875879145439256) (lf 135252682399894) (lf 135252682399894)) (node (lf 5973401625) (lf 8043744296414825070664) (lf 5973401625) (lf 5973401625)) (node (lf 8658034753) (lf 6567707499954620760076) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698127515) (lf 981891933633462330) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 7527136358968959959068) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 105013292859412) (lf 1925349) (lf 1925349)) (node (lf 3506479) (lf 8707836057283482812428) (lf 3506479) (lf 3506479))) (node (node (lf 2214797329) (lf 981863889643962384) (lf 2214797329) (lf 2214797329)) (node (lf 13490512069) (lf 1080973869248479276) (lf 13490512069) (lf 13490512069)) (node (lf 62129722466349) (lf 882810542942093372) (lf 62129722466349) (lf 62129722466349)) (node (lf 3285391) (lf 1098997066267033620) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 103358120001572) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 918813493921415184) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634004080183119200394) (lf 7527109347266800336942) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 1062958376529264710) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217805837) (lf 136352529055768) (lf 972870983906426922) (lf 42334217805837)) (node (lf 100617462112403) (lf 102258474057752) (lf 100617462112403) (lf 100617462112403)) (node (lf 6107619411) (lf 7379562422871689527354) (lf 6107619411) (lf 6107619411)) (node (lf 2056315) (lf 882798990016725000) (lf 2056315) (lf 2056315))) (node (node (lf 1946329093) (lf 927848737299611694) (lf 7748524327043827548220) (lf 1946329093)) (node (lf 103916399648939) (lf 1117010363385823256) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733439131) (lf 9150566962934502342742) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293449) (lf 76969572352012) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230805) (lf 918844288233209928) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 9150548916650155622428) (lf 1663171) (lf 1663171)) (node (lf 1876165) (lf 12818251812) (lf 1876165) (lf 1876165)) (node (lf 3506497) (lf 765693304271880212) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 79169333854224) (lf 972885277557686308) (lf 1089541)) (node (lf 129204361715851) (lf 8043591143241168617488) (lf 129204361715851) (lf 129204361715851)) (node (lf 6241755149) (lf 7084369478396991160372) (lf 6241755149) (lf 6241755149)) (node (lf 16846332147) (lf 134154914881624) (lf 16846332147) (lf 16846332147))) (node (node (lf 918820095555379338) (lf 918823944650850332) (lf 8707854088174666743850) (lf 918820095555379338)) (node (lf 31339638579221) (lf 1080959575597105176) (lf 31339638579221) (lf 31339638579221)) (node (lf 6241853509) (lf 7600959383852160712768) (lf 6241853509) (lf 6241853509)) (node (lf 1711434935858593852) (lf 129749620293640) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 14429642899) (lf 927848737702264884) (lf 1098989372906750020) (lf 14429642899)) (node (lf 33539064438813) (lf 6862972507520915324956) (lf 33539064438813) (lf 33539064438813)) (node (lf 761933) (lf 105014769303560) (lf 761933) (lf 761933)) (node (lf 3391773) (lf 7969795157547918180364) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615939732) (lf 963883580894396494) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630279) (lf 918833285130780716) (lf 1630279) (lf 1630279)) (node (lf 1974501) (lf 107764957872166) (lf 1974501) (lf 1974501)) (node (lf 3342667) (lf 909808493555810324) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2617319431) (lf 927848735286345744) (lf 846770192460890150) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 9150449830861283524624) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062962225558880396) (lf 9150485879449511854132) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136355885383860) (lf 134149813927944) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 13892968591) (lf 100066497314860) (lf 1098999267303587890) (lf 13892968591)) (node (lf 134153036538004) (lf 963870381587218456) (lf 134153036538004) (lf 134153036538004)) (node (lf 135804250415303) (lf 9150548936441364922432) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056439) (lf 1062958370958917640) (lf 2056439) (lf 2056439))) (node (node (lf 84628054144109948558278664) (lf 981891933365026870) (lf 1098997069890912330) (lf 84628054144109948558278664)) (node (lf 106115557138589) (lf 7084369465202851627036) (lf 106115557138589) (lf 106115557138589)) (node (lf 14765719712) (lf 860285394758287372) (lf 14765719712) (lf 14765719712)) (node (lf 3211559) (lf 7305793435686459179020) (lf 3211559) (lf 3211559))) (node (node (lf 1319055) (lf 1117024662070427760) (lf 1319055) (lf 1319055)) (node (lf 1646665) (lf 1080966172666970156) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 105015306289202) (lf 16040943819) (lf 16040943819)) (node (lf 3391835) (lf 7969876226739257507860) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2885787659) (lf 107214866432024) (lf 134153572483110) (lf 2885787659)) (node (lf 16174669969) (lf 9150666003643397701648) (lf 16174669969) (lf 16174669969)) (node (lf 1071970524325265550) (lf 7084387493895012302902) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9150697582724241866934) (lf 107756703219720) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10134659219) (lf 131954482479148) (lf 134153706717240) (lf 10134659219)) (node (lf 35737953558553) (lf 927851479636181016) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901705) (lf 9150566955237920948296) (lf 8120901705) (lf 8120901705)) (node (lf 17249018049) (lf 7305577262904345001996) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111115) (lf 1116999922454822970) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 9150449837458353291292) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 105013293023252) (lf 1925351) (lf 1925351)) (node (lf 3227955) (lf 1099008060846604300) (lf 3227955) (lf 3227955))) (node (node (lf 12953329821) (lf 6420169578360718196752) (lf 12953329821) (lf 12953329821)) (node (lf 1663051) (lf 1080976068271767596) (lf 1663051) (lf 1663051)) (node (lf 131957302051044) (lf 134153237921852) (lf 131957302051044) (lf 131957302051044)) (node (lf 3457393) (lf 3758407716) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 118753161838628) (lf 1335429)) (node (lf 10846928735012479320070) (lf 1080943082922672144) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167996997) (lf 7379562416274619760686) (lf 5167996997) (lf 5167996997)) (node (lf 1974385) (lf 1062960569982378058) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017453136196747268) (lf 783715955829489692) (lf 7305757423382114566186) (lf 81000834017453136196747268)) (node (lf 102816619585683) (lf 113254932512792) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605092909203) (lf 8855301948771138011194) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255135803) (lf 1062942977795899400) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516339626117) (lf 981891932828155950) (lf 8707809062073997606972) (lf 99516339626117)) (node (lf 138001394393259) (lf 783712100156801052) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407855771) (lf 105015306608690) (lf 138003407855771) (lf 138003407855771)) (node (lf 3244301) (lf 972854491231862796) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 981894680869027912) (lf 88521223348365) (lf 88521223348365)) (node (lf 6778593349) (lf 819750793317302316) (lf 6778593349) (lf 6778593349)) (node (lf 7986798631) (lf 108864469516324) (lf 7986798631) (lf 7986798631)) (node (lf 3195205) (lf 7969759133148945661972) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 810737552788455440) (lf 1062958370958917668) (lf 4630585349)) (node (lf 1053944578863022218) (lf 7527091316375616405520) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793849541) (lf 9150422829054728552500) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880243) (lf 134156257165407) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 963877533110681628) (lf 972875381952938034) (lf 3154255887)) (node (lf 33538930286613) (lf 900818886352863256) (lf 33538930286613) (lf 33538930286613)) (node (lf 1531274456747098180) (lf 9150485886046581620800) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 1056879) (lf 945859281344233480) (lf 1056879) (lf 1056879))) (node (node (lf 963870385950048390) (lf 1080962877555081268) (lf 1098997069488259140) (lf 963870385950048390)) (node (lf 35738221977629) (lf 8855220867485170778140) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832853197) (lf 107758515421192) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 882782497342423052) (lf 3522845) (lf 3522845))) (node (node (lf 270363) (lf 1080977171206242382) (lf 270363) (lf 270363)) (node (lf 98531217821732469624815622) (lf 1116991671687872556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2040049) (lf 118760074313766) (lf 2040049) (lf 2040049)) (node (lf 3244369) (lf 1062930883168108564) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4765048839) (lf 981891930814890000) (lf 134152364376102) (lf 4765048839)) (node (lf 61026049810471) (lf 8043681215233716191248) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695823) (lf 8855355988668131672116) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 846758097832804360) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973577) (lf 107214866432044) (lf 1062952873400696888) (lf 1140973577)) (node (lf 65424633258023) (lf 900822184887795736) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108004270019068102) (lf 7896125307828606435400) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023615) (lf 972892974139195400) (lf 2023615) (lf 2023615))) (node (node (lf 1946378259) (lf 878307492936286266) (lf 1098997070427783250) (lf 1946378259)) (node (lf 105565801365660) (lf 7084387479601361141788) (lf 105565801365660) (lf 105565801365660)) (node (lf 843877) (lf 891817738975625228) (lf 843877) (lf 843877)) (node (lf 3162411) (lf 8117450174931155845132) (lf 3162411) (lf 3162411))) (node (node (lf 1564827) (lf 810727101253746704) (lf 1564827) (lf 1564827)) (node (lf 5973286983) (lf 927847081589604396) (lf 5973286983) (lf 5973286983)) (node (lf 15772246187) (lf 1062947375842844722) (lf 15772246187) (lf 15772246187)) (node (lf 3539291) (lf 1098987170662236180) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10403029131) (lf 112161125400600) (lf 134155183292454) (lf 10403029131)) (node (lf 16174817425) (lf 819740897712504856) (lf 16174817425) (lf 16174817425)) (node (lf 7583948873) (lf 7600923349557583544374) (lf 7583948873) (lf 7583948873)) (node (lf 13872528070710259286072) (lf 118753161674760) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013723795) (lf 878300895061114926) (lf 972892974139195448) (lf 12013723795)) (node (lf 66524816023605) (lf 1117002666804314136) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564384969) (lf 8855365009061525962828) (lf 14564384969) (lf 14564384969)) (node (lf 3187075) (lf 8707529812508821061644) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 918841539252813888) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 8855337961075482624028) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 882786897200971796) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 846758097832935444) (lf 3424567) (lf 3424567))) (node (node (lf 1581217) (lf 7379400270195359711248) (lf 1581217) (lf 1581217)) (node (lf 99740291179273090748661770) (lf 1117005965339246636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957302001868) (lf 945863686705791044) (lf 131957302001868) (lf 131957302001868)) (node (lf 3375481) (lf 129749620146212) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 882808885621522468) (lf 1335431)) (node (lf 32438747504683) (lf 8855220860888101011472) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458688581) (lf 7600959373956556062766) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974511) (lf 1062964968028889170) (lf 1974511) (lf 1974511))) (node (node (lf 112710479093899) (lf 819744752848519196) (lf 8707709972986590625834) (lf 112710479093899)) (node (lf 6863008549520194945170) (lf 136347495268376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089990970752647314) (lf 9150485882748046737466) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250171) (lf 134152364376072) (lf 16846250171) (lf 16846250171))) (node (node (lf 98966046916740) (lf 1116999921649516590) (lf 8707854098070271393852) (lf 98966046916740)) (node (lf 9224227824150620029082) (lf 864776894657429532) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020867820175514) (lf 118760074371160) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3457297) (lf 6936741460621285212172) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682637) (lf 1117002671837872200) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 963865983540641836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892551) (lf 120959097602084) (lf 1892551) (lf 1892551)) (node (lf 3162439) (lf 7231925398996240449556) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 837759150552727568) (lf 134153975185444) (lf 2483200005)) (node (lf 59926403964965) (lf 7379535378184181071888) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793849485) (lf 7896071253637961613364) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224480056519836713138) (lf 765688905285599240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 1080971123422527516) (lf 1098981675117281330) (lf 9731956875)) (node (lf 134702859460787) (lf 981883680853491736) (lf 134702859460787) (lf 134702859460787)) (node (lf 48934106587207) (lf 8855355995265201438784) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007711) (lf 891820483057057800) (lf 1007711) (lf 1007711))) (node (node (lf 31338296188949) (lf 878304194132918326) (lf 7748542346939895201862) (lf 31338296188949)) (node (lf 4362575901) (lf 7084360458003596869660) (lf 4362575901) (lf 4362575901)) (node (lf 121510666272924) (lf 118753631862792) (lf 121510666272924) (lf 121510666272924)) (node (lf 3522847) (lf 990868890009927692) (lf 3522847) (lf 3522847))) (node (node (lf 221199) (lf 981902379597906006) (lf 221199) (lf 221199)) (node (lf 127008023060679) (lf 918834384642424876) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 16375341094) (lf 1925227) (lf 1925227)) (node (lf 3375445) (lf 7453331363877431509012) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13745036271623) (lf 1116999919636250640) (lf 120952453529638) (lf 13745036271623)) (node (lf 16040452267) (lf 8855355968876922372112) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717255) (lf 8855364995867386429492) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130791) (lf 972858889278226440) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 109964249595948) (lf 945863679390810168) (lf 9731956877)) (node (lf 135801968418967) (lf 1116994970222805016) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108003719927611542) (lf 7896134315027861192776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056889) (lf 1062970465587003400) (lf 1056889) (lf 1056889))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 1099008065946878040) (lf 6107389979)) (node (lf 532543) (lf 8043618171436002656284) (lf 532543) (lf 532543)) (node (lf 942183) (lf 1062954524816015372) (lf 942183) (lf 942183)) (node (lf 3457325) (lf 7969903243938975268876) (lf 3457325) (lf 3457325))) (node (node (lf 855771900466610318) (lf 900799095143333904) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4899512329) (lf 918844280247222316) (lf 4899512329) (lf 4899512329)) (node (lf 7584194661) (lf 115461539381304) (lf 7584194661) (lf 7584194661)) (node (lf 3309923) (lf 8707809040083765051412) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13624270987) (lf 117658683621400) (lf 7305712387385840779306) (lf 13624270987)) (node (lf 32439150206995) (lf 918820090991050776) (lf 32439150206995) (lf 32439150206995)) (node (lf 5167980561) (lf 7527172402059630149686) (lf 5167980561) (lf 5167980561)) (node (lf 16712130805) (lf 3758407688) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161436819) (lf 878304193596047406) (lf 134154914824248) (lf 14161436819)) (node (lf 11511308769138242404404) (lf 1080976068271767576) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 136354006221000) (lf 9150548943038434689100) (lf 136354006221000) (lf 136354006221000)) (node (lf 3285391) (lf 76969572335628) (lf 3285391) (lf 3285391))) (node (node (lf 85835946946058649289785356) (lf 963877535526600768) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231151776) (lf 8855355975473992138780) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990819) (lf 990896931314827284) (lf 1990819) (lf 1990819)) (node (lf 3440955) (lf 945837291111481364) (lf 3440955) (lf 3440955))) (node (node (lf 417827) (lf 8855139796094808195088) (lf 417827) (lf 417827)) (node (lf 113813212455051) (lf 1117024657037197356) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584211023) (lf 990899682979577924) (lf 7584211023) (lf 7584211023)) (node (lf 3506553) (lf 882798990016725028) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p35072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd23bcc7e70ef11ede3fa87b68f571fd43d547178fea1c5a3dac8050f69158e40185628deb200c37a47bb90061eea362c81f0d89205640c86c48fc3207436247df90361b123eec8150d89158e3ee85628e7f1f842b1473d8fbe158a0e4c73d03911ce639f81c88e0b1ce40e4400f8e0a003a380c701001d1bf637e800e8df31be400746f58dea003a922c0490f3d0c2e1b0830a861b0d8418645078a82141a262c5430989130e2a184c2898f150c263445d8a8a11721fac38707e90fe61c383f887e70e1c1f9523b840248ea3b8c38b0ee146a61c591a897a308045e852278722489a902c5c5240947761c791dca3bf0e3c8ef51e58c7a47928eac38f23a946c62c391b0a39b0d848e651d9871e47621dbc385076d46861c591a0a487163c8c9519186d24642132c36d04c908c61008230846b080411a4233840208ca8b1c38f22c50ea61c583a8874b0e2c1d24413871e104a206c38f0819102e1c7840a85c70dac17142e786d60b9a24cc39109310c8e1b48322863b0da418e431b86d20c6a11bc201046d0a7e101829e8547080c15144a18722128224dc39109350f2e1c683ca85c30dac17042e586d60b92153c203054d0a8610182a0854b080c1524239840208e21e6c38d07990f261c683c8878b0e341e243c7871a0f1a207c38f081d10461c78410893f0e4424f437f86ce0dfa8bbc60722ed45c61c79170a42b080490a41b5840606d28d6c36b23594906024917ea47f1634323523d834e0472393c7fd0e4d1cee39d81c8a0eb3e3483a84b320dd1f2e3ed87ca8eef1ff43bb523b84ba01f411a47718b261dc291cc0cb018e00b224ec391093948de0f28329246b056c0c147378f261cda919c15f0d2e123c28347fb8ffa1fea918c421086a3d8a917cfd3226e129c899522d9fd244ec2569158893b18f424e432f865e2dbc5b18327165948ae33483bf09b941ce7c69073095a41ba88ccfc9223212b4886449d81fe12725e8c38f0bae1602197c32f17ba0ca45e85229808a466a8d4c04723510c7e1b4831e875b10dc1d6522781ea127a912d2250952128c8175225a08212bc816428983fe0a22911c4a7095a3b12197c32f06763262910c39101ea127290fc39109391c3e3ec870ea43b0e341f4859f0791486e8938459225d486605b825a86430da4190521782ca06c290ac5d7010a08da909c6df0d554846308860d0b01483e0fe806f044d48363788554a41729445b8808917bd4826904814b02863ba2904cf3d02823bd2895c42f085610748954c358eae1c4a559cac71566482461782fb1869482617782f318892ace5638ac315660bc455a52078dc21aaa8c1c3870b8a460c902c1fd00e6089a3cdc7d90f35480e312861f0db548060f886c723ff14f42a951fd8ade15c435151fb818a11aa8fcc3670de607dc1bf51f78de6154a8fac60106ca02dc12c51f39012202c3f551f1870610a42c2839ea3df01bc8da51eb8de647aa8f6c14b02863eaa3b5c8030ed547ae0fb8554a3d3031407151e7a066161c89e51e581fe128216ec36305b9478e3858796a3c300dc1cf429b805a45ec14d82e4a3bf01ec20651dd82ce058c20651db8f0e1d8640b87608e5f07440ee80e28167202c39740af815e004c05951d980f6103a8ebc5d3081e102c01286990b0145d60679174a3ab01ec20851d38b1647462e585f0a39f01148c5802ca39b1a5c0af830aa3970da434f86050db547261b486a10db506d631e80ff054506ce0d981cb03690ede2cc8057076d471e10491c580ca470e3a1870b900a1c2a8e0c0f3237946fe2c690fea37b01140d18118a37706a405851b98fc61d128dbc7c5102e1c928dac0310862036404951b38dee1e528d8c1f90076092c10647e38fea1f8a381c79b0e0646be3a48208a35b19b409a82e48f4f1e9c40187948757009c00983aaa357069408d51a9888a0eb2310c6210c3a1b6a8d3c66d026a136a391c7e70e4546963d388030e25468e33f86850db5468602383a8a33f054c8cec67b02471ca43ed87fe823b048c00a811ca33701e405451998d061a2c36d5195871e46528cbd18b023146562eb8085081d464e1c583eb0755464634f831ca31f160430a862f0db5463608c802323160384054518b81e203bc0ef51758c2611aa1d3c38b074d1d5610182c122e91c1e3838754a3131d4c3d1c7d90f45461e40187a68f3f0e2c1d646f78dee1e7a8bfc38b22fd400e2e185c120051d5e40187568f431bec3d4477188860eb237fc6ff0ee11bee37d87a0a30b0e2c1d5474f8e9e20143b6518387ee1eb43ad5181900a1d3a8bfc595075945f607981208f5b1c0c3d6474d90061d323b7c76f0eb31fd43ac471f8fe21c7a2fbc12f026600b22f9c5f70ace17ca8bdc131025a00b28bcc1670a3945de1fd846a838f071c0df8693061a1ab463ec77b102e201a1bbc35f06ed193e04480dc8c93193c2b48648958f45dc63e82f905da2b1a63ed17718fa0bac575517785ee0ba417a8ad2a2eb03cc31982a2a2e707340e981b0a2e3058c0b38410a2df45bc879843521b945be212842321c945b60e781d5036145ae25490fa841307e41045169a2d245ac81382ad217d45a68b482ab056a40328b5d0d922d3407415890baa2c7011c8b15167808a04828b2d16522ce00c401a8ee2a2cf4594728803b1c7145960198039007e38ea8b1c43b0759) (ReplayFast.packedGroup 6 0x60a958c6910d594a766308182a51f04b4170528d84fa473293ac0f3053d479609a84dc838f087c0e3511587220e3c28d4c59843e47d462c830c8807100c0b7851e99530fec6544f4982223fa2654c6c70d96147c0ea846a98db1a4c3488ca898d7201c9034c67a4e60612630c7350f0531663be8762989f056c34992750309311693986aa986f01140544c0386c21dec382830b024a09ec1724bb783aa147a5a6c0930e3a1e72561c12924ed28ce0f691e892732b0c5db8939127707c494e493992722edc56181f10aa61bcc5a6493998da2edc5618939127628cc0f68c0318c247a40528c590be6178c297911e98072b0c0f68bb7127211cc62c80a522da038a49dcbb7158624e449d8481090611ec62c8c4f18c207c490085530a9e1b7437984f7188a319c0f583770f1e1e1492c8c6b0d22123c29391150a0e1fc48f28155063e30da5dbd28d14664ac4601928d14662b0c7a48c59256209dc62286e3176e17a4291853918d61a449479296a5634a3451992c5176e0cf495852c59e92316463685e30c9224e42f99120a51b3d2462c8ac309024a346364f498a7a2b0a601c277169b311419e8bb6958724e45a692c5188a3d2456181f50aa61bc4636833f1806316429a85e30be6447a601cb4d258a31145618f4903ea154c19f86f118da1b740f2853304d22edc60185e5252e2d349628c4503ca2b0c7a481f50aa64a8c3c387610d8e24e43498691186e31ac92a817118c20c8405e821d254d499e393878b06f12b0e2918b4d258a31140f2833f25461e3c39a926718b22b0c04392c8a57b168c1e54ac3969a4b14622833f12722b0c08e810b1dd6023c5db5267969a4b1462281e5067e4af27a4ca3324ce2d349628c4503ca4a8c3c78735067e2b0c2998f49010e042c0c44f49946624e47a48089176d499e5a692c5188a079495187890fce1e3c39a86e3067e148c9338c5901164b260c4810b15854b1e0598184a58b24e48fc52c382ce14e40d852c182e20c7a93cc2350462175c93c52bf84ea17ca95ed2a30dc61e243f39266a5771bcc0fb92b98892154a95bc1f10a7a4a7295ac377030a4ace39a878ea53f056c94f52b184e23112957c16102c600b294fc333253d4ab60938152a55718c491052a98cca1b6a31bc6370db54a9e3018258a54b1a7c19052a3867e49aa950c15b253f1a4c186529d8de2154a94dc5cd046549462ca9184927324e413a893924a228cc37881f10aa64a3629e928ca5331b8c94bc3770d5a4a563f38788a4f7087c1864939a4a224ec49c8c6d03e249ec62c848108e628cc1388c61176e03148f485e70352475c0c8809b01421b340ef917b0be62acc2979100a4f749440f88c6d064a14f42a986dd0de6311493d8a3304d2300c5db85e5158607a43009293a4961e34948c7ef0c3549ee928853d03e2154c3798c450d8e1b74636832508f607ac630924b0f121f9c5db83530bca49ec63586910a4e1ab2947c1e9158549660b39258a51b316423f85b9189d4a2e02383a6a5131d2c3ce52878d2e0fc42845285a2f60b9a928cb4d064a0d6c138826706fa0dec1398a33180631b40f18365016e120424191eb0aa6316462784f7102e14dc5618c6718d649442a1812902ba49da941c6a10a414a060858150a4ff0114055429d8d3605a414e8322a4fb06d4191527b87f649e60b8851ea4ef02cc39d52758d5a49ce39b8812a4e3057c34b830c9e4b3c9412590aca4df08d419147218e420dda936c12902a549ae3718376a4d3006c1e551ff83e247fa933c5230a6e31ac34886aaa4cb167c233526382ce147a930c1d501c5497e0ae852d24bb1a44284525b8f0a204292cc3fb0a3d495e0fa8552a38f1fa43b0877b238e09620e3c6930d5a071c403876104b149561fd925382e21a8428f52518a6e31ac0ae924f8216060a395c14f0e561f5a926c1e524971ba41bb52498bf20962390c7210f1d491e0ae8184a467006c11b5219818a45da8f7c07b01611fce3c887f2a3c31ca43c751d78352154a8e3c1bf061946360ae86912307123c283481f8c06096a40ec6910a0d206e3f386ac903304a40a848178a46154a405c7010e7920260e487e0900b0ee426e480381fe18f415247fd808a463214dc36b05351fd601a91c68c9f078c32747f18a8248ca3edc07323050eb61c783ac8fb30d9490c47d5870647823c9c24523dd0a161c791d683ff07fc142420583f208121bcc35f06f109661b28258844707f4111422783fa089a114c1fd045108960fe8224843707ec10d421983f6086210bc1fb042d096e1b2825a87ef0e1c1fb42db86c60b6a184c3610611082e0fc820a840f07e4103420d83f20832145c1ff05150a1e0ff828686eb0d7c1ba437386be0dca1b8c35f06e10e7e1c1839e87670e141d943b5870a0ed2248c389092114262a085088a0b150428247398f261ce23c8c7930f211da63c987688e571e4c39541c98fb6072239ac7db0e691ec63ed87b08f0b1f6c3ea47218fb61c82394c7db0e51003e3c2800e8e971e143a5471d8f0a1c72388c7850e211dce3c287728e031f64380471b8fb21c6a3f7c7f10fdd1d963f887648ebf1fc43af47c38ffa1f0a3e4c7fd0f911f9e40588088f9f202c3e747c190161f023bec80b0ef91d76405875c8fbb205c3ee4705902e1c123e6c8170f991f1640b87c48ef7205c3bd4775902e)) (q (ReplayFast.packedGroup 6 0x377c6c28d71056a0da41b58633054e35c48d58d810492008c00a836d06ce4d5c13c80ad1ad6185c20a85c32715377e1b4836b1b0a18cc15f82a09a774ec46b18d3b1b0a4d946bc86330b1a12949d98d7c9a7734b46ef80d32762010c9b282b904161d2438793b5095a34ea9dbc0230161377e9d88d6326ca35bc2568ddea7671a2432253b19ac609ec6a98d7527664ec4069827b276600fc6968ddd04161d243878d35276b013c0a08062a7670aa46de53b1a356380c01f8d2d06da0d9c9ab82791b8634d430b823f0b86013c1058ddd27161d240a093330e1e11fc03151ab86da0d9c31182789ac70dac3aa8e0706d61d548d58d6295430bc417d8aa0a69f15a49a751ab86d603cc3aa9365008a388c25491ab1c654ebe02780669a9b11046a64dbb86d20db42e68dbaa373092c1044db7a37217aa3f2c5eb1b6e1f929d6cd53047a370a9d5c03504114ea638d91b48f431e841fb53a7802246128e1d1c326494e96318921ea747082c944839ea743068c058539f98e60bcc65b539d8d1216f29cdc0e701d236349b28d9aa73301bc0388dc31b6a37ca9cbc2f305f62eea9cac5910c8a15dc2f653938aca15bc2f8539181e60a9a9c7c47b07694e2609480fd2707048c0a853538b9647629a7c5770be94cee2c88644a66b01440335333807e0504989532f8aee191a969c0510282019a6dec36906d6381c9a78dd09b7701e411c4db980de024a6dbc74b041136d61b4836d1b67175c04282389b631f2c3f04daf8b8a0fda6d6cb011b5336a46444dab8eea4b4a6d4c2ef05e633026d3d1c300cd36268e182089ad3276417889dc8e031c043a44d4d8b964752696cdab1ad236b46d78d2d00921e7c6d6858f1b5d34b66c49333082a36b46d78db11b76111c21c8d4d1b6634b46a68da71b1236a415482049a5b369c03887490e36024c06c8d2c9b4f3624997823d1b4d36c699a8db91b5635a46d486a5272136b699a8db9084e36240218589266a36e46d58d691b520aa425784a91b6e36d46de82c30c6236b499d93531b6208343a4879b073e0f5469653359b1236a41549383271e36bc2c48043041a1d243cd933527114e466d682c31b794cd69c78daf266a36ac6b4842b082e35346d98045034a47ba9c7d3351b564dec6b4538b8bd61f943a58206a66b4e0c6d58d691b1236a41548415271636bc0248771086e11146dd8db31a9a161c99a803b236201c49c6c7410e921d148c3871b0fc60fdc049847b0bd54e2e20a93831b1236a41548589008608343a4879b27130e7c1ef8d2ca70f4acc0c153858296019a9bdc58f248936ae6d58dbca6e3142c8ea4dab8d9a07442a9858d1b564dc46d7534780e617141fc4daba6f61d2438d870f270636ac6c4803f26ea35346969347074a10dc2218db31b764d9e03891b49b574d9c6d5537ba706362401f8da9055208342c4937b1b5d4e0e6c4836906ce4d4c9978dad1b4e08f46a6938183520d5a9bdcd89007e36a4154937b264a36242c38dbb265e369c11e8d4d26ff111c9bec6230be54dee6c48da90552082a9bcc1a926ef0da41b38356a6eb16548d44c0586662f1a552cc0505e62a92997cd8926ae4a6c997537387d60e929b8c58d096612b46db8db526df1a249b6c6310c894dae1f593698b1e0e929b3c1411a594d961b4836b26c703fc31e82a6a343163c1f591a0a6c3163c9afc0470f3d490e0249242a6bb0aa410353358b864cd46d3534ba696024a9adc44707511dbe0018005044e1dbc14553539b12092411d9352a6b3334c1798c7aa6af0da41b69340a6ab2f741778bc4a6a736ec6d3929b86d20db494d535183460d429a7c633054136a66d48d88a69b01bc04b533586d20db42df85c1047202146d953318606170c9074da9a66236a499a82ad1b554d2e38b8744a2cf06948b353498c6219329a3c3cf01b201aa9a2cb3f06562cf29a1c36906ce0d4a9a0c07904614cfe2c9844307494cf61b6836704f14cee2649220a67313241f493378b3e0f2a99acdab1b7a0dac1b38ab30d1236dc2dd933507c634b299ac36b06ce30c66188ab705de30e2999c0351a594cc61b4836b054218cc6de532f9b76092c6a6532d8c62489a97fc4ed25fd4cae1b086930fb94ca624b84de8c6f18ec31b53278d261ab2992c03f04094c8e04581e303094c863789256a63f1b2426e531d8cae13a4339531b83ea483298cc1d30a414c5e03f8075089d4c5605281ed03614c4e0339311a386082a987c1710d421472986c6ed0d194c2e05f80c100594c263769302a60f056c349830aa60b07dc8fb530383e21542980c1f50aa94a861a3821f25414bfe094865709894bf629a8c4ea5f71df440a4c4f8666313a97cc5ff0c354bde8bd802d051e0b928e7c0790402473a97ac5e50d614bce09a84de81fb195c33b40f981fa03e40ef52f18bc62a72977c165069a06aa976c6910a4e481a975c1e906721b8c17a8374a5d31b8c348852b252d4b9e1b4816503bd4b9629c8552a5c7059419052e1a5c24b8c678847b19c94b8e23c84831a154b865378a6708ee296a200c1670802147a956c06125594b7e30980cf08d94b76193821f24e14b6e8ba80cf0c26485413252d9861a0ddc96bc77d0f114b5603c85cd0469476e8ed8258a5a71e1c1bc52d18d2e3162967c5910c8d4b36027821aa59701840a952c98baa08da962c10903c2) (q (ReplayFast.packedGroup 6 0x525617682f71775524e07982a2a92306a405740998346046404ac0230151000e04c80030129523e01b806523c7478c3ea548d82ca0c7aa45c43f23b152263fd87eca90f0ce41968bc6a90b10a42188f02a90701e405653b7834a4edaa40d13d22a6108c7b7547f83da06aaa3ec7dd0fee19daa27c0810469506601a944ea717161c9c5476f8c561dba9c6c41b27194e262769388853715f414d43c18cca0f029f4c06f283113a627493e8a79f00c49e7533385724cca97ac6e125e94ab60f392aca3af07c48eb4f498a663d22a2ec59b28b946e601d91b8a86b00fca1a547b8b2217ba998c24326614a1e0af9286a31b14a48c654798b1251e2a36c24528d94ca609882e69c67010c71953078cca4ca2972c333260d4b0e0f892e4880314ec20052a383ca4a8a92cc1f1258547de29d925883e707cc8fb547980860e7aa3bd47706560cfc451547792aa0ccc453547584060804a39c35328e30d6ca37c165064551b603785c3044951ae2858410878315fc2be85f7005a0f0426e546987fe032423451e58cda4792a33c59b0b3a1b6a16ec65905b9519629c893aa8c707c42a75461857239ea891c05b078d3b3676683df07b2448a766cecd07a23b12a2fc1d3039a06b2a2ec5c70b161602a2dc53b093d51662d083c8a8af01640ef5455823e06b2a29c1ed0182077aa28d0c505663f5aa27cd8900c5513631b82a4a89703140ef488183d2054243fc87f11021602a24c1e503d607a44e85447a88e04440858ab4a88f29ec0868b3ea88b182c2c04ca98a6e0fec65485530396073c28f86d108d5510e0fb86f30aa1510603c8236a87f07bc1bf543d8c66191aa1dc1a3245150e62c89408a86f03f43e287f6a86b0ae41055433861e0d62a18c01523094b4e01992d2a85f068c61b542d879e4612a15c1a3023950a63a68708a84f03cc022811ea84b01e411a54238e221e92989c035009e4c4a9adc593008e4d6aa10c0472309507e17a815123c20dd2a0ec2750bdd506e011801302355066120817d012d505e02787f48e3b1e7438e8db8a82b11643d554138ed60a1aa08c62b05a60a22a07c5cd046d50366d892fea81703cc15254098b9a17baa03c03b0411501631980f305820a9295ac5892569500e33987fb0fbd1eae02b859907691bf637e87ab2795500622193ff8b2649129fec0850bae104a9fdc01b01514fe61878352a7ef006c20953f581e6047a953c0bd254d476e05e860323b54fce38b870ca7e31a5c97d928ca7df1ba41b953eda52a1aaa9f5c0f509354fa632b86e705f64f029f3c6a102e20c829f2c33f06662b5294bc6e30d224a5a9f1c0f9243d49860e59260a7c31bb492b421980ae08629efc23d1d2d4e3603885c127194f762cf83c8a35f1c6c8d753db861e48529ecc30f046d4f5e27e920ca7ab19a42c053d38b96103a9e8c5d708214f3e21880d901314f36038842501254f2e03885c12795483e2e18245241d4f2e21283f6a5e719b497952b580860832719c03b006a391a3b7c0ed05620a2c95a820c8dff1bfc2ad82070e821d5c3b58e328dff0a1c3b786ff0e8e08129dbc045276e04829e4c20b04364e068c08742a6df0b0c1b48367034e0d529a4c6310a16489a719c28703fe158400682269bf71624021820a9af31b9c6a7c375278a19da59dcd6f1a760da41b38b3b1a9e37446a98d75007e0acc0738d791bf638cc70393490e82082c2c38e030d12188c8d58357014a4e529a4cd2d0e9a1dac144855f0436013c69a52b58ed61d02719cd3b1bff37446968d7f85a637726bccd531aea0da41b384b1270237fa6a7cb3b1ade34ec69680430b1235e46a78d470566039c6bf8d509c3b4a8c38287869aff0b4c10587410e9a1dac144855f0436013c6924d799afe12d425484af1b0a35e46f78d7c9aff35fc25684b326f238cc70e8e271bdf16349b74d7fa6f235fa6f4c1e5256935c62c4804304112cee69d8b3b1bce35c41628def095a37a43188de38b1a1932617c5910c992cee6b78d3b03a2075c6178d4f03560ac41628d2d16760b4c6a84dcd86d20d9c5d48bab06522c62617cd6f1a7630bc1628de3047637326f1cd3b1ba20ac41b49357278e370a6e6d3571b8536ee0a18066985f0b146174d6d8b9617d2617cc2f1ada37642598dd51ad71a243244c2f9a5a0da41b5836705624f246b584ad1b760b4c6174dbb9b760da41b38de30492371e5d4832b175536ee6dd8dcd1b8e16449a44d6ba6ae35aa9e4c2b106d208ec9e3c30317514f163c888009adf34ec6c98d6f1b1d4dc621f9370a7871b9c9e0c67710021e441bc53bf8dce0de26b7cd6f1a95364616183549adf36441b48367277a359c25a8d6ea77b0da41b381a306ad36466c68d2d05a60da41b583671b224d5c6c5830318de0cf45dc4c2f985a30bc1938ba6a76b01149d9c0f502354ec62b38da38aee191259dc36906d60d9c6168c2f06522cea6cdc58d0c89358e383879c9ab3157c1444d3ba6ca34ec6c98d9b1ac6368c1608d589c4710540584d6fa702367a6b1c36906d60a843198da29ab312b46b34d3ba6ca09ec69d85830b1237dc6de8e07058218cc6ba84a7276637ea69dd3651ac64ec469d8d6f1ab212b46a34d6f9ade388c9da53bb802a008c0564e23a6ca388a9dcc5c30bd5388e25984ad1c361a2471153b5a6ca12b4711858d1bbf18cc3224d6f9ade) (ReplayFast.packedGroup 6 0x50c7d456018dd2186a949c6e9252557fe04e80a322f546be11e91aeabfb07340ec80e2abf7162c2f855f982162a4aafbc38d07160fb25aac69302b62d52a94c69102ba14b42834b55aa521ab2543cb5505de2a1a638c1e903ca2a1a56fcadf05de31c2185c421096d0b7616e81bd06154bae97595f5a78a19e2af9c0570435493e299924eabdf57bc4fa833314795656aca929eabe348ac2c052638a72498aabcc3452af157be195833f13e557b60f481e113e957ae2e385ecabd3046c16255e78792137aaead5d515c103fe07f849eabcb3ac41ea90e6abc7578caf28a4f05f22772af2c2f505ee27aaaf1c939144a0bec4eb54d9a9b215526b4c65905e235e251dca3b1ad20bec1798a349477293c4f582ef147557860e58552abbf1b9c3728a4cabbb07c42aa4d899b12019aaedce7707b240d2aecc017004a02aaaebc3bd00b9575617c8c38aba7073417355d1852218faae7c71b012529de53d82f114ed2b1656a82f1158921aeac482f110d503de07b94e886eb1ba41ba55cd8dce0dd216dc12705b5572e2d083ccab93108c7e855c7818a11a29accad105e22ba2646cc8d26b1571601a91c50409570e65a8cf105f62bd2ae0d32925ed56fe0bc8002ab7b2bc42728af6ab7713c427784e3161d56e62c69558ab6f163caac54bfa97e310aadac5a1078956ce00f801b002245ec02e4c818252049c640429ba6520a6aad8c9bd133e11c44d655af92e625ec2388976ab5b0bec17b8ab6ab57162caac55a98b0a523aab7c5732add569e2e7840eab4b011c05455a380b20f22ad0c5d10469567e04081deab3b062c058559b8022006c0585599808a02c4011811aab2f0a54a5b558d85e65632ac9c20104062604a5b8954aafb0becac94725aafa1c92acacc7d264d564e27987c0ab23006c1e455798d2214b40ae9578a4fb4c3c93c927cab1f174411955438252195c27982f92a8554660479518ab1b1b7c0f084f3021655daac5c64922bd52361a682952919562643982f31285561e2478fd4ab0b0bac5dd5583803e0f22ac0c1e5067e35e2abfd3c52aa5558e36f9562aafb0574382557b8ae215dc30a555d8a8a4a1c34b955c8f83042c0f4833f0a660dc43c5878f0e4e1cd43e05579830649cc9095577824e19649c1557585ea24e2ab9c1cd09b54b0614a92c08c8f191c8b4544f863a513c18f5571aad60b92a95c5332a5555be2bc8614aadb13f4980556b83a60c8aab4c3b909ad559e2e385eeaacb05941a6828d063d532e10182e28f83532c0a844bb89e64bfc25d87c10f8d558e99586930666558640386aaaabf150c8c686912abb1f3c40a555b8a664b94199815b253955662cd85bca88b183ca225557852a0c7aaaac33f1655554e36f86769fbf3f7c2528fd0aaa3006401380b0aa9f14f492b554da316046aaa5c345163d5526320930caa8f05c41ab412382462202aa2d54517d213c454f554589e613bc5495543821a4e0aaa0c045023554fe14882e2aa7b136c26b8133079154ee5e982ef17794e5e1c8838d09ad4d569cb9354aa73080c1c8863d0b0154de47888f30b01543614882e48d6b138c2778bfa8cfb5434545811114e119e633e86b50cf154d619595338d261aaaa2ac4dd28aa135aa98c07d046954be90f8520aa5b1a440ae952b8d5654a69398182aa4f1df439d43098d260c22a85c7fb0fce542aa92d52505f60bdc545552595220be45d554eb8dbe53aaa91c08f068e042ca8b55218216061aa8fd4f10ced54763bd92a0a7074e0c33b551b861e08ca9f8c54127e154661a086df2a2f17a429a818724e61ac2a8ac08b1641483627b920caa270a348d6551182561312a87c10b021a2d2aa86c10b021a2c629f8c36327e15336a668e7aaa171aa435d8676aa130d2415382caaa0f529c10c55058aa6072c28e5503891e1312a80c4f309e233c2646c2fb05de3232a7fc47708fa2faaa2ac12f093d058e011816328a953f60e982e4a9f7049c16e54f980ca1be638586f8a9ef147c28c816b243d53d68f08880a9e7195c26354f18fce1fe2a28d451207153be1b8929525614c469888062a9db0b2c1498356a9d714bc35854e981f6077aa72c0c529c9467e32c8127233d539e17a82ef174d539603b807b28961344234516fa2de3d0479b84211e71538e3529102a9c304d417354df8ff619caa6ec4ef0cf9536e518847918bd1c0e02187028433166410c54d9839a1372a6bc1cd0aa953562418477142152b607d94aca9a7079419f8370a9a31f3c3c447038e0651e28d7c03b235e36e2001c03b235e000aa67c15d18ce4ac2a66ce6305663a7a0c4c30f0595061e0c381b70311532e0de8182a993201c35454c795da32b417d8cdca98b0c3c1ab54c3996a320c1778af4a98306a41ad54bf95d20be466954bda0220f7c73554ab80ee52aaa5dc1a908955216a42903108563c22a5cd4b907c60f7473754b99cee0f7c81754b782e20c8a8cec659233a4ab2a5ac04f291d353e0f48d4ea96704342798fe6a963487c28e54af82e2059c1ac44d180b613441e554ad86220a92a4ac70900c94fee00893fa978b52545e282e917b95276808949d1cd552ae0c880a8a95310843ea4099808a0262a53c7530f460edaa52c077032202c2a51c53d06b5528673d83d52071527e5f482fb17a552761ea9012a9370bc45465499806639baa4bc315046d)))) (q (q (ReplayFast.packedGroup 6 0xfcc3d486fb2d8e37c48c256c7816238242c796c6ad9315142a0918707e60fd42e080711c6e4dfc6b256c7809250b2711c0b11c120124b639401086e38dc1d38e231b4a1d0c8dc96c91ac957c62c7879e87430e2c1d095f0ad8f38d40588e0900925b1c71794632766128c71256c78162490c70453ff8de21532711c3cf016238242a285430df637c61f38d451c2201441d947998092164c21c879e883310643cc8e18883302c4704841b083237c23ccce230f323592711c0b11c1210c42178df19c6e500471a4799882a02c4704807b0f32069471a842d27fe38da3ccc0b11c12012471140b19b4a3514b63858901621c0c3cc80d301b237c46b247998a8a1e62058c4171c3210ac21384291aca38d471b8045034a02c23ccd4790f32121ab64c1a523dd37c6b6396c927460aa46f856c9882a109cb6480ae9be302641a18df0ad93069471a56c787be0f8c70492431c5d5b163158288ad8717041fc56c180620192a09c43923a51bfe16982050dfe1d042b09412a7a30dac33186daa33b13d48ce45ad810a4f422d2c5ad0b4a1602b5fc6f10c0e154c0e7846caa2b005c01280acaa0f0234a8a53738cd21372964c31725914c9625f9506a53b056c94e929e98fb110c9b946358c7218d436d410580c6041499247b783c2078c4f0430d98fa0c323ccc7b70f315af6317862d0db55aee0f1834701120612b5cc6910a4e1a9ab5bc1eb2d6b0cf41bb56b3822a045c91c481f817a207a6f0cde103bd5ac62c585bca36f042c2738151236e131232fc65f0cba1602956c1eb05de499c95656af8b9a5102b56c6ef2d4d5aae32b84ed0cf54f361dc880503b211b28d2d3cd234a4f2ab54c657278553ce09484ed29e54b6e96d8278ad4f0d3ca1f52cb83ce4b2a035d1e12c1901a60128410800301ac0008068ad4b0d3497156a38dda13f42a656a1808e5a7e2c79184ad3715bc2bb969aad3b045c05381b2ad37127c00e83c8ad33172c20956978b461b6ab4ad4670b79307e2ff8601183d5a4e2c99184abcb579487754dba9b63124513847714553126241847b1891536ea6d8c4c878f01641e35691a60a09e2b47c1eb06ed5a3636491fead1707acafa47218aea15b42de40dd83d61c8406e4da38b22368c2f75689871e0e2c2bc856b0bde112ab43c5710b795a1630087dcad0714f4a3155838aea560ab40d67f175a0ce45e9567f86860cf461c567da47209e246ec8dd11be00b2b3dc693037159e62b2856f0bdd59de1e5805908d559d630c86a6a793078c1a38089299d4b6617a82ef27910e9e02483a6837f17242f741b9864e087c37486010ec609640dc81bf25b11d8e3b187610efa1e1c18681b7249559ce3768554ace307e402787018e020812b37c593088617b27b0c38d1ec159b65b4833319254ed60d293b4ac5b176cb1655ed83ce57b2ad5c61d2b555436333950caa7f199ca9f54fb85e653eaacbc69b2b2d4b0635092c0a373161c8dc556d8dda55b2a46c69b291959ae33694e0a60f04bc98344018d3a1002b34c43108363ce27b0c5a10b013d467b084290862106c7a85667acce10a42188f36accf43942158f40accb092c7fd56638836437238ec71d073d586e780961aa3df10fc8f74f219e42092c1228ffe9e433c8411f8f02acc3270c24789c89e0359847804f619ec21074215912c9ec33d6420b8f60acc3093412182491df93c06b2a8f01047e3c7ab2ac24b2ca9166e2cd8614a3cb0ee48f2565fa45e12cc2528fe0acbb054c8f08370ac4f589cb2e5657acae40241208f0aacaf091c11d8f28a747162402193a2ac8f591c7c240b180f611040585653acae594ab2ecb7316ee11cc5b8565b83ea47a2b26d64d2c19422e2e085c32115596680d8f41047a4242b2ac245049a3ff271fd6551c7d595e7929005048a3c1ab2ac2450496399ab29d0ad1ece08f48234c358f2630d4a365651809e5712b27c11b059559363f99600ac97030c07144e983d213a26d7c0731b5d3df67be8f70ab9f129c25891588eb7573c3ad52b5894a410a7fac04f00a23fd2944d2b5251251e2b03c2cf2c0e0b1ab24d0e7095a43ea405c05703f601cc4054ed99cc63b242568ed89efb50547be5647895a410ab22c4292b511e9e3d383f6a833013ca0c562586525892b21c60b23aa571a71fce3f047e38eab20c2f115994f7e72693df1cf158fe02791c49e4b08fc792563d809e58ee2c391c4ac733e040a09016a38b00d48e2820a9f9f3f3c0a090e0ac6f40c4851823b221558d62528ed8ac6708ec88d5071a27a457c252915a9e2b01440278f148c7b0144027907081ff18f407f5631807e3962b17c587041558b62c291e6ac573a2c11f8e6aac53421c11f9010ab772bb42798cdc99d756ec6755355a6aa2a42b13d62708fa2a1ab13cb7f08e22e1ab12c15b1bd1588e1798c76a9374d54a4d8a9eac433d0420e90f2ac3f33045b38ae3197e31d4372810b03c20bccabb4a8788ee2dea53bca77150d58760f482fb2c19586e7a5909f047a4092afac6e72bea0de2b0cc0f90935585e2c3941694ef0bec53b561585e20bec5685613802e009405855bd83ea038a675d5bd09e6139c675549fa93e2a4ab08c1e903ca29f2b07c589296958363748378ac171624381558985e20bec565486b90d60becac4560983d2053ab03c0f302355226a44861aac0b0bec1788868ac07) (ReplayFast.packedGroup 6 0x548e19291f8a9e355f45855323997655f457d4b8b8a82150c5c58ca916f935de317863122f135263cf8f5099cf02c46c18431085235249ba8d76988b204c3c8837697f7387c2568e0496eb0f0c35f81c303761ae42a18b7517f647ac2a695dd26022e3c059852307861afc0e186b90a8632a46738afb15062b9c4f2833f188a4c8a673c3c30d7e070c0dd86b90a86339c5be89fd090216d45c64ce79ba60cfc1a38bd8971f2c3c6679455171d2fee2a0854309fa343c65492c319fe150c5c78b0f0d72548c5fd4b75878602c45ba8ce6900b201427f4b759952134c5ba868909fd2dd696186bf038606ec35c854323d634dc6588b7515e2515619f8dd299cf0f0c2a085431a1e339c402930114d2120c2db8d0c9c6f10f46b643c3878607740e780b11c6e5af42aa84f91b3550462158d60a6bb0de47b0d3c50ce938de1e181d901621b5423284dd0d121b541e181d908ca02c426e860709ee56e2718c34f04f138062b6857f0c8937166e28e01085238c2690cd1b085234826fac46b1bea5b2430395eb2ae538be13889f89bf353c43394dd38a6631149274dc5884e10b47024d95ad7a366a269c59507490f0e1e184d3100a366c05848058d1202c2269c3c3016213dc34480b109a65af430395b889a718c431986270a82150c1b3836b1a5a347468b80ed09221ef468c8773158e5042202c9e709062c421e1c0b1080a0f0c36a84d30c62535c26d44d38daa4e5c30580b128aa0ee42698595230a005c7b044d3816236542c6944487871014058846b08da134c1dc83c3100a36542c6838f0b020ff471b4d958a8234dc4cb4805871e16548c283a5002e38ba202c0b1100a11ac23683fb07725b2c1d2840527aa134c2a6850b25064cea269d6bd0c62374a202c80508d60fec23683b92d960e9420280b10852134a202c46d07860ee4235840507f60e3c0588d951b8a1604b638dd38c5a076c26d4dc59a6e26326cac50b0a99134e23583fb08da0ee41d283c3071e346c6fe96bd2d8e2f441018dc51b2a374c11f858726ba37e426985150db54d7668d96bd0a82150c251862b01da380424885110f7a1b6c3a5866126ba192ab65c58d01614f567028e2b094a12bc70f850b1c612016058858d01624f5431886d5272e182c30788050b015b2605885910b2a57666fa95739c2e105c70253d58daa55cc9ea48058c0e1b5400b8805082a1e7c98095dd0aaa57640e695eb09ba117c7a84805a9ae181c36a8805195226a44c693010906212ab63cdf10db611ac33284050b015a561f383a49beb106c2148df4a79b1b2c36493ccaa7b1bc437685bc9a7f070c0dd854319762df457d833f25464acc927416b82d600b2249c4930cca54f269bcd371bfa0f7c69f4d3787c60f7469b55738da2117c98cd31909b550b60ea84610a414f5626c84d703b21b54236519d85e64672941d6730cc255ca034c0690b0102ce8f585430a82332caee8b8b067e4a0c059878925454a0e2a085431616070c0dd924e87770eec307846ca34b0cfc0458de89c6f577429f854c9c6b19849864e2f87fa1602712c46708d21b54711c1d909bd2ede23384690da22eda70cd38d236138460b892829c13187caac4df18d321a742c04da585f60cac6bc4c798c0e11aa4bec38f0a82150c6d282f305f625f461f8ccb18f21014a8682e70cd616026f2c5430a8a1bb427e925719be11fc5314dbfacf25ac26d2c6c30376071435c93829b0f03142364d65809246126a2c6350931348e2cf83c499b3005c014811a99af1bb42a64c7d8c0e47ea3dcc66527a91ed600e811a8f531184ad146fb80f602b22acc2a927450fce27b91ea8767069461b40b1876602c46c383f31c1210ac2138429082e359471a8e371c32172c9b884ad1c490fce1d984150162361c2c793611aca10c421783f31c6e38d47128c7d094e38ba1fac0d92d810fce1d98415086210742178e371c3238d42e5946b00261e7a1d9cd451bca0ecc70486fb0162361c2a2854100660fd424284870c2e03646b28da505721ea43d787b50e161d0ca1a962f0ab238dc1f994131c311ed60a0803300ce013c6df43f58f721c443d991871bca02c46c3814100660ecc70486fb0a8a1504969800100ce384406c800707ce35941fa928b087638623d4c74b0e2200cc15c962f25a638dc70883e726b51e5e03a807b08d5188603285838e221ee21d9c0b11b0e12cc71785830df615142a183e91c22351402883b30dee1e54a3c8da48b0702c46c380410df61e5c71786210b060e7c3ce874b1b4a50d46f24797816212cc6c346218162361c31084b51c6918860588d870df612b47128d230a8a15042a186210f2a1e5c37b87b5090a185c3d48cd71c22132429b8ce699af150c1db8dbe8f5315042a18cd919ae14342a384f92d2918860588d870df612b471280411a4615142a091f1073e38dc2ac8621087a112470c8d6507e61ea43da848701b23512310c5410a86336466b850d0a8e13e426586212d291bee37d8e0907be351237dc3cf0162361c2a28d4507b20f8c0198e111c5e163c2cf91850022011c1e58d651b4a132406c8e2509564da471a8443086e38dc70c841984964692058c0b11c1201242c7942d0162382420c8e231c325b243d98545090e1bec71b80b11c124dfc6a280d91ac91bee0588e090b1e388c70c8419009215142a085430b82)) (q (ReplayFast.packedGroup 6 0xf0c29c854b0162150c35c81bb0386151435f86c30166124c26984e102de2e2c6ef827716122b9464a91ad159909de05885430d7206ec0e185450d7e02cc1e185390926134c0b78b8b0c8a1924a2a8dd3064a4b04b36416f878602c42a186b90376070c2a286bf0166124c269854706ce298c5ba86450aee5af413b816e94c755cc57c416f8bea02bc0b7427784da09dcabd454b8a861ae40dd81c30a8a1afc05983c30926337c5c18cf308fa11fc6828a63171e09dc661449389ee2e0c581957328aa330a1e1c0b109260f0c53485370a9529a62ca854f0a9a072c376936d16a5152e1e18c67016615142a1854b16d62e0a2a5c0b1092616541e1879f002602cc2a5855514d61b2436385770c62103c98c454b892602c42ca83c30f3e005c00984d326ea148c9208c67071647ac05986bf0a8a070c0dd86b9039607340e881f50a9648ac5fd8ccb14d22e1a665cdf127a61484318933b0b0219842e386da97f72a044f18ae515f20cfc04587bc8787124c05883c30d7206ec0e185410a8a1afc05985431a06332c92084d319ea4dd48f58cc517f659cc9068b05272a29a2665d1eb199a3312249d1eb01661afc2a28541038606ec35c85431a6e124c6818cc519c20f0c5fd9673241a332c666c53d170a51545824ccb816602c42a2854119ea4e54aec84150166102c8ef85cb02dd2fee58281f128aa2e121e1c545016615048f58cc50a9a2c1437683c31a11124e058858d09252e2e05986bf0a8a070c0dd86b90a6e2e2c5bac0b10b22159c05996c9291605ba249cc671a6e02cc05885450a86124c2b88a6b039a2dd45c1922b16e52dd68f580b30d7e15140e181bb0d722dac9158caf28aa2bba5b5d1eb01661afc2a281c303761ae42a18bfa8927319c8f580b30d7e15140e181bb0d72150c5ba849316d5319e29c9462892702c431686310c5e15dc8f580b30d7e15140e181bb0d724a0c26d849303a6073490685210a3a14e429b948b272a05bc5c3cb8b16f52dd68f580b301621afc2a281c303761ae453581f116ea22cc43d945512f12dd62a186b90376070c2a286bf016202cc5ba83911be216042a186b90376070c2a286bf016202cc5ba8a6b03a247ac32286ed0a9a142c29b8b87171657642e386db0cc22fee6618b8fa8aa2c0a5c5ccb928aa2be25c3c6ed03e207d40e880b30a8a150c5c189fb16f6198424086db0c0a2e1a5baca6b03e247ac322928316d7330c581945517052d4e28e86c70a9929aeb39864482df29aca088e0482d705bc0b54b0ba30a2b2e00893dc9507042c279938294d710c42148d5494d3339c53484311a4e050c6ae4a699c56050c6a149fd988a1aa23decc670d550f0e17d86c303761ae49ae40b3878602cc05886ed2d9619123b9c1f50a9d0f0e05986f30dda1ef43b983c292fb1aac94a95cc8787150c2a08d0f19962c2c1e184f30d8606ec35c93c08f7b02cc36386cb016218c44be83fb0f7a4c3c8bc851d0396075423685690d921b0c0dd86ed0de21bcc2a791d109c229a46e289fd14fe2d6c5b38da5170127f64fe94e109c2587c35f81c303761ae419f8a6b1506374c5804a8389c21b0c64a4a6b991255f45654a6987ca134a4fec54319fe4c8c5be47bd8166151c3de497d88ce50b423547bd8ee602cc05885230c6215a42bb86cb03861ae42a186f10de632a429c85ed12fa119c23680c50f7a333467e8b8d234a29aa3dec6bf03761ae42a187bd16fa32ec19f8377252a481a3dec0b10bc61ef24becca9016602c437886ed0de61dcc31886cb0d8e50b423585770ad217b429c80b10c621afc0e181bb0d72150c5c787bd0aee15a42f680b10c6225f44fe84f31bfa10a469f49fd8a862a0c5fd8afa92fb15a4b4a47bda7aa38ac70f9241094e360a3b9c0b3016218c42b485710d961b243b983b92a791dce711846c878715042a18ccb05f62c2a059c0b116ea19c4b6586450c5a18c431786271bbe192415483c30d861afc2a086b90a8602cc65492c312fa2e2c2978a690c0e57ac5c685e309021a9c70f8dd713fa203407693010ff612442708a830cee1ef417987732d8929a696186c30d72150c36d91c906ce0dac0e88b5d16d62d4c2aa953505e2138440687fb2aa525f60588b750ce25b2c322862d0c6218bc3138ddf0c920aa42a0854312fa1b6c6968d1d1a2e03b424887bd0ee60a241698d1892fb02cc65480b116ea19c4b6586450c6218bc32482a90786150c3038a690aaa47ac98081cb039a14849918cfb09e6042c4be4cfb961a12044f24a6996ea19c41e18a6909fd3256178958094d329a40598ca90c0e5b2caf580b116ea19c432286310c920f0c35f81c303761ae42a195b919f655f46e9832506664b0464a4cfb87d62fea534c0b319522dd41e186bf038606ec35c8543264655cc57d40b3878602cc20a91ff17160f0c5ba86bf0a82070c0dd86b90a8653c46659573161502ce0588b750ce25b2c3228577078615042a18cfb1a2a134c3cf80b30026011c1f284112cb6119c53486070902343268ac5410786150c67d80b116ea19c4b6586450c5a18bc2bb8d610c0e1b6c0ee8d211a3637d46a6842b1a2935862a0854319f602c468693950bc6381421584171ac2475470b4bfb8d7e070c0dd86b90a862b9c586833f0bc62feca9555b98d7e070c0dd86b90a8655cc57d8b0d090209c44f255739ba6) (q (ReplayFast.packedGroup 6 0x3e9bb836d06d236cc7098d2d26ae356c68b8d7d001e108468f81db03ba0d740e881d702ea06b46f082d308a6014c1258d9c80a70abc16980e700e200f421085c10b0a0e0c0fd80970e261c643b591870ac61bd4391877903fe0fe49e586950c520154029811302be180c09f83891011003e1b683691b66345c6be80e726ae356c70984210bb60e4c69685991c1a08449bb800f042a084c229400f86da0da46d98e1300e200f421085c10b0a0e0c69681fb001e1e743d784ad073e0fe49e58e1b079e140422b969b0465114e1b5836d0a7a301a108cd7d1ab634b40e881d706d60db422981ad1c4e05e4599821116a1345e71686d303ae4dbc28f8e27265a12a470d4d159c2629ac6ad4d0f85a63782686c27d2169342631b82a69a0f15a42f64d05a316047a188c311054d340e0fa807b23f61b2c36c860f29ca4c0267ecc8d162933ee0e9831e99eb1b8c0ae852d1bd1339e27e91ea99c31a6caab4cdf8a464c12666c34b23f10b7619682dc99971bbca1f4cc38462324e03e959e98ef143424c4c2d9f6e12b48724a6b8b0e29aa5fdd6491f712f1e5c28f6f08523d6a4bac97712ea00b243cc87910ee00b25ddc2bd235a13fa5cacb952aea2c025cac2f705f62ae25c7c1e924cd2e2e20a838b0ec63d425c4c42f085a3d625c3c0ed2d892e16215843122792e0e2d485b10b012dd62bd856d0be92dce5b98f37082e3ce25b9c42b083a43725b5cf0904763c9a5a9c44d2d3211523bac4290ee92c161268efe96070cf41958bca8f4f1e9c9aa4acda1860acc7e94a8f894a3d92541d0e121ee12b47d94a81886210a47aa4a6b8076092c70c4a698bc617a45ff49fb93f633fc2738b0093f713942798afa91a3444422c91128d7f116435f48cb8af615b42f647638af215ac2f6473f8ade159c2de4701840209922cbc36b025a53a4147c66305c90a2614782e082471b9c09481232d5503ae79090a3206208f47ac400b807608143a0875728da09542e185870e8a1f8c3b5874d0e9607ec8d793b903c61b84075821b00160154534873e81d7157c2cb82890fc203ac0e443898dc61b7c17f420fa41e1d5c3a091b881d3364c547838901d21d8c9cc803b0e0235d46de8d2d06d60acc468820f174d1c066c9876300764e641c480e9151e34b41b4836b24ea3744468820f15062e9a107c1fb050609f410788cb0e0123461b5836d172a09f45cb4763871203a4547836906ce354c69d8b3b26ae37446e1830326a2379a1c4c6cd03a229ac5818de71aa64de42a940e9951e03a46e883891aa62cec9ab8a811b850e261548d93007608149cc836706d60e245dd836d172e03a46e88a8f1b260da43a08745230e1f8c46880e71aea2b346e19215253608cc6f98e030b7e27ec2c393cb2d8617ac953832b0d221d8a566c0e91ba22a3c540c3031502379a468cd9300764e641b5838911a20aa45668d2c871337fc074c0e91aea0b0470340e986d60da49b18df70712364c69d803b27320aa469680e9159b59c469a4a8f959a0da45828367178e37741778a8e960b34b45818d3b1afe3742566c36906d62ee45818d3b16762b346e84b039b26021c12593ad2536380a566c36b06d22ee45358de715020dac1b48d93185a2a0e1568ddc95030b0c7034a6b9b26092411d8e032536370a534c6291011298e2c38db7237127ee1b4921526ae37cc2128d52900b0bbc54e47a786de526a3bac42b084e3daa392c7251fca44d425691548e4b3f7c25984a7226107f60fe806f0de91c0e06c91ae8d872d343ea46bf882e1e9ca3c46b98b9a18462c586230bdd152e37182f706e21e2ca858788892b3e9c25690ca892716241f0870285bb0bb413e86590d261b7c16e87f70ce90b763ba877b05b90f0e35486bd0c3509de0b381f10a7206ba0e2c5270fe1070e33084d683771f3c3e3416f8e4a0542059c36d0c221b6a058c5430d7207140dd81c30a82151435f86c301660f0c0b78d0309f22c1468480b1170a2a0c17d9573198902c62a2816f016615041e185431a0613e4058864904ee33141bac34f23f109de1e185430a8202cc2a2816f1a0613e46848b0509c206ec2a5416f8786138405986c30a8a06ec0e286b90a8605bc29b930504ee13dc27e8cc31a0e2c0c17d8a83270619dc5c18103100207c4a328167035e1e44682832506e909de0b78537260a0f0c05980b10d8615140dd81c50d7209dc27c849315ca332424a8b691506042c17c82f3187a31dc8d69513057e0b0464983331ae512560b78537078609dc27c80b11aee366a249c3c304ee13e40b78537260a02c424981f128ca4b0c0b38d771c021b1c36691150a3a191424a84cd0b2a16440ef8455014e0294b3e4493878609dc27c80b30d7e15140e181bb0d72124c5c494551611124e1e1816f0a6e138405985450376124c540854b85f657d2249c3c309f2138405980b10c921b0c35f8545038606ec35c9455067e32542998acd1bda0afc8d64277900a0f0a0b7c16f04ee02cc058849303e24b0c0b38d770c921b1c28f86450ace476492c82c30359124e0b78277260a0f0c05980b10d7e15140e181bb0d72150c24984d30a9637145c3454b8b224e5432286f10c5e18c4a824277878602cc2a2854309f23794679416f878602c434485430d7206ec0e185450d7e02cc1e18539092605bc5b98b7b2c4e11fc13a89fa82df) (ReplayFast.packedGroup 6 0x21cc6de897b02ea00ac00c838d07224c8498d956d0a6e13e44b9811b130625fc08583b12b0d35f66e287631b7a35f44228dc9131655b4ad74dc99b8a1d8c6de897b1b920e441c78e1112ae220c48186030a8a25dc29a8d752ac535f66e287631b7a35f44bd4dc992ee05d423a8473108a261c29f93209b8b25dc0ba838b071e370eaa88f509b7b0e341c78d269ab7571c4bd488384d2356a437c8831c2221ba6dac38f0722256470889989b4b4bcc4a34d9d8bca4c9a6c9c83d25e6214a6c8c5e52cb1356e1338d5a9b07228497988b69aff1f5c39b924f10e535f623a89769aeb0e341c886590cae35ce4a192f312fd356e1358d5a9adb14dc4c18691256e22a40ae85230bb6236c1a396bb0e6a20443574d61a56e009c1c58019071e02a42264d5d822254aa6adc8451a7e25ec23d89869aab14e469a4d538cc213e49cb4d3f8c2634fa6a1c9570d2238444c14d3f871a0e3c067846e9a7b0e341c7860708dd34deaf091149a6b059c88a4d278c0e119a690d2b72d11347e3318d1d851a0b8a147c28d051d346e13582349a331a448c686df0f9a558268bc161022a06ba68ac4f32aed343e09487270f92220425584c2831306241674c7ba8b606b2619d03321ce0ae47e945158db614540d54c0786564c9a5dcc1f52ce52d362e385c90db52cf615a911c95a3543c542811115812b360d294628f5f159c997476f8dda577238cc7190ede0bbc1758c428ee340bc82084ad1f010eb606483ac8edf2b041748ae88e4744747e484b322191c666198ad105ea31ea37fcfeb0966457a369ca8f1ed11a560d381208c5310ac01e839e8ac310c47894551807a2d3224bc44126a5114e03880928867377c162440980820e7a1dfc42921f904be1c683bf025e136c24b858087f3105c2158f5e875b10242354389887a47421c1c80323590d7637684f926010c1e18186ac860b1a9c181d1f30c350a2e56690328503142c07f427f8d3e0c8a113c14b2669085602793848427541c50642118ba6144420841ff810a175c11a41ab8c6a127a0bdc5710ad216f209fc50b093d044e08982b3057642fa089cfc905623e9a02ac15b06660612007c52d299d002e0058deb001e4d0a005c00b01d207440eb832500aa35f4716813f022605dc0bd8d5b26ea389a09fc1af26ea06aa089c113001e0da41b38b3d167e0c9c6e6411380aa35f415d8d9c81cf4d1419c832d16ad01566ce8369001e0dac93a8dd5001603a40248e2d0b2a490420a80e71c4e50049ba83ad1c52356c709858700760152073c6cd03a2148c2a8400f801e07443668550801f38b40078dd50552002c074836906d64dd42ca86331ab60a9c6ce80150ee20eb47148a6b1c25003e0078d9c81cb45fc166400f85520da41b6800f1b924a6c6d993571a2a38a2007c00f1bd6039469681db06d207740e881d706d60c0c6878bb881cb092411d813f1c51003e00782c31c59003e00580e901ca38a42c9800f070e384c21c8d6c801f003c6ad8d9d01ca38a494d8dc9047a01bc6be80e7007e0aa469696711a7903960078d5b1b3a0da41b6824b02263724118801301c9044e6ce82a9001e356c69e91b10e921c6c3c9400f801603a4023800f01cb09ec00580e903b607740e881d706d60d9c6f082cb0f4e16542dd9184801f4d5c6e48d9d001603a411f937f1c51002e1c98e2d001e002c6ad8b3b0586014a005c00f00160aa49a1400b801638a4007929b1b92367411e8e2d0086162410687490e3603947138433096a4d346be8175022503966ce800b1c524a6c6e4823d0b12010c10687490f361c6c3a091871c5a03942118daf1b7211e41cf40e58b2238dc709400f9c5a36740078dd5008616240058e291bd608440ff813f0562091c10687410ed61d5c0378303044e1dbc90285611c36384c14586310a16039424f42119b3a003c6ea8deb0562002c71480431a5a076c0ee81d103ae0db46ad92d51b920c0c11d86ff1bc107fe7138d9d001e37541588e2d0086162436981d7048e10cc10684a9096a1d2470d8d7d0e364cb49f4851f1b6a372209fd29b1b91014e1b4836726a1003e00783931a76002c71481db03ba1b340e881d706d61b5c1b3929b1b923784346823d0f4d003e9b28e1b06d25014007400b86d238b40058dd526ca501470d800f895a35f2005cd9d00161d5c3a0800f1b921614021823f00a60832005cd9d0016021c1c98b3b027e068c0d28deb0d4a389a09fc00f1b921614021800b010e0e4c59d8e2d047e044c6f583030d4a1dbc9028e271c364d24709411386d20d9c6c840538016021c1c98b3b06d20d9c15482b126a237aa005c00f1b92170c2c283831a5a356c21a803d048a01bc6ce800b02ea4d34389871b0eae1d24907946d027e0832005c00f1b92356c6ce80531bd601bc122803d086a170c2c283831a3e34b40ed81dd06ba07440eb81130eae483ca368305060e095c09f91b10e921c6c04b8de105a6002a09fc1fb050209fc2b182130de9044e1b483670e820834154835480a74cc415887570e8246c2007c00f007a4d5c6ad400f801e37ac1b683691b66384c2108e2d0b0a014c9ab8d5b1b3a0156038824d0b820ac48d887410e92461c38d83f9012e1404199932d0ede386a029c00f1bd60db41b48db31c2635f4073935708420e0c69681fb1ab609340388177012e1c4c37a804f1a79))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c2b580270af20e2c00c838f11c5242e0548dc491c709cc2f782710152113a409c6930a661df44cf86df06661aac40388130ef61e44951888312164a84471499f82ea370a37cc6f900cd25be372919c923f07a4b0648f3871a0e3c2fc85ff08ce22d23f0c6e5071a0e444c187e10cae19646d289a49187123ca88488f8bfe180c48d485f871a0e4432b86591be51df62be856b11e61df44d688c30a6e19144e5888f10be2712461d3211ac1223e479877d135a4adc4618dbd137a138c015838b00320e3c447811b0216240c27b899f123e0f4422c8fcc923f0e347eb485f91e61df44d692b7118636f44de848f10be247c085888e923f0e341c783911fb211647ea485f91e61df44d692b71afd1df64798dbd137a15f42b5838f0722217c98d89cf072a267c27b89c5123e35544e5864507e21df248fc8f3139e0e544cf888f1186078442f9321082a0e3c1c8853f1c2225bc199815b123d273e4e789cb1aaa370a48fc8f31b7a26f4137891f017a0d9498d854509ee223c4e28ac3249d273e479885f263610546de89bd07160e3c1c883f1225256c424789ce90bf23cc6de89bd08ea217a4e7c4f7138923ce47989ad139e0e341c78deb2b8e11cc4de4deb91e626b470f89ce91e7386c20a8deb11e60d1c70d85371396384c20a8deb139e15ac2bc838b071e23cc2f785e5089e021c00781e1111d386eb448e1a9c3f120442f4e1b8afa15ac32289ad139e1d8c29785e322c138664a28061107923fe1b0836511fd20ae0f081e71055385e1a58d209c271b8436f89ce9c1b150c2a089be90df0e3c1c8886e9b8710542b5857907160e3c2fa8dc29c0f0d2414682c89c0b0d241798cfb129d380e19992349bff0e341c8894b25e626c26c9c38d0722364a6fec8c3113222ec45f8d8306ca1a44b424d83871a0e4432b86591b0537de27183f89beb138c1c68391271255dc6f9c9bf25e6253a6f6c6e1189d379e19f8cf49baf439c25290fa89c7138c6eb4b8b871e2e2a271cde709ce138c43a4de789ca16ec6f34dd789c2375c2be856b0af215cc43f84f309e227142dd89949bd7230c29e89ac9bcf139c4474de5a70e5a3a6f0c6c90aa937760158021004e0064431853d10f1375e9cb86c9071a0e44a6b84d89bab18044dc4dd1a03a424c11e8f42830707940ae81829b9b1a4437186aa9b934b5c9724dc58bde113a6dac0891bd135fe0158019023535f612590208da71b4c7aa4d7584963cf25c3c66305c51db6169876d170d35b63a689568edb1db48c089569a43059418d49439c2214fa3f2c3bf21c11a5601a85870fc90fe61c5838d1d9a0e341c78695055234846be894327460fe420b914087f316249d18415004e00641c78051238a034c1fc49439a421a541c78943082e40ea4a1c38f207657dc6be8d6d128533ee14682e305c21b3c67d4d6d931e0e341c790351aea411c02884592b52264c8ba8dbd1ad935f61548d7d274639da6bec38f082e3b4a6bac38d206a0e3c81d84491e0e116406c89932b8e21221fcc0ad07f134861c5869521c20e2cafb802b0042009c2bc80191a42220c0c0890711ba08d4850821f12b235ce1a491f89a4357dc6b982fb1a42267a6b9d5f710e93486013802b0042006446e856b0af20e2c2db85ef133a179489a4695abee249c34a8d73071634848704695abee1a5449390171a4235ceafb8883030209cc1388d6d109123460d180a88d2b57dc46f869504e609d4424892703020cd41c6838f1b7a264c23a88d1131e1bc4a51854c8d2b57dc4ce86951a7e09a44c9847b10911a56afb899d071a0e4434a92f3132a249c46f8d6d109209c40c08875066a1ba40f48129021a507a6b6c0d31ab747ac13c46958afa00ac00c82a30d2a047c1c890c9095a3e8a34ac57d124e15ac15986950c9a3f9a34ac945124e09f46da82b1005600641c783911a8644748a791570a061a548ae4d438afa15ac3264d37932a123c6da4d2185ea21d24c5c1e92be9261e2c294a8930718042ff890b1a7e268a4bfd1e300cd25ee36786c70d1925de281934692e70bac4abc5992be5250e1c58391244a4112481c38b072244dc46dcfe7095a455a454c273030121ce1c6838f2b8d2116270965e8fb717d47a844c18662071a0c0c181115213043e9c53d1a4113064bb87d30fb6261c1c6838f09811f6e4c3897708e625ea3e9c181115225dc6aa898303e215f42b5838f072236f44bd83f12b5e48349eb897f0c8a1df6247914c8983571c240884483031f6c441890306ca35f40c0898b1aea1b7c3e984c110e620543be92a111b521ce2a08545130632a44bd44c18982078443944c18fb60e441c789571c22260c0ae818113161b7c6ba888312060d943e985410d8a130439c89432abe25fa4a1c38d07224bcc4a1812710e51f6e1c783910d26350a3e9c88312060e341c785f90c06119c4bd44c19106240c1c6838f016e02f46ad8844830335f41c6838f0302261c6a9897f0fa6260c26088452ada25ccae3847712f51f4e37685371a6d13060ae854103c6220c48180b70c021b846be841506ca0e341c78391231a123caaf87d30f9e35fc39d8765066613048fa847b227e0d1c3ed41819afa220c481836507160e341c783911b7a25ec4398545017a07846e288451ac2148c29b8d6d1306113c0ae80870216060439687cd0e0a46340938d729b8b) (ReplayFast.packedGroup 6 0x15f401582a30ad6193400c811b114224840858fa7055a3e120b7c54102dd0e6e01b897e82df042c0b74381891e03b626281bd103902ae2be856b0c8a1df41c0862b08b619dc29180ab0ec612b429b87d108b20e6c36f80ed0efa0e341c78573136a259c45d89bf10de571cabe882b2a8637d40c08e05126915ce0158019023615f42b5864501da1df42bc8573071a0e3c2478963136222dc43f95c72afa56344158181129a54b4703834512611f46256802b00320e3408d8fd68ec71df4315838d0afa15ac3228391228a0e0422c845b0cee02ac1cd87d0815702ac076838f07221d8a3e8c3910056006408d8fe100821df436f838d228a0f4422c8e210a4603b41c585370fa61a443e885070f9a201cb5c91f10f2a1bdc3d590728fa722ec085886e8fa31b7c058838d071e057434888b510c6360c45b846725fe17e46d8467788b618ac2be856b0c8a00ac1c58019072219dc25488128cef00ac00c839122b212d408d8fe088b718ac1c0857d0ad619141c6838f0722116c0f8893b0aa61b2c233867708b2451425491488cef02acb4489a288b705d433b853d070202c42be856b0c8a02ac3be84e3071a0e3c1c889a70dbe1a443e8848f134a4bcc7128947134637741b1865905e6116ca3e47d1816202ac3be838d071e0e448a28e2108b2268c6de8e25135626946ee87e10f964bfa33bc0ab01da0e3c1c886768c5702ac076838f072218ac3e886770fa218ac2be856b0c8a02ac1c5838d071e0e4490d91330fa6123c3ed89a31c4a26923edc62b0a7a1f423e9c0ab0a7a269a3e8c62b070215f42b5864501560e2c1c6838f072234d489d921b2266140c4d389b51b7a5a22315c3810afa15ac322862b0fa20e2c1c8913b2266140c29988ba8fa315f42b5864501da0e2c1c6838f072238445db921b12c118ae05580ed071e0e44315876392862572315c57d0ad619141c5839122660e2c2be856b0c8a0e3c1c6921b01da1df401580190a6e0e6c3b1848f1176046c315886e8ec70e2c2be802b0ad615e42b98019116e046c43f862b82163f4a1cdc38d071e0e4425e8e251bfe22d4ac6887c870315f42b5864507160e3c897857d0ad6191405580ed071e0e441c0914d095218ac1cd86778a7638444ae439b8afa15ac3228391071e4534254862b071a450c1e884e3229e0e04055853d134e263c24784f713490e062be856b0c8a00ac00c838f072219dc8a640ab81da15f4015856b071600641c6838f07220e046de8645015638446aa89612436105c1cd8677895a046c7ee40ab870215f42b586450a5e02ac20a838f072214fc3b187d10856453433b8f628fa30e2c1c7912e8ec710542be856b0c8a15e41c58417083617d489e40ab882a009c1c58019071e44ac31593211276105c0558f568cef12b40d28fdc8c570e3c8a8439d8cb20bc433b439b871e0e4420b914c87030e441c780ed070225ac70884150afa15ac1c5839b2cc219143b1915b085244ca1cdc381073a0e6c4dc439d87020e441c780ed12d638444e484e30afa15ac1f8862b2cc20e74322914e8c570e441c784150afa15ac1c591290c8a1d8c2149152873b13dc238899c87370e341c783911c490e0620a857d0ad60e2c1c786450ec6178c8a98417227909bea409231225e10947ad40ed8efa1f441378dc31aaa0c04015857d054e14bc2b58645004e15e41c0838b071a0e3c1c887d310ae21ac44182390fb645448ac913b2292433c85890770c5603b41cd839d0b32171440547db882a15ac2bc838b071e1f6c015838b072206a48b39119065a0cc446647d38a5e1b7c349838b071a0e3c1c886570cb2217c4a6815f0fa6486c7128dfe90d7215c1ba818090af14bc36f84e306de54d440687fb10d6554a409c11b245909be42b826f071a0e4497987d10a5e1df436f8693102615f42b5864506c2355445b854310f21f742fc838b071a0e3c23388f3116a22fc90d83950b7222b242bc26f0efa204c6aa8d8284df0b443e8852f0efa105436f86930afa15ac322838b071e09bc32b885f02be1f4c89783f11bfe36f420d876322791f4e20b925d0f9a201c21486a684df1f4429784150afa15ac322857907160e3c1379151227610842fa916084df0e341c892f30efa1f4420a857d0ad61914271838b0a7e09bc5c581a9034a240c88c8547065650fc0c0426f9c1a14bc36f869306c236f43e989b510f21f74301891704de11d442b48798dbe1a4c40395350d56548c0c047d38a5e1b7c1b087d313624a1caae86030f9a244c403953511051f4e297869307160e3c1c8848f038a44cc8a687cd0842201c35347d18efa1b7c271838d072222c46aa87d3134e21e497989a50cae0714a6f87d090f31f4c4588d55134e149c2be88130ad619143be802b0042009c00c8947130621e417991029307138c6aa89a7128e196429385410dbe1a4c1b08ddd05e6554c3fb87f90fba1f9c4c19535115226aa3e9c7d311631df436f881309c622c46c189ad03020cac43182fb1a9d26b601580190236204c2be856b0c8a1df41c5839110c626b445082f317f526b6409836f11061df436f8693071a0e4497988b723f2150c19293050a4614dc13986ab1bfa201a186c1b70619223e4478dd5121d267e46181bb0389146628c81cb11c71b1c2a948138666204c0ba857d0ad61914180802b071600641c8811b2232)) (q (ReplayFast.packedGroup 6 0xe43ad44e38c1a09921fcc6b10d661aba1d8c21f0c02471c30d4287809e00d41d887410416156c2ab82870e9e4b321d8c74d0ed6086e10d855f050d0e662c483df2c7d0e5e18f831b0baa50921c8c6810d0e1b6a1c7c1a5071b01ec93f438ba45e211446d43278dc64fb41b940ab9d9a0f74055418180321a6c34f85a481570f8c1eb8ebe80bf12bc25191328057080c10086a10645009e0f281e310850086240847313c500661c7805f00560084013801907162372035c1e900d6220202fcdf7015613f40138579064e220c11a81810bc20fe402f80ab00320e441c58849124e241cb5680a9115a02246a98f3b1e3a087c69b438b87320f642b543278bc215f430b805f06de0e3c19381e92c1a1e2c3c487270fce1d441cb82791a7e15f402f81e92c1a1e2c39380ab1aa60e2c2be81270252120c6c9438b80be138c1c5838d25962204429884f095a0ec486d47518afa1ba402f80ab09c6354c4ca81291102042c4568d550bca5ae44cc4327871e21d42f083270af91786013857904d208d42be82710302034c1fc861700be0e2c1c68873111e1d443c687ef2c0217842f396292c560f7c9d18ff5291d1d462be86e900be0cf41b94737a02e43f411f908e87f3138c1fc82a90056006408f805f01560e2c1c8868917f51afe1e894508afb0e3c05585b7133a37dc344805f07160e34af2439980be0e2c1c683988ad7017c1c5838d07be436a22dd62b1d5d0e6675183d11d490e5e02f838b071a0e4487490df07aa3aa205ec65b1185017e05585b7017a0e5c1b7805f104a222c23d839910f902f605e805f10e621f413a847711150e6669f8278872f22a402f888b017a060413883278906209205ec05f071e21d202fc05f017a0c9c05584e307f221ccab68d53004e15e4134823904ea26744b589c31372246c1d888ef043e1a241cc432780be02ac138818105de21ccab686ed017a00ac01080270032185c1938959128a09a4ab7890727a21a3c0dc88dc864f017c134861700be02ac138818105de21cc376956f064e1a3c9e8847712950c9e02f8271030221cc05e847712c2243c0dc88e680bf0e3c02f83271a7e09ac1cb885b08ee213a1cbcd3f08f2120c4dc43279a7e21244c9826b08f6267202fc05f072e0b4427183f901560e2c3448b871d9215f405e802b054a0aa41c68ed11cf63a1c4ab93811bf50bfe73289571ce1051e71f93de80bf04ec0a380ab072e0e341c892f305a2009c05e8579047223fc271802100320fe401582ff00c2017c4ac8907132a150c34483270732087c46e4399871a42a2193c0b7015616dc344899d0c020c9c4ab85990ea61e8c9c7432780560e2c00c839104b641cc3b3811b039235540af899885ff02f40558397170e050416880270af208e44208849106a20c42be802b054a0e3410f839905fe3e5415e8331212d0bfe15480ab0ce20e2c4ab83d50ea23e4c3bc82bd05fe0c9c84a439987160e3439b4397804e02f42bc82390afa00ac1c5838d054e0e5c0c083990ad6210442488351062087c22d86bf05a61cde82883d520a51afe1c5838d20fe0f5483e456b817a0e5c0c0839905d602ac015857d054e0064013856b11ee241cb568061113202a435f88c68ad702f41cb818107320bac055802b0afa0a9c0138579047200642b5806112b2249cb5688ad0152237c10f80891e360b4c786456b81561bbc01385790472116c2b596a7124a087c466456b804e0064054856b114a235c35fc0891c7a0b4c720456b80560084013838b00320e3410f88dd0ad63a0c1e88e808ad70e2c1c682d31d3a0f4474d445b9d120b4c73e4399804e15e411c893f1c3223ec2b5857904e6234c2f78951043e179474b439781560bbc41e8945090616dc4a8438f8b7602aa05ec0bd08b60bbc35f876306de0e3c2dc8278871f116c17780bd0156354c4a686bf0e6e0e441c78e11129e0e2c1c68945091e3a147658ec300ae16641cc839725b239d23b1cd3f12961d8c13589508ec711ec41e47378156138c70c84fd07f11afe22d82ef017a1afc13a89508d7f21cc4a580ab2ada11dc4a240bd817a116c17a86bf0e6e20e4439892f071a0e44979893102520e3c70889351072383405581e90b76249c3b1828f11391d8e05586ed2a9e11c449546bf88b60bd439b83910156138c015838b00320fe46a184fd023e249c0308ed8851f0d7c0ae8e1c817b116c17a82ef015602f469f828f01721d8c4a5428f88b60bbc17a80bd051e09a441e428f8156347c22d82ef05ea02f41348838817b1afc05e80b50156009c2bc838d071e02dc05c88f7121e0a3c14687d2817b02d43be8d3d04ea20d405e884e8efb1afc05a80ab004e15e41c6838f0fa220d441c828f051a1df43e9c1d308de1b4493747d181561afc439877d121e246cab68477120d1df605580bd0ec7347c49747379a3e02aa35fc38d071e23ec05b80bd107a571c4a546778cc60b9a22dc18101561bbc2b9845a82ff1c14396817e8c5702dc93b96ba8ae70d2ca1f445b830235cc0c0888307220e3c708838d08b64bcc2b9810d0056006408d857d0ad619340138579046a0e2c1c6838f07223f4c7ee8fd71f36591c2e2807307a21afa2b9c89d126a24c40f0815d231a1f5c39b91f9064a493a22dc57d0ad61934015801902360e2c1c882a320e6116c17582d3113a12540858f9e88b7) (q (ReplayFast.packedGroup 6 0x5368fc820311b21b8c2d2814d1126079495187890fce088446482c50206155c475802b11aa1a4c0ad952a844347e446c85a5029a224c95187890fce080c3238b870aae233c4758845005623520a6c84111aa47e42d288d9040605344648647108a2e1c467414d908223548fc85a511b21b8c410800f0406080415482c5058e040c4328e0103d22e1c1bb88cf0f160bbc0938727216a403c82c9085029a0a0c11080352ce121161748d0c9083080c1008d208b4b236410182010b4a0cfc18d816511250b5e16b87dc8c8f15fc101856d0552191a2d2c5a511b120ae370882a907b1df4207483984062e1a41ac20304020c7418d86cf29f920ce8278ff1047e419a16ec8c911e20b7446a483184e624da415c303256120964518089107d204ea8a8b750e9d202e29b93048fe72dd4b0d47f18406049416a82e1119d1f8637196b68fb758043f993ee8fa7080c100946e8b4b0cac46a400f801e09a42d247a38f4622f467a89c68f4717944498cf511d51d3e10081468e0307acb0645a58f46080c3808201001e1b2c13281d5039e1bb42d28029002e38043a7853d035e0b1c08f47d191b20cc44aa474f8e9e009400b80a88e9f1e8c10187010d8e080400786cb04ca075419186f30dba169413585790fa251dc3b1856d0af608042f7961b0e9d1f4629e916c8f47080c38086c70402003c365826503aa0c8c37686f30b4a09ac2b6857b002e1e8c29e94630bde1f448c984548fa30d4c700820303460b2a3d1c2030e021b1c100800f0d9609940ea83230de60d5a3b1c8591086209c41f924d0a664a54a9a474f91ca11ec47647018b4a003c3b191ff04d6080c2bd82010e9e0fac8f5854d0aaa59bc22281cb039e1c04368832328ee080c10085bb06ae3804b0d82c722d223223a7d1ff04d615e42b680250af6005c054874f0bde11523a7c0250af61d3a3b1d1ff04d615e42b680250af615d400b85bd230a1d8c2a9874f8e9e1df629b84128ec7005c01280a90af2560c0e787010da21d8c0e5857f00520094055854909f252c45a947639322211c23d899a8eb7005c2b691848ea311e424189b68e9f15b4012857b002e242a2f8c089068e33d22d2c00f0b4a09ac2f846ef83b209922f8c2690af217c2358c32b2d1d17c62bd856d0be25454012840f002e3522357c473090221322d2c00f04d21692343c47913191696425800f0b4a09ac4d445a5801e15e423d89a08af3033c3098700865b06ec3f840698cb6267a007c0190af21a1cb09800f065a169413c91d70d961b1c0fa81a90a9e037c48c89090afe00a42b6857b0aea11cc23e890d120a11ac27b8069243e45e2343c32d0af2169413c8919121211ccb2d890c8b4b15e42d282752a2916962d2857916e916962bc8909118a15b410080170b7224141d4839501d515e63438915005623f4349832d0d5e240437185790b4a0ddc3c487e7118a4adc2b589188d0f149c19689010af2169435788c5252e179434346af801e0cb444b835700560cb44808579122a4a8c3c487e70aad1696196890103d2219a2bec0a5256e09e201cd2b70bdd003e007856d0af6507419682790c46003e2bc88c5065a0804b0d8039001e15f413c400f807215e4007902504022314b0d80a51212179c2d24039840215e4462961b010e009400b8897015200e4b0945e184ea02a201cc579065a24043718cf50071003e2bc8201118a586c01280170bc202a42f0857904022314b0d9515001e1a1e95b89188bc3003c2d2c2751231003e2bc88c50b4a08fc100961b065a185c13c800f014a242423e89052ada3804890400f865a185c13c89010dd2231411f80870af2225cb0981e5001e00e648a802b007223f22d2c5790402231484f85e5040215e4462961b004a005c48c8275015215f695b95148af32314196833d1201157e2bf856d0c99155e2968dcc865b23142af832d0aae15f447a45578af223e42af891d0aae0b7447e432d8af223e4433855f123a0bcc196856d0af60804139900f210a08fc2f790d68abf15e447c832d0406009400b86ef04e220cc2af943f112e02a40448f111e6a0b4c795455f84e220cc13989190af223e443382030ada00942bd80170abe0bac47a96ad0bde225c05485e501123c641698f308abf09c4139857911f2155c47e82030b4a23d413e855f20151696139891904e215b4012857b0402005cb5685ef015236422bec91d0af223e4433834f2b1a225a2bcc203235a24445c382e305c2194436a81d9123a0cb42ab88fd0d261b7c13989190af215ac462457990ce150c2ab88fd06c2203440387c90fba53cc2ff83af08da24322b5c6e10bca1aa22afc919118a15b42bd855f057215e42f7856a8af31794462456b840600941008fa5210208f4a178f308abf080c2bd8201217641eca3d823f21710cb6192855711fa080c19688f5058e0ccc44b96ad1c010cb62ab832d11f9156e3708d9c8aaf080c100855706920c6c0e5831d0d8e0dfa2abc2030402385c44b857f0ada23d42ab831b039607541a2855b0c9a080c089c113204d156e1b38017232d155e47a82030402385c44b802b122a05740148017064a2314296869110ce046496281090e6a20442bf856d040219347cd8f85047e1aba015c171005500e620a81e506520ddc3c3877b0f1e1cd40ad80d30d264a7c2998de9253248dc122946d00de) (ReplayFast.packedGroup 6 0x14f429b84fd09ee209c42a885d1a32214243dc039064a120c23d89a113221b844828979260a14f429b88b3136621ec08581e30fe5241601c832503d65a3c3c5878f0ff61cd443d890509c213cc4dd86ed120d241601c8325120a26ec37684fd120f47fc2a688b30a4614dc08581831365241617d82032d5226bc1ce91ad1291240e3488d5c9203235401588ea91ff15fc2b6857b0aea195c32d95371072233a16ec2dd119d0b6601c83570056003c05b836511d6224c47288d90a821a440ae81e32546180c371828f0f0e04943ee865105b20b9c46748fda7ae07dc1ad48fb8ec2091495348f9801e08044d489690bd2023410f8f2691ef1bcc8ff48f58b1617ba479c05b28ad23c629693c891df1b8417b86a9252a4fba473c1710d424c3c24e831e91bf22dc0d648dd819a00b246dc6e30bd20cf4a7748d78b1e011c21d83e70751234e21d91d90ace458a466c0431b4e37ea463cedb07be44d2462c0772b39230e987948b1c210dc608682f509ce04a4a7a8370917f027407145a1a94e255a019c0331b750cb62d09696817b0cb405e401980322e0a45dc0191be11ee600c87b882d700640b548b780324aba32fc0190cbd22d600c96b29163006494248ad803257fa454c0192b65229600c95c091430064a22489d8032517244cc0192615225e00c92f6911f00648e7488b80324842441c019231d21fe00c917a8bef00642fb402d803200b22c0c0190b0121f619f94d310f34a541fc48758d8219ca439c539288521be438810b114d07ce29b81f290d708fc1258f0c90cf3bec1228fec90c7415411e8f1890bf07a4b2e485b80720d3c2bf8203005215b400b86452c9d215e0e986cf0645214e28e8b52909f075c36d47d1868e1f42358c6e30d610a6e2bf829a909351d401c4639858648f2188c63918ed03ee07d8310908b163cb4a4289825a0a22420c4f9250520d62249490906701e496443ad8c160eb2412c01904a6003c91c481786662d523f9c52d2a591f4604795168f47176c7924781ac86361a3b2c36f14ed1ab60f0924e8537199c14d465d8dc654d22f0c6df29b915f631893e28ab70334aeb45578cba5522186c5b913190b5e0af92d085ab4c54052926084af58142ab8952829b262441c894081cb003c1298278807347e40a682d7002e009401c80a905aa1f44007820101ca087c78f8257114e02244214257801e087c2d287870ec21dec95392dd254222e465488b281cb00e4072825706190b5e01c80e50a46095c0a6800f26420b5c10f830d8a66228a16bc56d0af605342f7803904ae1f448fc8201213e17944b488bd130a4a7c96b92a285ab00e43e8814d0402584c3f940398af6184416a800f029a00e410f87d104022dd4b0d909f05ae545201cc0e504ae00e4297895a807315b42bd803905ab053400791f90fa2094c100857d2c35039612b814d05aa0c3407285e50bd225a495b895a81cb053412b830d05aa1f441018201002e156c5ba961b204a42f4833911f034a54547e380d31d760acc1cc892301ca442a2adc2d50fa215ec29e8611223d0c3616a87d1029a003c2bd8201043e42741868611213d0c3610087d1001e053410f857f00523c040d28f9105ae5454222945b212a12b484c42d7840205342f48f010bca029413a89a885ab095c3e8814d23f2003c0128201002e0b5445388a3043e1a4c0dc88bd05ae178478042d78d261b8c603830d25310b5616a82570fa205348fc800f04021ab44aa821f02b64a8484e87830f021dec39a8765100e5aec2ad8843130a1e8c16b46ad85aa1f440a6800f04024a8c3c387890ec21dec3ae92a10d5a205c780823f2c2614dc8114817a5461e243f387d107f11e8e3e8814d0402005c0628c7d22ee47bc3f946ad85aa095c3e8814d001e15b42bd8201213a4a9c4af86ad213e093c2f78b7524322092356c257029a009410080170bca3c044b480a923de31f216ad1f9029a1f4412b82d5001e229c45c88a30d22087c96e815f03721e0c3c0877b117a1e143b287870a124a9c2d283ef18fa22ca16ac2570fa205348fc800f04020b544c089650dc6087caca962504963ff216ac2570fa205348fc800f0d22057416a8955043e4a843c187810ef61cd43c28765100e5aec284855b10860fbc4c28c7d05af4a9c4bc42d582ba1f440a682010dc607946f49655252d095e16a820304020c7436382570a46495a12bc20304020c6c0b282d7010e0b5412b86e302aa0c74347802b0fa237a435682750f451ab694c81e910c10b5e42082d5829a095c371820304020c6c0e5831d0d8e1a3c0b287d1004a005c05485a51e021e243f388170d59095e1018201063605540b2883500561f440a691f9001e0d9401280171302250445385410a5a095c42180a9004e02243158f1105aa3caa12bd1f90406080418d8165114e00ac4c0852d0a8220d44a0831d0d1e1f440a68841108a20cc3e8814d23f2080412b909f0bca09d44c24257a3f2003c3e8814d06ca080c12b8275130a1b842f286ad217a0b5c40348458406080418d81652c26072c18e86c7257121063e8814d0ada15ec100941d2c351f460a691f90406080419e83470fa234844534821927a20e44b646478d1e1a44349959285b31e1c3b0878f06ca02dc0f587d905b207222d2c6e32d1e4a8c413455785de0bc4446428383e214f4110c6ed0aa5)))) (q (q (ReplayFast.packedGroup 6 0xd2447c402980520494139814d039221c417b888c8393053441c82dc829b0be417582f50299049609281c92a2a0a1c7a141c983924adc0144125841e072401482870072080c49d81a70249083e0e4802904e6210c43d80290552211c42441c980520aa401c827306b5049606c94cc805300a40e482870072080c072837d041e15cc85d901d04aa0acc092830c84ab080c10090bb1ba2233c13e88d4841f009400b80a9050e072412a82a9007215b42bd85ef06b20c0480e9105041e3d0a014c2d1039200a4143800f0afe080c2b6857b0aea080441c953704aa0b8c170821f0d9e074c1918820839300a42bf82030ada15ec2ba820103920b445c382e305c21b3c0e983231042157ca9b41c9805200e42b680250af6005c0e482eb05ea2504467828b10420d2c16c428b83920bac2af88ce83930a1c0e4800f051621922afc287001e0a2e10f828a85bb21c4174886883930b7400781c900720c94129827911da2354480834b1126078c0ae86e112050bb6330868c85bb003c129803904f20df416e857310d90b762b680250af6005c16cc0a90bde0a1c14582d9047a0b6e122904c85b30a1c10182d91e6500a601482f910ca0a1c007828b043e0b6c17682f910d10b6e101820105c60b84367956b10d90b6614382af055a3e140928f0a8517080c1009083055a4022092c039004a005c4684029850e0b640e4800f04a6080c85d901d05663ee413c82a90052005c08c867104060a2c8d682e110ca23a447f86df024a079c276938285b30a1c01c8203004a080400b90bb203a374415980a903463ee212ac2012125072601c8325001e0d94101820110b218040e4885d0dca095442a854105b220ec17182e10ca21b3c0e98323107e1a5c0af882d25f649ea16cc25510aa21640e4885d0dca003c300828700720c9412980250402005c176865927e220fc13c882d069602a46e8425583922174015883f10b2009c10182011046095417c883b05ba0b8c36791f7109620b42f995150bce59620e4c83910760724015883f04ab09f400782030402208c175907b043e20b20e4c82310aa0b640e4883910760a1c34582db04aa20fa16dc00f04a615cc13c425585d6080c13e90ba8393150441c883b050e00e4192800f06ca080c100897b0fa620fc13e928d02be1dfc3c1877710460bac09382db1d3241ec85b82550292072216cc2d905bb209c14382a90052005c411811902123ee216cc83910760bac411428b80720d2c16e42878552157a090c6ed08d6119c0e7855509fa13e41e54027804e00940078253003e034414381210d5e0a2c16c430d84063e147d382ad1f710a2e2f8828b061a11d4343430d934211fc4c8428b8af6009420782a90afe080c014856d002e1afc4bc89a123d613f43cf811f0c960a2c20b830c8d7f15ec012840f055215fc1018029003e15b42ba801708ea25d48f584fd09ee047c32583cd0ea117c695b86bf0be2078c0f388608d7f0aa42bf8203003e15b42ba801707921d8c23c897906ce07dc68291850c9a1afc1454763803e15d41e482a90afe080c2b680250af6005c4b8899106ce4c140fb85371a0a19342098751a8a2116418645f1a56e1bc4154857f005215b400b81190be24c142a688a709fa192c7a445f1a56e00a400b82a9023200e42bf8203003e15b4012857b0aea14dc326841311fa0c342f8845928a20f3427b91eb10e252cc4c445f1916626cc4dd81112af10c361018fdd218e0acc81f42d9855226dc3a8899b130a11d44d4930523d614f429b84fd117a271c4e68ad103c655e2090c287004e1abc0f582d9136e1d444cd847513520c3445e8039064a04440908537138e1b8c3f94121802e00a418682a9024222f42bf856d0c9a3d22186c039064a07c429e854f110e13dc1b889c085b30b6495b80270ada00942bd8017081e54545ba879f1ea2268423c830c85b30dbc14382a906b600e2143c0270d5e00e44188287126e24b423a8929256e0d6a143c83101ca20c401c8287069a003c01382d912f2257c47286b10f0e1dec96e946513650b660138029003e009400b84750de247fc4ba895b11c207ac3718762850f20c401c8325050e229c37185a50f120d5c3f3802b11721a4429386aa850f009c41885f108f200e4192884d060200ac16c87670f1e169401280170152009c0f18831001e02dc0588365040600a446c8981011214b40ae881f2d7618ac438886f02361ccc0938ee71dc61c7c143864e85b3078c01c83250e6a0b6446c8981011214b492342d985b202246f385b9132d21361ab80388be3009c01c83570056239445989790be226ca418c6af1062009c357884d04e626da426c47923d609cc4cd84fd10b5009e01386af04e62162013c02710862134357885910a221ee0f4882290a320b442186e30ec620fc3e988478d1e211c291893a908f210c3718039064a0ddc3c487e7242616dc42e40279086213401c8325001e209c013882d06ae00ac2d288550f0e14b46f388fb252d1d8e01c8325001e087c8ed83768d5f1abc43d884d109611dc4238039064a2414421876310ba1bb427e876f0a9a208c41385a50a4614dc085878f10aa1cd40c14763920a210c3b188270a7a208ca3181e905f613cc27b96a910a11d8e42186170dc200e4192817525461d8c3c4802b0fce4bb442a490580720c9498291eb0a46) (q (ReplayFast.packedGroup 6 0x124b4949699db20f7c76c83d9224d259e2e486a281030204a4b496583d235a24b1c4550a6e4ff24b0c30f054215dca2043c18b020a7444c412f878204bc983495f8b16250a461c8c3089519ee372867a92bb1624b16904c92430c8c34d892092b724447f448c5808a23124acc28d06ad20ee2f2883a92ab1b54365868c92a71a6c34f801892a32414757494f8b3e4dca4a6c3690db624968e58924929717643dc494987b23b6a463c8c707c60f7476349478d360c8a4a2c3e307ba3a8a4a1cb4d0bdd0c5e2ea831692831a84a5b493f8b221ebc2f7456d8af615b42f74137803604da49ec8f307990c5e18b8232926f18d490f493586460d5a499c3ff08d50e0e1c191a6926302245a5492f91e60f2a496c659192924aea7b8498925312d43bf4101820200b2493c5c9124b1a6c2c04669a55219a42c04923944a275c1778a2292431a7c2c048eb91d639840a28eda923b482471c81451c9512b62568f64923718d49f14915a412390a423c84712292466ae48fda922f3bb477b84211de124561798c749227440c25a90e6922312cc258913a921f19ac3338580921b196456745d38ba61b6a485c4f32aa504de0118136921318ec3514907920e3ad41e88eb2920f0f641ef9106920b0f7c87248e991d223960a588e492073a841ef90d289ab016c26a49019d160f7c84348ff98120bbc55848fd811e02344fb48fb866228f247ccf930282421a476d1951ea10e5e03c83970461233e19e88ce91d7052c0a08fe491d3395c0a28eb891cb05047e148e19d42580c86a48d99d2a05047cb48d5867a0d1c5b2419f833e064c0ef48d18e2200ca467c34713e9230e03c85d7242a230c20948c98b2217d2460cc17154e0bec61148bd81e600b245cc0e101be077a459c15d0d221ef2455c8ab13ae04444e848ab821604344f848a7a9ce2eaa451c8bb109d227e1ad94c50595095e12b898910e20bcc4a0489b85724122443cc8d26b233f243dccc905de322a437c67705ce16742de46af8e0e1abc577486d8b0e3faa229c03b08a52196657847b196907f66dc81fd0e25217631b82a2909b213442e8f5d047a429a42ec23f04963c8a427c5d30825145e28b884e90b722ec28f418186d2060436d4859849221561238f6690a30acc15c90b6909b3c1481b8245200105b611f901282d305b40b4802c89ab135495e484b9d720f5488848498a9e15340e6931e908f0bbc17d8c8890872264071483fa8e20c7241dc15d0dc20d1c2968837a562496c40e4831861e200a416c5332425209e29983f89047222c410c82504c9204e0ea91dd22e2182c236430d806e10ac18647f1acd612723e9c18b03bd13ee955863109f6192a20fc41f12ed1dfe7f48fe109523f4a3bbc5bb27b91d9e27992808ec71d8c5f385e317bd1d8e2f285e919b5103e207840d0ba614723a7c74f0ea31d440a581431ee91d4673581451ca11d3eb1c8e768d875a1c32246bf82b61a4c3de46218cbe1a32244c3d908b201443108488801b23cc1e44005801a0014049455d8aba0fda357c2f312ad1a5e01d934a8d0f111494546478b561602321d4230751190612584352c1517c601a93ae8bdb276417489dc8b4b0af48e0455f85a6255a284c59f079912fe6b68740875312fc1db430d81b21b0a16ec0130046047a16cd52724f50b5e5ca8cc115c60be461d428b8aee341a143c53d2611083e17c92ea83931b54365860f0c16015434641c7a7ca29e41958a7a829b20443c2880d0f920e02092cf6f047a42ca072c4ad22164dd489040558c8619042c0402b83d21b9c8cf4029833a466a013c43f2921005e00b8027001e094c13c802710b220b42f286e1001e1804014883700720c941a4883f19be071a013c273004e212ca8a81c8804f09cc42186e3004e00e419292b71952209c2d2820f10a9005e0928029004e00e4192800f002e09cc015834f069624dc464892305ae32a4499402b84e6049401480270072003c66f802b0692039437088ed117a25a40f180892542318402a40e5829a32a4072414d801e02dc01c832506ca1504348814d11da224c46a860103c6057414391cd05161d8438287f10fb10a2e01c832518d50a1e01c83250ef631aa0a6c00f029a23c40ae85e52d7625a4a8e872c829b00e4192800f117a0b5c45140e580720c9400789c712ca23ac30085e5038d00ae01c893711920d6444d86e10bca00ac4788932802f0394092802700720c940128017256e32a4054814d11b2224c475827d83d609563718377041f14b434893ec829b32a495b860700720c9400f8575029a191c453898103c602240ae852d2d761cb43e6925f07de04844c486df0f79053601c8357064a080c10081eb0dc60ddc3c487e7029a22e42998db50d5605543478322829b07ac3718039064a0ddc3c787850de2181c10182010d22053419186cf041e149c94b420f83d600e419282030bb616dc2dc874f05c603646f388c11156227c1f18d68829b05540e581d50aa611ac29183ef0a110496a8a814d024a03940e4cb75007215b4012857b002e16e41d48f51082200aca328356824b09cc2408124829b00a401c8325001e24a4470814d04e60d241a7812512b622bc349815b18b10536007825304f216e4100951516ea23842b680170752263407583df1025049601489370ada15ec2f6800f04a600e4476951504f2) (ReplayFast.packedGroup 6 0xec2711c189288138868f68ea29c3f179437088f08ffb037c3fe4e1d90a23eca70dcb89185d386612f95a09c2f401412190209c2722848fd4de38d0a5af46f14b3d967a4122706c0f70549381e79a900f0496435a702c8a108cd3756215910a868b0ce41a28b649afb03a42158b3a92b7256c488483b891e20ea427c455089e14444274d7598fa2e545d587c116312d4e96f8b52971315dc6ba48599baa0f2a42ac8551afa21624b1c963089d1dd63ba8b89227210c47ab4dffac8e40ca494c547125214fa6fed0a5225e41bc2e291269bf7292423d8cb8904b20942714df7a0da428c89285c52259333e6fb8cba95cf2b9c27284e715d52b9e66784f315cd37de57184ed198135f61268d7c84833c041204df5893a1dfa6f9c6f70f5537c6775841d1f7d37ae088810d14fd37966f28c3b067e2d0a6f2c339068a2d9a6eec4b3094a3f026ead1fd0659374e30995ca9ba316b48ba41a1811e093a0cac1a1032a077a6e3c6ed0d0e154a66cc039034633620cec51f093d06460ce819103bd37161b580f7251d36c620a960a925322ec36d477fa45a24a43bf49198dda192235ac6b51b61245e48b8919084a10d47e64dc38b22250a205c5cf081504fea358577027d10462e784109b7b14dc9f04d939b2651e22e9d57b2d79173e2e785d29b5b569c6d64dbb9142361a62fc50b093528ae62f848108e628aa62fca3108ea317a2a8c5510c5136d617d95749b632f8c54984ed17d136966d281fe97172e2c5e94dad850a1b6a6d4d21f0715369e02a89549b4b4b7c8ca4959859e25641654d9d953a139c5fc463f8daa1b4431f88a09b2746cc3d54d9197e22a542768bec9b0707fc227477d8efa11526bfc4a922ad35d62b485ee9adb195caaf481783c2042c29988168dd70b8c333864483031bac0c0430d87be0c32113c3db044d00ae17d802a91b714ac46d414d8a4e0532147c1e5051d345636f8d149ac307a46a94d4f83c2353a63ec34318f91e861e887a0873b1b9c1ce48bf817e22fa41ec6e52639048e17d81228d37175c41e431d8d360c721c7c43f071d357628584370ace10440118569093d18ae0f1862a9aab078c6f2416f83c205ba182c6e1060915060f08dd2851f15041474d1585e63452687c4e71a1d354e27296a89a9f04a48db4d49867636d268cc5291a31298e1258a62824713b40914d4386664a7244bd4cb112d34feaa389c49a7b10f445188529a6f438420b90f09a6b3cf420e90f085770aec7dc4c07982e2f725eccc0717b123b620a88ec95032a0489a842b1ecd347e214841721e5256e257895a922344dc4888fd29a0f347c7d584a721bd33266838cc88efb1df42274d21a0563fcc81485c51ffd347e25284b31f6120f6042883c81f70b2c07d82ce9a1b0b94a65887e925312ac49491329a0f109c21690e492fb1b7c4be48b1a99622c264ac2f515ed272e4e58c95085e3cda682c63509b533f661882e905ea2b2267ad0d70852434a664d1010852438a18ec2950639226601c8898992b272c8714977967625da646c5770baa260c36d4423884639242108e4c884710d42118ed499172d0419f8c389913549454f957517b919a633486da981330245d5420f95262fa45e9820f17593216a438dc698fb0ce4aa54c7783d2152e19c854a87830f04101832298eb01149d04c61813602840164b95972a2a4262cd6bd247d305e19f8b2c98130cfc58c476783c21d9a603c33f164d2ede08a811700592e5619f8a7097170cfc5904b839cda4a247594b758dce0dca4a5c6cf12952dae21484311e892d5e1ec902896ab0af41704b0381fe0c8a4dec8b713792b3e987849d12812b0e196892e95632a4c5e987c1164129de5e98b211bce2f921b8c1e906e128f69d1902693ef0d0c19e8b3e86370a3418d49d9893a0e2a4e7cddb1b8208ec6c7485f824e217a49ed2610e5e47a449e49cd8dce5892456c8ad2bf9272e213842b1e7d26de4db8e78939300d49884935834624d41ad49ab93563fda4d7c9af047e092482749b7936e3a5a4e3d085201e08fc86b486390c63fda4e2c35706b60a3419149c39386399c1218e6c938708fc1248e8c9383462caa049bf8552192249ac2bd12690906b0d8b6b0482091c80348599e0e21647a349bd82d20d5a4ddc5650ae219124dcc3df2c1d26de11d8eba936b26d41ef83e3214126d674783dd1d2926ceb1990ac9363401c7fb90370b8a40f23d0c4170b8b17143d049af9fda090c7f847a180e611643d09414935b424411d90d69357415411d906682d701740b549a9acd613fa4d3c23f1cdd2526738823f1d210f5e1eb914707c63b3a1ebc3d712912696aed83e307ae39c24d1c5d5046526861a3833d06622d5a4cfc051009e41924cec41526d1266e122824b1b1526662ea86da90ab446c42a9046932f59a4b1049959c8639ac1258eae9327091c7a049918492092c79a498f846204dc661498d9cee092c7254989acb22624122966493133bfc11f8f1c930b43f46ba9016862b0c5c4bf8369065a25fc18a800c81cf0d1c07349838b3a19ba4c0cb03066232424bfc233046215bcac84979867a0cc4647497592ea2bdc56482f115c125deb5e8637059918ee31d82c692eb4e7c17782fb190925c65708a7d1bce2bca423cdad108e56245714847908e36a24b6c1450296394a48ed41b285d245648e891492d7))) (q (ReplayFast.packedGroup 6 0x66e1888ab11586143cb0c418f8336063c0ef4d83989a289c2408c469aff1b94a44867a9afb3bf406c8e669aeb0cac1934d6981b258fa197c0d91a55071e0e384f3065d149629280bc986f412c61b9032992b18d4910405f992a017c6bf91368cd31b243344c95a2ba44ec252915898df059c28d48238526208a334c6cf0daa19a262cc1b3242e502a61bc4a920852e2e8c4895685570aac15a8d8c81cb3f1c07291168a4322ec2904b579df212b62568f5a956307540ee8ac292ef08cc0ff82310aee008ca974965829a5ae24a2c85900360074713400d91e6077c00680c90059025600a8094927724ec5ab8e6e92770f441ef8e70923b25040ff8e108427084c9054903868e0cf453d48fd81b23b6246ac2f318dd17b62f68922914725e45e9832b17911f8e46a8b8a842723f4109402b8c4616dc015475189e213bc58045eb83d635a2107ceb107c2439a015c5eb041e00ac13985b904d63a140ff88a32cd633ac27f8a808bd7083c20a8275015e021c01582730de216e430f95dd127613fca4881a52cd62cec3a88ab2841f00ac13985b9041e240c16b8847298e59ac27f966b0552169c2d785b90de209d400b86170c3e1554a5c88c7015607340e78e330b0e58bc69182e72a1a1d14235890f17a21f8c2df8f450bd5240e107844f0b4e16bc2dc802b04e61bc413a80170c3e09ac0ff88a32cd633ac27f844f03fe228cb358555039a0b9c4878d831e3602aa451c7a71e8a25d2107c5b9005609cc3788275041e211c057966b0f2f07c41c6c4ff0aa9083e13a92b7010e16e40158273041e13fcb3587a712ea0e341b480e907be2cec4d0891d1a650e3613a92b7156625dc2dc820f09fe187c2d385af0de2005c4d68903089601ec451420f8c3e09d495b93fb0b4e16bc2dc86f10aaa15340e781d1087e11ac4d693dd120602ac645402b84e600ac2d385af082a1bc413a861f04d6599c68f8cc9071a35f4057802703fe33d44c98f2b1b2a0b3c642402b8f2e083c13982750b72251479c84ff2cd625945ef8bd5141e2a545f88bbf00c200aa4b2c991064a259453bc951297a092c64a8f3692cb2bb46568cdd12ca31fa4a2c9452b751e5e1078275277602bc04386f10c3e4b0c49d81a5167636540d58bfa841f083c22792b704e6185c2dc826b03fe2624aa28ab112a224042e194bd14c61a54721420fa56e09cc3788275010e083c3038ca90f2e3a640548b3b002a06ac4bb8c5917f525de2d385af0b72021c37892b71d32181c13a80171206112c2a696bf07fa13fc2678581129a0d5c4bb4903810e2cec95b86f1087e35d43a8cd95059d083e95b827527f6021c13986f10b724f7430f8751023a2cec62c835b041e2514aa2967f21b11d46135861f256e09d49fd85b927ba169c2d782730de2005c154875109fe240c225855300f6074461b88a39146480c2658d950efd240e1548087256e1bc430b843f0a6e35d453b895112065274124938b0b7e50948454a7794ee23546eb4d75810e09d400b891d06ae2cec4a68d951da91d4604392b70de215542a680ab03a214dc4b889ad0ea23a22107c35b041e2544481949d049235d2107c20f21b2407412491048a2b132c28a4cfd87a2396a073c0e7190930c66188cfd15c20bac63942b19b1e0ac46e74f4994e20bbc58d4ecba9c644124fec6e313f90c6618c8eca95ab54ec54949c380c22b524dbc9c3136d3b461e88ed08c7718ec78e4db78b8636da64ac3df1c85322e7a495ad192a24e21a2c345191505ae0e981d502d5244e4898fb893334d5c4cc94409eaf02245a7c765169e29ec1798b6e9e93575465b4f478d961e5a6c1ca81293e531c6c196529e8b03ac1ef81469e73599c75590e1130a0f7c7824f319416286417d89d291f70cf447d4f2b84ea005c4a686cf25c53c9e3fb86729e4b3f440a08ec6985b30b487c4e61ac524392710d0131ff63fbc2e29014938f438c9d190189327264c73089c69baf403c9d190d295ab0cf41988ad48ea338849d187509a0b375c87f494f929e16043dc8d049b6f161c6db820c9e473a8406c8f349e3f3a7c1568e7a9e3b0b1c9c882ce9097212c884438d882a0e34b3381a519910e3668f838d2ccd3c6e1e58d2300b20ff42354f0dacee348a68fcd1f2cc64392782d0e12c16405a780d0d32c16403a186c58506193bc616186489dab25641658189052a252c4c14ed388f62a5a767caff1d9b278423d8af89d9717543514eb983ea592a151c0f705453a7622480ae967b2cf487f44d589aa11ba74cc60704ea1e5c61b4de3840238f402a8de29d2f167c497422f845e099230ac6db28ce1852720ce4121cd3a460d180ae9d1b243c17343c5acd60f1489185a305cd3a2e3098e8a9c2f0b8c26a82e09367385c4d98249047e426a70bce17208d3a2e06782649d13188c3f28eab202e43841ef93a29d0f01144d68115013e00b2742c6231ea13a0e6b2844e904b08b44124e7d8db60cb433747b580221ed273ac90f05c50b6e78582db2011398612182491ff539262c6867f0d0a250a720c4b31f7138fe2f28afe9c7b17442ea91a28fe31fc49b14e07834e506a4d6d541283603c407788b9186d264e4d6901a932326447038993203538de2f28af49c5b179465f4e2b83aa0992714c0f7054d389e0b988f29c4b0124b4f4b058746028c02549919c0e264458243b18d26) (q (ReplayFast.packedGroup 6 0x40be14682369dcb07fc4c44ee39dca3bdc11f8ee29b9337249514805900a2f6a811c58921cd201613a880517854086215960a8d8716343614361a1c24e8c80b42d986c202dc16c50138a724c0a6c4c0351b11335666d8a5108f63352639c36306be31ca547ca8f1eb538b62f48e2ca017267ca475009814a26b20d8c5d50469063e0f681b1022a045c0c74dc7aada371a60bd01f20c658fc7594b6f982e0d1c5b74ffd879213dc1e64ff1a4263fb635d95529fbf3b64b1f90729fb72de465b8de719dd3f6665a8b771bce33b271fca690bca3402640c5e904ea38fa60dd55517b5133626693e2863318dc18c86da870b0e1402894f895933204578812b159122663448c1a831f069c44c818e87970f2c8244d078d7619d24ecc9d905952a0e6838a829fab1b2498043cba56a40ca196c32d0795306e0bd923e8847108c60d407facce01fc5b94fa5977a2f4c5f4892d16413e5ea8482ce92bb25748f34f7f87d65a827b5c5951ac9249e01c89269e7315dca054e6d849a39b263ec2bf124102f65e48bbd17c602f45f247b98f72137a151c0f705450c768c8831c93ef31f44fb4ecda66e02aa604cec7047e3a3a4fbc9f718110a8e151957b053d3a264ac835a9d0f08cc2b784d09cb7051c07583d5109937f61328e8b2b69375e13481fe937b01744de4dc38d9e1b1c6e14c17867a305a18ec31d0b0137562f481a09afb106c6d74d6183fe090269ec23f1e51345e35d897c990b08fc84a490d8cae24325b5cb6b190932362148e4c990b37547a54c59a14601bc7ac4c1b9d8e3b042128e46890f036424349f7868e27da42ec33d25310a7e14f885c95cb109ca3c40d180ea034253dc0952a8119ae4f68a07143256344e940b38cd602ca4e3d44914f5256eb208ae4929712947bf48b78dbe1a9a080c8b7020114864dd936d0a4124ce28483ec886710cc16748fd8092581a477c2b521cd22f615d940b22d122ce1f28b0a90f7306c43d42b189c2256a155c2ab0561217e17d8d608f431b8cb5a422f818e08ba131c5d104c519be10188bc8c571b7c33943c183aa0f02097c569025d17f61b2862a8bf71b544a545638ba2323221ec52d11650ef619c88ee86430f7cb22411f85de217a077c5fb0bfa158a073c5f301de0e8c0739607087a047ca3140e7823e47ac0778593087a047ca31854d0a9e1b2436394090396073417383211566039c86c40ef887a047c2f9801701de0b3c16380f3077a0d9c5c487a1088226b4022818b0cdd0ef608f80ef059e17cc00b827906da0ef44d68e87032e062c47983ec877b17cc08f843d01de518c22685cb04f20b3c16380172836162c2d583bd2ace54e414a940f25b609940ea8d3c877b162c323419d8c260ef449940ef823e47ac08f843d0be623f4220854d2d06153c07786c90d8e02545c481cb039a067426d48fd887a17cc3d0c44d0ddf172c30845718ae215a491046b9a7ea45a221ec11f23d610f2337c1ef06ce0fb42c588fd11e63a24284443d823e17cc221843d04f245d433782cf2d061ed45c483ed0b16184428494092cd6138c7668f1c8cdf17cc2248443023e5a0c08e80ef057659ac49c8ab30e463d0c7b58b19174e563454545838576524c8b444a18522243c173888b0ddd047e35c85f3023e47e413c8c5906da12844d682ce89432e242f9811f23f209e462c866f09420b3c78e89c728364f9c2c144a184f20db44ac89c7135a1282337c5f3023e13dc8fc827918b20db45c49679082a0f3c21e8547088611248ba87a10cde257a3d0d6790552256467d87b5079a1e84af78a3d947a37f23d0cdfd274640fc6be8ff90f4240e262cc1f10a7a47fcb4e8d170d961ae44104c1b85f6588a47fc8ff18350ef61de8e5a938f0e8cb034823852a208a47ed6a70d8e2e242c594092cd65a9478e411fa3f2047a0b0c8fd16ad047e1f584f701df17cc20a83cf1712058408e82dd244207c429e91ff0d923164022811f01e603bc8b482e515663d8c4e34c59a2e6316490b916905ca503c5598dd72cae32120b0cb890be6058479c8449012a487c3bf4f398be62e240b08b890576128449c853709322fec5ab8f392a4a0224af1416183e214f40b0877e9f2b1bbc1734f939c321b6a250c44d035f172c47a4161835e05840b384a09ed7233c04489f69ec745ac8734dd19ba23a2a131c2632a612ebe02293bb023d2ea641082788a4b2ea45d88baf176614945d34f5fa0b6421c86e85c521b53d7680e960b21cd0aee15d82b79eba409c15b8f848577436415d901c8ab704c42ad4927924e0c827aec2b9056a3f22089c11312713ce659f82fb14e93cae62182fb15813c6e27e876e9c5738ac9524efd8d821f6a766c1d52549389e23384690d96389a6fdcdfb197d00860108ecc9dab344c2478d109d3311ac234860f07953a2646e88a108d53a16a5681ac94cf299c24084751a15299e537847314cd131e2768657025250dc2634571a7d6059c2b8447188fa11c423f8a649b3f367c0bc8d669cb72374236429f86d20a7a499c02d11ba24ca5a9c1cf0aa9018e01a80628b070fa45a9416b8a6e05ac28e44878002160c2434e27839e154a708c4e513c935fe32b8d7e9447275c511958d13e1363e0e796729b1b00dc0208e509587063c3da4571a4424fac2b8885a8993132424e407f80fe4f4a558ccb5067e2dda46ec0c911b9) (ReplayFast.packedGroup 6 0x18c82b900d008a012479990c3013310ac06c89b88123415c74f804f201a00d403183d90122430c2c7809900ca1c2438586f70e865054863879922c643448dc8f328133018c04890c3248643342c78e9f07b2403401a905701b23ccc85d82150e121bdca0a9163218d024674f83d920ae40340318dd90122583c9d194792c16036415487951e661bdc04c87ab282a42fc22b90c70492125c8684179a0ae3a7c027900d00c637640bc90c30b120f7c048948f274603641548f33013245a20bcc063020f163c1f38d648123109c20b842b219e431c1c78f3280c73a7c7d39057201a013c24a841500c6430c1ef873c80c7125420a9057009e40347d386d3218e018c867844508863ccc86880d904960412031cfa7092a1b4c8638387082a415c027900d007e07e425890cd1efe3ccc06c807102f2024438987150dea1c2c08380628da71054806843908761b4a24acfa70e02431c24a90c30b1e4da43cf83eb0026005486684b1094e433c09f90ca892b415c027900d1f4e0f7c24a84b50e7a433c214842b0a1643446a68f328e03415c027900d1f4e1c0486183df082e1cf62c4839b021a4e8a380d057009e3e9c9b48845079e0fac8629415219a23443d246d3886e3ccc86890cf01b2161c12595be820b0e1c01f81f900e2114c38987150e361bd4385874902091a7e1ec93328c530f7c314409983461ff404c465d940a274c1758a068cab03643c993f32d81025e41a8449257d01be03787590e2e483c19980968ca709d440246098dce19d20b6d08902da43b2302ce850365177e5248483197d16d6828823f20d9133626681de878b0f14979454597c2283423d8be689ab076426a4543951e1b4a0b9c34902e514462ff86011851143647c8e8e88db045c025446388c612cc4a54463a05a129c7bc42e598d60b921fbc15d23050e864328a46860b06944e040bb817629c20c0c6f306ce365209ac6ed27a20dacab691fb24ae361c288885919f60c4c5c340bb860a27b40f38135164e02ec5968181162e217c58f8273165618042a1430581762cb409a860481770c144f683a10dda04d413a8b2b164e139c1388b1f03d202ec7a4891f23c249b205dcb1f0b5216c459380bb11260dac9e8895311762c741ab8b291a8a0cac2478eb687430c144f6956d16421bb409a8b270176224c1388b1f07423d241b5866327a24ca499b85b10b5222ec5948d45091e254c58e835706560f6488743a1860a27b41388b1f04ea2cac09a8b2709ce04a448f878b0f9255b45908275165611f41ec85b4860b16ec59084830b6e2caa0c0c135164e099c58f885f030216ec596418184ce2c7c1b680bb1126060417d82f51e922cb458c86630dda54fc36d8f950baa00620c0c135164e2c84275826913da099c58f812925961c9c3c5870104d62caa09ac181165604d45968305164255b44f680bb05ca413a182c135165a0c141ae89ec860b06042418b2a830304d45968893017609d44f684f90cc21bb4b3991eb0a9a21040e88b1f0a46123436d868f0a1a2ca40c08b1d02be141c3eb87910d6104d609a8b2b0de20c1459084f7260227b40f380bb05ca2c9444991eb0aaa153458f81cd03a2148c37382fb06f21e2c3c487fb0fce11d4591853707ee2ca4328865d09b61b6c58e96b90c6a06ac34f85db004602541d0877c87ef47ac58f82fb12150b9627b83b9279a2d4c2364135826a2c6c32c83f7163e0bec48f878b0ff6242a09ac305164213dc33691e5026a469c592847b13da1dcc2398b230a6e03fc17243f7860a0fcc5904305860a2c7c37381e905f60de43c587fb0bc10c161398b2b0906411205dc463165a151459086d90d9617e444a88910162182459286070c262cac58b848308fa1b941b289ed164607d4980925709fe14dc270852316521a44a0183050caa196432985dd0bbe2c6c39e81350f5a512c0aa87cf0ffe1fdc3c2876124ba36bc1fb80bb24911f3e2318b2d0a8a1b2c5908609164a181c595848313da4c042708a710cf20bec82c44638a8a2c8436c86cb14e2182459286070c1e2cac241847d13da2c8c0fa930106ba495c0628dbd08c613845938523165211a4094848f075e24bc26181550f8e1f3c40e460988f211dc82045b589862c8c2478dbd165115163658a710b6a15144f6930109ee18168318b268383195c348848f25fe1f1c3e487cf0fbe070440e45458a8a4194595454584ea27b48238b250a8a11d45914545a0de14dc5948a7120de148c2da84f30c122c5c1b29047164a15142fc86df0d22181458f81f7241a2c9c32b848f2819181613a89ed03ce182430286d106de0bec9e1897d0cb20c9419589f716362c74146944ea0df16d453886cb260a153458f84f710be2c9a2dacb2d0b6a2cac596956d13da4196823904f88f62c92823cc6b14e2181c5958b27208e2cb482789ed20c7217c82c504f8bf2079c42f8542a08f181c309904698d70ee482745438cae150c3728b1f260a148caa18b1923f20c941a48b1d0d264cac635505984e22c7a827c6cb0daa13dca6c44638c26181c2318b21208f55b4673827888c7184c30386cb08c64c1492b827888c7118c3038b2b087e56f424189eca08b09c44f65041965609d44f6503f83621b6a81ec235048115862b0906ca07713cc54a5039a9960b8c31985808c2b173c30a5035869e0b3a7c9d2c91f25)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xed602883db0769211603c91ba90731054640827525e104be2bb812e8cd320e442245d1804a19a2164c5d10591135e02984d687ef14a41fb48f9868e3752333c6672ba123460fa8dc6911f014c44748c9836249e226ac6d509a908be306822e916709d438047d3832e014c3e944a184061282411c2031045145628a8936914b268c4bb412f8afe04ba44ad6351db9224e2cf8f0c9123014c4d6486d92062e52432cb8b0f552166240847519c5141e77f960b1e6d06ee28381bb25fd211633188a49083324c11a441f883e2eb2323c5b30c8d20d66ff8305186d20ce8fc8278906307840f181e513b91dc67b6800309563d923a1d04b1f0a12ac82147018b9a23d2357c1cf1bc1170637087008b4735842274173869e05ca26cc4db09b2168c1e444978e022b6221cc6e30dc232fa212c23f2125107e51380891681089eae7915c80073e1421c841f1fce089c7f580031fa610947318f8d1f721c44027814b0f3a23344c382ad07160ac47ee828100c510e620f8fe700063f4c1f08e62884b107c7f384971cc63e3410a8fb8883f089c7f580031fa6210424b91f10f2a1bdc20f8fdd084a0fa47eb94151f1910966c280031fa621041138feb08723e143208ef9047e3e6c03c8e1904923f24419919908524e8c212873f1f721704a20449780063f4c0218f848873089c7f580031fa610a44208844883f089c7f580031fa610a44208f852c163ee41138feb00063f4c21488411f0a4e8c11f883487530f5410c8d630fa9089e0018fd310823e147318fb9044e51e49d1879505520aec156918700c60ea477c80991f190ea60018fd3084a025c7f485f308823f741d49253061e3e6c20f80ff1fc10ea60018fd32d5e200c7cd841f1fc1089e21284150be5000e731800307ce3f5c02883eb1fce0f3c7dc814b1f0a00d411387090e161bdc3a184391fd621b4b178d8905520aec156823f00c63e6c4188f8d07523f8221cc4970005106601a8209282e1d0423d8df28007398c0018fe708323fac7dc814b1cc6000c7f383e3084a1dc220cc00326d2110c66b88588007398c9b4841908763be406c84371fd210e47f586af1b0a163c4328fd71166117c8cc83ff082a3e14436824b235e000c7cd817d25923f2220cc58f0d5e21947eb88b308ae10947318d851fba5a8477c803101b23e1420c858f0d061a2c4a14865a6d21054731858f00a20f644328fdd078e508477c48659cc64da421d8ef901b210e47f583d900a22192357cfb926d2398c2c784250b7a55642cf8fd71f1a01441ec88591fd61abc21d8ef901b22196b60870b0e8646e47c246af9fae3f74233941508b21e943578ce490b3398c212858f0b7a167c7eb83d900a24da420a935b08723be41e38fdc8b8710dc982441988323faa1e3c071006203641e39494884b109401545c1855a0c3c031442590b23be42e18f9b0c463fac30b826b03fe3f7421285c114c63e1242cc5c31f3609ac03c82350ace16e4a1045c38c463fac2e18e630c2e216477c8f85047e1a5420a85b9251521663118feb0b86398c30b8431048a1a547c24845ac163e12420c3df1cc520d615d82ad1f364f6c031481d855a018a24bcf8d092e0fac40e4497879e3f4c41a8fd700ae125c38487951cc616ec2dc83cf006e019406980d901ce3be404b8fe915ca3e1224bc6f7282a1eac7ee8457092e3be47c280991cc520d61f4881d9cc63f9c7dc83cf0c46052c7c28f8d0be21c2438886f70f3a20747e99479082a105c8e98fdc903b0f3ca0983e71fba50547eb480581b20f8c3fa46d781b252d22aec1a70a7d137e0ea81cf03590f1e8c386f700a211642ae83b486d73a2c1e38dfc86cf17dc3dc42ab8b6e1fda11dc13105c108967b1910283b7170c036822480a71b340e88053034a154a029d3bd010e076c69d8053058e04720edc6cd03a2490c2aa40e98b72389401540539a5a0dac1b3808726ae163415592430d1203a46b7858900a60aa4161880501a609d40ed83cf2c7e34c46978d3304761e9a0edc1db0d9a074436b85bd09fe167c2a993b509bd201615592430eab00ac99e405385561a241b5875500a50aae36681d10aa9014e9ab836906d60d9c0298ab31b9e376c6e089cf05564f1a3fececb21b11fde2c596790b3616f230ec6d90d961b5430e895e8fbf09d43b8ce371525118e23187708f9f118c15c82ad1f3e12947d047ad88ce098c2344799a976113a2cdc68b0d06257a164c25f0b35044e16481128eb305740ad8bcc871f0af41c747458e8a092c1248f108e8b419c1238f188e5700ec11e8db88e270aa4a1982ba86631794372833107610ade15b893f1f8d1c0630085e509811bd615e82e28da705e4115828d0daa1b44ab846698b02222c11745f5826e324a2e3c12903c214a41fb810b0e55135e0d289ac884f23249a785c7084e4cea037c587047a00ec15a806f0e8a0832213c591084e0e4224ac66909ad109e2e485f4871f03cc1018843033245f20bcc023002608ac41041078b1a4e72048c1a52609018e031809101a6109c8618179020e43120bcd00d1d3e00d482b809101a6013c03184272186490c86683e300ca1c2437b858f071e50541db83a9218e12f486580f52442458c9d9857f03da210a048c09102f24312213d00d20ae3a7c04c8f3307be162402780630732523c1548415084e4edc867438f9d3e) (ReplayFast.packedGroup 6 0x25fe0058e7c926f002c49b4973801638324adc00b1d2d24a600589289287002c6f14925801638f2208c00b082103de00580f6832b002c0ca491b8016250a48cc00b1b8523ce00593e28323002c0c848e5801636b22e7c00b0b9d102e005840a8ba7002c2e945638016158a45cc00b1171230e00588f28723002c1c848a780162d320d5c00b0355228600591989107002c661488180163422425c00b2c312106005944c9053002cb5e48058016514a3ddc00b28cd15f6005857c8c6f002c31b40f9801603e23d6c00b23451cbe00588828e13002c8c546db80161b6a0efc00b03bd1c06005891a899b002c26646fd8016062c5db819711e51bee2c686fb284216ec6cd93b10c9201e4a208235291a09a4ad246fb8016080437d8e3d0d0a0064b5e825f28491bee0058d9b0c5e18b437d92030d851bee6cd86490b1a4ec437d800b28823384a4681cb03aa270421946fb801616342dc94091b3618b4317864926da4ec403c82c3288208d412f948d069254fc36d8269015e1bec54187a7110e179439246fb87d2151c36cc2ab1185199e25a80028c6b487c30ac00b2af618d2307cbc901122d6211cc00b192608e22cbc9a10c2904d61ae86630dda07d499480c5026a3a642cb92570da2182c30785b118be015433388a08d9b4f9c92c861581760cfc602460780161a2c30a45998d9e2492294c98d1db512f60f28ae2895f120c23b8a5c891305d408e848909231924001448982ea042c6f58ab8852f005414b8d0c882f12cc00143d3801639221b6cc7d06ad0ade42582b707b60f4c75942b7a20e0f8475a42aba5be07fc3d6403b86da3eec01d8047056e0aac1dac43b0df50aae7c4836d1f76395c0278f77006a0aac7e385871f7e0ed41e783e71f7a50543d287070e221d2c033841704150ed61b68fbb2d4200ee7758e571eee0aac7e391b905563f1c7bb824b0b0e1d2438d80d9236a001c01d83cf0fe900ee3a4871b05563f1c3c98f911eee092c8da80070b0e00ec9c68fbf0862036400293cf0e821eec1b68fbb0b1e20143fa8fc307b23ef42cf8bd10c4e4e9c1b68fbb266e4ce425e8fc1092214a49b484371f890db672b8f77076a3f0c1f082ab1f8e16141c98fa911ca0db47c4804f139e0e6c15684af135a10847ce8fc505023efa1dac3df076a4e8c1548d6b0575105e7d489731f110ed615584291f8d0db61558fc70852124a15bc2ab1f8e0adc20a843108523bac9b08fba856f034c15b8e57079e3ddc1b684171f750db624482b71cae3ddc01a83cf01a60fac1f38fc31f7a01447c4859900ca1c2437b83b5282a0db2244c2ab1f8e3ddc2c382b71cae0f3c0698eeb0496505c7c4436d88ae234c7df42b7856e0db41558fc70b1e3ddc12594211dd50ade1b68e570b1e12247e183e3056d12267c480d305563f1c2448fbd07b2585c7bb448984ea3ea47c480d305563f1c2cf85bd09a23ddc13886890cee161ca0c82bb059e229a1b6c2ab1f8e3eec2c2836d1cae034ca5a8f88882f583c7c4436d9f760f7c72b42b79f52239454942ab8c460aac7dd82b7082a0db215bce5707be0adc7c442aba6fe3bac20b83e71f7a0aac72b8623010e504c7df8df1078d105e311933f1f8a395c7c4804f26b63bac1558f77006a036421780650e1a1c5c39587011f210e1e34486c285570f3c72b838705560f647de43879cae0f8c7e142ab8016188c2cf82ab2d610ade7bb85891cae013c2ed93a307360aa43118fa90576239434482b686db105c8e98fbe86d30da41b69027049644821b6c247049a41321b4cf0b1ede09247a6432f80162102131c33f14e907f630388931a4d07ee48c855283bb1acc35441d785a621920e8c00b04c640fa029cb8f1101002e4ad872f12b6014c0eb81fd03a246ac0058d251a82077421b8d3913da29aa0eec053138e4da2005c1d1138e014c0fd800b12b6014c2c789c70db20774235832f1616355a197c00b12b607f46a381d7065e161c696804f0d3e3542005c1d7065e161c696804f03a2256c0fe916500a6163c4e386d903ba10c412580d92372002c3fa938d086e0f648c2846b1596382a197d1ab12b6271c0298d5f133a34b40eb804f03a2256c0fe9165138e014c1b486d903ba0db406c800b088610dc6c08e1508d6041499e823d1b9625fc30b84891c1d002e4e3805326d629441f1800a83a30744366855283fb271c712805283f710dc9b441d783ae46ac6d041d792b6014c2c789c71a5a07ec36c81dd0d9a07442aa9243230a075c6b391651a9634ac008846b1b324e6c02793dd03fa11646cb41fd870e01c437e41d786da0da46d9895b00a6163c4e38d2d03a2075c6b293691a960cbc6958d8b1ace459420a84371336013c9cd81ad1b3e20a40fe495b80a6163c4e3942090f721ec4ad8b0893db34a415c8d30939f161c98949c780a61b340e883eb0aa920c641895ed138d04fe21b813e8eab013c069832080a7014c397875480a7021c0298b3a93730fac4ae49ad88c61c941248ddc8487090cb1b49a391ba11a2113c2272b9e12ac8ab498783ca4efa4bec911056212d48ae497787be33f248bc3df0fa9090e12182491909090e7ff8243203d108e8b784230282245a4afce3b1cda39e226ac1ff1986268cac784d50db5252e04d818b10fe22e2359c6b31a0d0f1e02883c6925f1114a48413f9aba1e7c0098015027d)) (q (ReplayFast.packedGroup 6 0x16fe1f481068b7303642c394070fea1d2400393a88b6f2fdc54b82fb17ad16be0f581e71521169e56282fb11a9166656f8c9885d30ba45464517ad06491228ac1a9034e2d5a275c981120d132e0949502898700ac13c41938326028404d887f117112f647f8aa11549129610e8e8a84e72a542f28121097a2b8c1a3853325321af4949415399f2217c6794135a58e1cea090c15316ce29fc090813510be2df20a9c121026a2df453f8153168609c44fc81e704e62dfc372954282a702ec7178153024204d45be86570dca47e4133834916662d6c30080b7043e09643b483650d261b1209ac1352cd62d420a9c27316fd04d609a8a7f16e20484179815316fe13d432c867b10021e4448f8b6712de38ba0a9c1210dbe048413a89f909ea4ab41398b66826b00ac28b812104ea2dfc53f867115861bcc2658b66824300ac09a40cd88d60334090413597021454ab68b7116fe12945b38a7f115e054c17a82ef16862d4409a8a8682a70d745be8a7f16fe12945b381e9123e1e2c39381292ada2dc4275815300d6040c3e481f507b259cc26193690d1212345fd451785ca252a28acb8116fe27e424185bb16e113662f2885c899707a45c082fb2c1a1e2c3fd84cb0bc22dc2265c1e917020becb06878b0ff613cc42f839d16fa2d4427b91a721fe46fc9b641dd8dc20f0c3fd81dd0cea203c360929087871b843f6880d078512ae8f992f4894b09c44fc848319ce2dc20dac49d2cd606d21ebc10b02222ada1d2c3a524463b0c2598ed6878b042c0868b40874b396472f84a51cb9086e58e8018818709d406280c30e5d07f6479838a8227029c04f8297005903a67268e3b04923912015c0e903fa16bc2dc81130b6e09d400b821b19d609ac37885550a9a07340e785370056187c8c28437129e004400a846b0aee127c26c426b8ea256ea10dc5af0b72044c31185b704ea00ac139821b1cbe3ecca108ef50ee209aa10dc21b099509ae06c8f30843700ac2dc86870c4a187c139826b03fa16bc2d381130c4616dc13a8017074a461421b8013043616fc2c08d1b0c6e594c73a87a7211643f210dc2750c2e12ac28a821b1ece43f406c814113be28ec1e283d68a2b3c1c80b874f01b2277c51d83c51349086e2c38a630d2a3c5c79e87a310aa013ca1a82310e820c04187874d0ed6086c79744cb82264ffa255ce4b1cee298c76d43c5acd6224a0fec415164d044e089802a836700d4b1841aba24e0f6476441138b5e16dc2dc85a704ea005c30f862510a2461400a81ab23fe263408941ab835624dc2658840822716e40d985b7078a12ac2d785b903fa461400a801310a210dc343826b0c4a187c139924309c216dc31185a704ea005c089894d0bf6227c0c482bb13ee2acc49c8f231445044e4408231022507f60d986250c3e16bc2db85b90b4e09d400b851503fa0f161e284fe895716dc2dc84fe83fb1cfc13a80170b4e16e42d7861f0c4a14541358273248616dc31191ff131a5a8422881ff09561e9c05d8533220506ce2d785b9284207f4270924304e6187c312826b0e7e16bc2db86230b4e09d400b845107fa07fc2c088290c6e39d41658517057606cc1208ba7127227dc50285eb1755145e13a801706a61664a39411385960d6c4fb82bb0482044c5d380bb125a2eaa0fec26b0c4a187c13992430b5e16dc2dc86230b4e09d400b868710a2461421b801303fa31e4693966b099e25344c686db03a247fc2cb8357007618ec120867c8a2b50c428a89370356216c2658516935f0ae4001484191761b6a07bc17f1082008c59480f6935726bc4d5497f899e25fa325c633057e192a595d0f9094e3eda059c0b30ba12ca612e8230964f1cfc0154b099b0e2c22445c253001e222a0b1c01302c505fe12f958e816302c40bf41c18162070216cc0b105b1202605888088bfb02c42fe4b258162500a4bec0b1265524460588c028e7702c439d470581621c1239cc0b10e711b1605886c4902b02c440a47dd81621f7239fc5b926d1199e311873f2bf50ac6158891112fa199c7f14b1fa9da0d6a465c19106ad20a62c688290b0122764659393113a1634b588b1f0b012c8ea3d83d30e7d1256ab383911b45070e24a81c327612c861798864963f17243d64a5d83462242287c50f09990ab627c8e3484370b4c156821a8ac329742b04b1d8baa228258dd2e712e52c6675784311c852c5e751960b1cd52c2ea50903296134b7c13c4851a6d600aa3e7ca8308c61f3c15688511f452b960d391f8887b078c21e4acb91864f72561c4f726012ae63a28efa930f1b9c7b08986951f2bd4577847b13bd0f1e87a83c721dd29c63d38f5714750916771824504963dca3b8cfe51dea092c7c042b3a03a000c15980628e873e5413c44ab8e861dc411e824b0955089e113800289573e6485784ab215505fe09d814102fd297621584291e31252e4fc8b7b08f62dfa005c00b129520d6005883489ab002c26a4a51801638a22cdc00b0b3527b6005954c8beb002c2fa47f780161fda182c00b0609271e0058c92884f002c2134495801612524e0c00b201126b60058f92831f002c0c7432d80160cb24d0c00b13810a8e00582a28633002c18c498f8016263a0cdc00b033526760058c949337002c5614515801614524a7c00b129d25160058944931b002c6ca419f8016067a006c00b0019) (q (ReplayFast.packedGroup 6 0xac1b781f104d62bb457f956d04d22aa4b3d8ad902ca026cb2d95fd15f213649f782d7069a063c97744d980562bfc2f2826b15da1b843c387890ec21f9c95392f52d7208742918afd0a9e13dc567409b96020dbc0158aff10ee028404d88b910fe17dc2fd884713f655fc9f743c38d7a1362135c02b15fe09ac13888ae84d700ac57f8a950bca0f3c3708ae304e60cf42aa8b0104d60f0c3fd86730d761b0418186a88aab07c454a833d00562bfc2f286e10dda154c2aa92c30a4613e457e8afb091e06de94b81b7106d22be24189e0913b13f40654893843a2502435c5bb26d109160a389890282091242ec4f70195216e5ea8bf117da217c54a40e981d2257c12582471d750eae1d592c890a3008c03c882089670414259812c85ef52fc6da8ac105ee2c52422c1eb03ce2ba2420c3cf1d9920063008d6c8feb2e4c17d8a848fdb1b7c35f456f8a66350a2b2c5650ade39d21c1c4f907051f9627c93088faf1bcc0fb87d5a47a154a310c6ed0b621eb431047a59c82041237fc6ff227919f6ae38017134517862f08e331cde00c4781408391ba00b4041846a89630414757824908b63a843d28e55096212cc75144b1808e19f42588eac8f4b116c75782491d421e7e03c943b138231d239bd3170107020c0ef468d92861a32257ccd5095e33dc23c8a5e8cfb111442245eb8cfa17aa388c68b0d2a1a0c4cc47078dce1b945ed46ab8dc631146e6466f97aa282c2408bda8c9b5a0c3cf45518dbe547c35544d19b4a09021cbc039245201e40c581970cde00b41cb825d0e11114e219864887fb0ff4702443b857e18cc32644218d120fac4dd81068333167c0cc441b8b3e16f21e9c3d31b45007e008801f003a566c42143bf8116023405d4179804605e415243b58b1616f21b0c5bb01cd0a2e08e83c5025908f633e811d025908662158550820b00a4755409985162272014c09900525a840148099202e43842c483df0432417408290fd0fca106a082c02b21c20f7c04c810521e234dca5a87d501a61e5437b9187282a08f48758cd527ba5a0c9fd4219a1c20f7c04c821921fa188c0828d371e09086687083df08523c12014c099202e032c87e8587079e417410c90f10052235c1da843b01a6369439b94168053032c1e790e100521cdc1df8f048053438410c90f1019607fc13483bf019643f41e78099202e3c141b082490051086682e80cb21fa0f3c04c9017043243842108f050837583c1b087370492034c014c2a921aa50ec0148e1c843341740278099202e032c87e8587079e00d41f390eb083650542e287a5211e1c1c388874b00f2086403293ab04a6034c1249341098656941a590d4847b43c422b91751b5e1342082c44123a5026682e802b047a405c79e91bf01b202648708105282643f42c385b908621c0c1e783d9211e43ac0ff859f04d216f4507843719ad041679e90170132438406c804f047a43c469a8453020a1c54096870b2d820f3c7b590fe847b405c79e91bf130a08f43119409211d134696a908e83330fa4268418d831a06640ef428789f20a1a020c0431b1900fe020803f29311eee2b785670b7900eea87811d00751e8e8fe87ba8d2f22843dd85bc8c872cac87e43db8bbe32b2122c2451dc63e0c11e8f9880cf2c54678806114dd015e01f91c300cd00ce02b83db0c8600ca28dc697237106b65db81ac8a33146428d479198862b0442f8c648ee3217c62947398e721f5a3b5c23f1b6d1c8e12585b88b972dbc60340cb8c464df48f5968301964c043b9956d03ea1b2422184490a6e0fb4afe85ab127a2e246d184db244e127c07f8b1f059a27dc39140cba6fa5a0c8f586230b1650242f781bf0b961dac221853704f21d448ba80cb0b7607540e781d91266368c2aa80e70d920d5c58184da8ed7188c2c585ef281247ac2a78769839e1d4627182788b7b00ac2de473b8e76169eb5083eb0b1e46a43b945998b4e166239fd05f22024064b1e8eac8e771cec2c791a92d420fac02394632c0d00867678021160e11d44f4473bad420fac023858f0e761cfc8f5919b2956130c41086d1126a0d5c41182ca8e7f5a841f5892f28c51ceeb5083eb27765a0c04a43b5808e0ed2397c92111951cae23c8bf48de328ec443848312e91b162c795b724ca16f234ac95311411a1e04a919b104118963a6876b1ab24b322fdc90d15a6196c58744a386b252bc350840324f9107643588628727113c7a88120825b04b47d5858f07263ba420e8fb51efe50847d985bb00064db42518fb0883b04b47d5858f072646a477443939caa0e4c7db8f75049616e41e783e307b23ecc7d6859f020e000a1c9c5fb0c4603640968fab28263ebc20e86231eea163c7c3804f2d821c3438b872b072517ee31183e307b23ecc7d6859f0b7e000a1c9d4091f1d04b61c98f75025a39522cac59f020f00ac083412d800600ac09694390c4904b67c38fab0bf63e3c7d580370b2a16ec5918fb7047e04b22cacda30b2918967c38fab0b2a17ee04c8ee88b2b3dd47db8fab008604b411f86fb1f1d04b67ba8d710e921e6c1ef8585073e04b400184150b2a4d7c2188ee8825b10a47d54029861e510403c89610aee2ca415294ad12e6005409688b9005117ae08e80028bc300f401b80431c750f5e1eb89af1d610f5e73594611ca10f161e283d714f906ae0d583df1da1) (ReplayFast.packedGroup 6 0x32c1cac58b116609d4b3c9261124e17cc20a81af079e0fa41f582710b2e28f219ac2750be60294051960704ea0f4a185c59d07690bce67882fb196907ce1388ab2838b3234723403b83e62fbc0148a1705e616ec01d414f838a05d40f98029142e0efc0578a9d02162fbc5f3839500c2391c1d38e38805300a45fc8a9d038a05d40a78bdb066a0c2c5da4335866a0dc2185c14f17b6071454e802917f2139c18586530f810c2e0f98bef007655b45f3839504d2053c5ed81f317de07142988a9d021600a45fc84e7254609b43c5878702b61f0c3bd8bcf0972235c46a414f925e00a45fc8a9d0252071408581e109ce00ec18581f317de14c48fc8349179e380c3988727029e01846738be6861700ec0e28a9d021600a45fc84e702ea07cc5f7811d04e2285c05783bf1dea13f4179403b953a2ffc0e2810b02ea00ec0a8c11d092100ee54e802917f2195c0e2810b09ce0784094803b02a21ca43ff890a80772a740148bf910be2f6c0f98bef038a14c40f08175007647e450b832506920efc3f68bce80772a7417d803a838b0fc45ff81c517b607cc5f78271142e16ec17941c581760c2c1f88bff153a0bd45da82ef17860de45e7832b0dc607a41bb878f0f0a00a45fc86ed038a4b0c5fe4379869a33ea185ca9d03d202ec0f98bef00522fe409486e306f21e2c3c787890f861e143f38d9d0a5e014c081810d176a12ec5e7834d04ee2ff4348848f2d720c2c28244bb8d2635d2205c1f104410fc60148bf9153a102c05d81f317de12ec29783f089771bcc54e82f90d6d0fc605d802917f22a74276865723f20c941a58bcf0d2615420f9c1f317ce12ec5ff828319ce5a8c05d8c1b17b614dc1f88bfc89772a740148bf90a762f6c379930523fe148c29b80bb17fa042c24784ba8a7700a45fc885f1539102e42f8bda83e707cc54e802917f20a0c5ff84e911ee2f6a0f9ca9d00522fe405d81f317b6306c2748bff07e22ff46548dbd08150fc63718a9d03c20ddc3c787850f161f24014887d17f107ce0f983f117f907ce0f98ca908171cac50b43f1953a00a45fc86910b06018449742f388fe2f9a169c53b24a900a60148a9c807709c45ed40298d5a0b4c01d872d09ee21cc5fe86f323fe2fbc1728bf507e22b0c50b8bff09e600a45e1866d2d4e102c324914e805313cc36f81e70f060bcc014472d80760b4c379872d09f224bc5ff8be700c25a9c5da864905f23ac23c1c2f3233d1cb68f582d28d6f5a9c5da42d397b607a4169833906562ed45e786ad17fe0bec27993c30cb22432356c03b03e213e4b3942d380761b8c0f483770f161e243fd87e705a61ab435b8bff0dda404c6e68bfc8d6f0bec90984f31fd91ab616986e303d20ddc3c487e70f161fec27084f917fe0bec7f842d380761b8c0f483770f161fec2978bef050e2ffc17d84f30cf100ee05d82d317b6306c951878f0e6a00ec5e182ef2afa1f045ff84e109e21bb45f38ac3142e14cc05d810b2a42060c5fe83bf0a6e335a01dc0bb05a62f6c95187890fce306c46e951306b600ea169c2d3176a59ac47f42d3817647e41928349179e056c1698bc3125a1e0c39a86ac85a702ec8fc8349179e056c349832503c224d45ff82ad04e20b0c08586ad2ab6285ca95812d0e5a0b4c35b82670ec21f645d14935ab1a02ea497c271142d24b646b91ac921b544c5e148ff97860bac11e48dd817614cc5ed86e3183654cc5e748d784f60a349728bce91ab1234247891d17f90efe1df808917dd119e0d784668c170dec13c446788ce182c47a48cb961a179454c48b9962a179454f449794d2125a457c9e913a6276c2e089d48bfb05742fe489782ba04d244ad2a329a2497a43ec3f70d76132a388c0791c321c4243bc657029921662dd8e2490a3225476443c79e860f1c75845718ae231ba41bc5771306173a1ffc3ff089d18961698624866f4ca444b4335866e0cd405d422780be25ac11347f997de283c2418bde8fc3207487f466585060472265c4e70995074603e81d08c7711fc42c412f8cca04ba2bac01310a115962ba85648b7f167c2df41b3808606ca14bc023052d0b2630f82c88bef174c2c0441987b210620e0c527038101fe20a807e8a43380429045c7903a439a2c1c4e70b8d063e0c7947e863b00e418e45798552160a2aac4171ed106762bc819c89b328ec43d847b110d0c4e34a863b11410ace14682e0855f0d6c1ab83130595018e0018063055e0aca1d8cf43103a3c2a181c3bf0762023c50b8a03141214d42f186e10c020c0c99343b1817627bc4ff89f30bc61b841d844979c7e2fc2139c5e503b909b6951833f25661ab2135c27323f2026c090826d0f6e00ac1358aed13c2155457f86e1152a17940448c4f15b20d24673848884e700ac04d84d884db026c0158aff04e6026c090826b15da55b4244855500562bfc37091f904da2a541a484971551155604d8533024113661398afe81fb026c090802b15fe1b84580853309b2155457d89fb01fa1fe43f385f7064a4bd454a45f7a3f213622aac26b07e62bb226cc09b024214cc0158aff15c621f42f28a94813709ac576809b15c61bcc78d930523d60fcc9618b010a46138457d8afd0cae1a440a695232425026e1358aed00562bfc3708a95013627843f0847b0f162be43fd82e51e362bec4fd8b010cae19ca04dca95067a)))) (q (q (ReplayFast.packedGroup 6 0x1a242c684f7084e103404f853d089619149d88d77082510362c6868901660f4c210810709ee109c0618a7b020e0aa420683cf084200ac2df80c301661054344858d08b21914a9f84d9095338849d18f5e88b3163434480b307a637bc210810709ee109c03d843f2762104c98783570865109e22a844f0a6e152432293b108261cdca9f8136881b0f4c0598421081a1bec227440d8d3637bc210802b0b7e0f4c05986d908a90c0e0ea81cf11c614720fdce751565060601f8f78818735ac05983d3020e0fac2d5818108aa1a242c686452762380431695bd0a8e030a0c0c1070b5609d42df80b30d12163405280a301be09a4138864502a715dc2bf94251122114c1b681d3137902ce059810681cb163422940b387a60fac0a980b30eea07ec03d818109ee03941f480af2776130c40993a525be103a0fdc3d307d6054c05987750056060407283e90d12163471380af03e207ec322953f09b23322059c18101ca02cc26140578282015a142ca67004211cc24082fb149502ce18185470b560f4c0c0815307d20fac344858d0166135c22940b3a5be599c7a888ed16d6134414286cd19121e9c206953f01650c0e1e9802b030203940a983e907d61a242c686490c8a0c0ca9f92df29221364b33430383020394261418181ca054c1f483eb079e1a242c69305084e060413391f926da19246ef8325069e0b0c1a4949105520c0cb338561290a071402784590282233430244599de63b9c3b68eee8303187c0c040e584e206b413a815307d20fac344858d0b5609a407296671992347c2a384592586144c32486451c021bec2e9883f06da10ca22cc78123bd03960a983e90d12163407284399bbe1baa072c1f509ee06b413a825703e6221c204847310f6361cb2d80c50f020aac6dd86cb0afa565c92b92c30b2e0d5c41f80e4881309d43d385e7110d054e21c81530b561a242c68271081110e60a9802b0d1213842c684f704d209c41358645096234046608c2703d2180424b964c82a712a422c802b07d20f3c34484e10b1a10e427b80fd0c9219142588d0119fe2984660847b123e1f040a9878b0f0e048496f8761291a309c65180b70c0212ec12d897d1a1e196c43244b18cf21ffc3e58729131632ec094865709961d9c65e81210a7235da22cc4590953005c2d583d300560fa4344858d04d64c148fc86f304ce192432293b11de252441a785f70c5a0484155824520721edc0858bf11a2a2efa22cc5ab0d121634204c8470c8a4ec4316903887bb05041cd43d193f604121c3c40907a63abc1ee83872d0647ac01583d11cfe39ac082858d0952335c3b9845908364db413c86b51d4a3aa412983cf264912a621b9375047a3a9c72182a914d5116666b841b1091102622c83d3070e0f4408284a910d61024aa244a9962e13c4135445987a61162204c3d3081211667578b19085a10a475693751d4510261e9838707a216ec082903b17e10f4673584b113290e1e01583d31d5e16fc752838707a20f3c1f58ea3085239fc7358b171b26116c22b8459232a3a9a1e8c387005616fc1e98eaf09a63a8c75283d10ec50e1e015838707a63abc1f583dc820f041c34489ba87bb39ac1ee8e430496105458b83cf10e50f761e98ea3082a10240828e6b09620f7458b44099d460f4c7578585005610542c685bf0d123a942ca83cf09523ab421f8ea708b212d409684090f2a1bdc3d58e7e896b10547788e6b162e092475044a9879e105425484b51d5204b427d82a910f916560158ea3082a2264154859510fb4e8c735487387a63a8c7218eaf0b2a1904735459587ba0f4408285951d4920fe06281f5060a596a404c11d15a204b2402c4f70ee51fd62d8888a8fdb1fc43bf451b80c2146a3ecca1913a6217c50947c3abf202ea281c8952a52140c94b478397a62f845648a0d17ca02e4147472d878a000a395c3df07691b5e5708dc915ad1ade141968323fe498ca2f84df09fe1b2424f846b2bcd18ee31d84ae8d5b035c39c441b8b1e0f9c20d469d935e2c2a34cc4f919ad01f603e808508dd19b617c8104884b109488243d380560f4a329c46b095d18161e7802b0b760fa47a780512666161c7ad8da31eb10ae67aa82b9094e3d4a15cce4702823c0c15c83cf0b763d6c318933b1eb2273c789459d88f62faa2b6c5f32ccd1546b35855105ce13fc0e682208aa3198c27f453b8a660224a90453182ba09b2282ccb7067e2de225cd4d500750fc624184771496278c1778a38877f227c16743b588561b5a1d3c5370a990e5642a944113650e3e34c869d00310cd60ad869310110c6e16d824b1a790b563fa8b6c854323a4470427f9e3a0a820f6c597063627da0d7c2a9117906b60d6827f035e09c41a941af84fe09d42c581bf035a06bc5c485f3116609c41ad883f03da029416a844307460e3c30242d5814a14f4226427f8c3a09d42c581bf035a23d419a81af171217cc1ca891b019621741f5854705aa09fc22643958d9209d430e81ad11ea0cd42f980cb2a9e495c08e844905760e5219ac5c90aee1eb496741ad84ea16ec6d18275035e0cd40d680970be602942c58447037e032c5c484f704ff24ac448877e835b0cd493095fd04ea17cc2b688f5116609c413f81ed100a22fc29e81ac84ff49841ab827f057a0a4c58281f510850cd613a83d3066a4984afe818f0552) (ReplayFast.packedGroup 6 0x70c0368055005e0f4c03a8077020e2154074814b04d63d445b585ad24b2240a03bc991016501d61e98055005e033412080d680db00bc8f580550b1a377c012802b00aa00bc2c686c326da19149d883d30c5a01b403a95690ef901d602a83d300da1154291858d00724ec473a86450c5e0094017807500ee21542d1824115ce09a411b96830dc61d9451d831f02aa352203bc10700eb015401586c307a60f3c9d88415004a00bc08289910a0e0e1c06c877d08ae596c24384e709e629b2036c58d00aa19143178649058a00ac36183d3079e00bc1d1806d070e04144c88517023603c418f81c7201e435c2dc8f3480db163401780550072106c01f83d32762009409a810704d240f2012c055005e1634009802300da02741f695f11bbe192401296832bd1009602a81c3010616340128ddf276239d4036802f007e04dc4dd8075026a02fcade4075804a01e403b80750e5d027602a802b0d85020e01580550d8600bc8f58387020a01b40128023002600ac02a858d07da1934af8941b025a00fc6ef936d0c9219149d8814315ce39d4af4862f0dc617ec192816b06e61e2c3c487fb0fce19d458a92ed162501b602a841b0b3e0f4c04180930026163403685bd0772070c011802f013a0f440ce84c2810701542c6859f0b7a01b41dc8025075a16043198e75026e070c1e9841b0026008c00d802f013a03241ff88471ea21dd422f84070a7e07c404140c980f23a2c261409d81924c047a395bc80db01542c6802f00da02fc0128023003656f43b98c6100ee01ec04e85210a7d046632c89868127347c03d966680db0154015859f00361424b3581c307a616342de841b005e13641c3806d26da2a0a036c1c9079e01b40e585e10232264428380d901261c543858065009e416c18690608233008c00982c30c72518c08c41cb80462b34aa041c9882a15b403d8d1e810b008c0098279018e20842ba808511da113c32941c3805e47aa09ac02f23d600ac13c92df00aa163421c84d8820f0154017810723d63222083c0d7020e01542c691f903ee099c1a48439131d041e02a8106825715342a786c92ba5035e0158055005e1634095826901ae099c3d3953f111609943578742825700ac0178d5b00aa09c4083c7a700aa163421c40d784ce3222066c98901670414b338d9080ab00ac0178bb9016600bc02a876f023901562d4801700aa02cc492802f0ede04aa059c0b30b5200bc09a8201124a041c02a80d704e2033209ac02f177204d20bfc96d11b104d601791eb026a02cc017876f06b627dc1504135802e16a401780552ce647ac3b4412b8cfe0b04171858d0b520b0c18e85bb1ed6005c02a83d314f609048fc80bb002e16a42dd867f005e130c3a885971d1618340ec95a30f5a137415b838f0f05041e00b8925003218cc31886fb005e16a4342867f0d1a369c12f80b30b760f4c13c81ff1c3205fc009806d05ba15ccb4f874f0846245439287cf074a107c125851a81b7051cb29814b1311035e2d4867f0d0a00bc34682c90df628ca066c35b13ee047415040b3819a0c942d485bb07a619fc342802f0b1a2ee48f5876f2ce6335c00b81cb020e02cc06b83550876248206bccd70a461dbc5dc91eb1062005c02a85cf026a14dc06b80db025504d613584d31ea104ae4ee848315d102ce00b867f0d0a00bc34682c9039202ca083d4c10df60db206dc6ab0809035e57986ab15c1033601c91f901ae16a42dd867f0d0a00bc2c68bb92ce6073443780db0e322bd44f4805508f2173c58381c90199036e66b85232ce6073c5dc876f1062036c4e889df07e211f41358ca913ba279c19f86aa81b7120c23d8c3115de01540e485cf08d5035e8fc85bb005e04141c383e317721dbc57a89df08f6120406c8aef04d632a44b840c3805e04b40828387094e3cec87c8c35211902ce00b84c306a2097c116882881631964054c609278a4efa02bc657130d00fe9b681c2805f35ac01782c3018600ac2df840d25be20ca003c007012500be6b582a90b1a02cc0618017005616fc083840d00ae18b4319857728d24b7c22b83cf1bde10841e984150d1210cc192802f08aa113c02585230a8e0fec1b3829b0a7a26b417f83490152075c01f866b048a22ba01fc0d91e2a00fc075824527460e6c2c28f08807f035c06d80d9017600fc3ac8363016204d40958a988153163434480b30186005c1e9802b0b7e1084083840d1ad6015c017804b0c5a11542a3843328d20a6c4d683cf082a14f41c389890a0e0364335402f81661084083858d0d12030c01585bf081a4b7c00b80571ad610cc71880a9005e1bec154863308ae0f3c1e9841509864c1421f84a903ae0f741fe8d21084e37da0ebc4132746399473881d71cd1104e7408ebf03ae3a6a1fec3dd1a4237dc209823f0a190f769d189b123e216143ca83dd0dee3df47bd40a9a8d202a217fc02b0b7e103496f80c304f1015e1fe8646807f00fc944804100ae47c42c287950e9a112c17f83dd9fea0f72225cf7112ae3dea02bce79206e3fdc2258f82807f00fc763863d1fa2015c818403f88b23a0472c8e6f1d7e00fc25f962e88b3109c7f98f792052112e4ab942925a5109e0d98587082605042868f8b1f9610643b54413ac5e1d2438789cf266a41aa206c02b0d12163420682670de6174c322440d9ad6041c21083d30166)) (q (ReplayFast.packedGroup 6 0x544c146813985c20b8c0e686c90719035617d8c8b12ea09d41348af51182180406a8ad72a26527c3ef833d25265844ab286c70f2d035617d827515ea09a4460967b293d031606a8a5b04ea09a467888c10272531c2398ce5018a327cb3d8be8818b031413a8cf10bc6322c4ba826915ee07a4a89828d0476527c74c833d03fe4ba44a08cee8273322c4ba8269118209d467886e315ee07a409c850516f20ddc3c787870f0a050c64f828d293e17942818cef0a6e1a84201817e82871dec9508be88273322c13488c104ea33c40fa80a50a7a050ca4f967b193d035606a833d17d1035657b81d7298e034c37181e9191625d41bb87870ef600ac9708ca919de1a4406a91ff24021b243659565193e49c40af821d12223e5405b88c081ab33bc37181e906ee1e1c1af8b791fb6057429680d51aaa04e438241d7890200ac17941cb893208942ae8bfa837f25d443d84791475039e06c8506819b0b1c1658bb706ad0176311859300ba461400a896b03964cfc0669413260a559c0df8b8901ce075c28c925326c6256415241d780ba25ac0e580ff267e164cab381bf01ce089c02e87f681cf368c1c88cd6819b17cc22196791712164c0df956700ba4d6ca09896b230a004400a86b680bb005c2f983a30886111c11580cb113a07c41f28da301ce0334a2f84df00ba237a066c0cd03ad08ae2f984430b265024ab383a3113a4c146d180e706b60d5c0eb82931751075e0eb896b039507ee51889310075075e1f580ca8397188c2f9844303ae072c3fb87728397075c01282cb0396536c2f98443282645d4b4841d78be6110c2c99409037e009416581ad260a51cc1b041cb839225ac0e49243019507260128062838f37fc4d78bfa83873b2420b8edc813b0274824419dacd612745c3411facd61274947921e807b00f438e40839ea20674656808304ea09ac0f48cdb24961e1c3b080d32b7a3ae4b2d80b5183a307c12d82592526013c10e95a91e422f7a041c2751ea20674656826b03d2336c08f84e103ea3ae4b2d9673183e020c949411f9ea20674656826b023e31fc5ef95fd0cee531c4ca419dabfa49840fa95bd1d72596c05f8acb015600a472d8201065e220c70c86950f75065653b802984ea53fc014417f919225020b5c22b1359054e135810b0241052610e824e82870d3490b413f8f76106c3dc413784ea1794a6141358bea26b2097c50f093d0466374870717b9041e012895c8203198c012930c81fb41c42a1824b079503c6431841d10cd0396572930481af581c08e40cd857a4fd2064c58f0b79030e2c3820c81672dd43c587fb073902c60d680e681530a043ba40a1932e1054054813f0142491409640a18142129c79d40a9815210c4217910081533d042168f3e814310c425390f8813b105c819408384ea1d8c24b84f5107209aa03cce87110501deb3389cb0b16188c1c48b7280eb24642c8849480db00ac01d4057859e0b2c1a4936280ab0434001404da5561274163403f8bae138a019ce1113d500962c6805500da192c01981c300ae01dc21c93b10c8a4db403a82c3013a16ac1e983cf004a00bc1ab803f01a609a411a8947053a0754930804d008e028c3928409108d0136154858d00aa00bc0168153009a106c39284632c760e9201fc057013a0f4c036803f020e01540e1802b0b1a192c01980770872221c9b6807505860aa41e7802f098629c409a841b09b21c942318e8b0bce4e8c37d82b91dd901de100825729960b8442b8356807f015403681c300ae027401980252cd6095c2c6802f00aa19241618645007e02a4097841b03a6012c37d807880af070c04e803300da00942c68055005e04141c380572cd61924161812d028601dc05086450df6020a050c0550b1a015c01780a103a602a69b686450c5a136a050c0550066070c02b966b005e04141c3806d0c920b0c096814300ee01e404e4083807e04bc20d804a80f316342d5836c80ef2184438888d023221a202bc387005e04140e1803300da0154192802b06b60b0c096814300ee2c545428b0d00ae2ba203bc105028601dc03c81dd09ca232a03ccc7115d501de03c80770fb60774575407780ee179454840798d821af403c80a904e62a4203ccaeb117227f203bc8b91aa6232a019c05500561b0c03680250b1a015401783d3087238049b686490c8a4ec4161834f069a08dc03b841b0066130c09a82530186011c32640338b1a00bc02a8e0100da00ac21c936d0c8a4ec432482a905860d3c1a68077083600fc012823707a60f3c0698269006604141c3812d02865a0c07e8839165500ce3d38599097a087c0bf807900663a5474984a71ca500ce028808320aa3e6485680332155020e45c88cb2c7613948024079a14e414c4a489cf200101de02a858d0c960094015802f00ee01e4afe81a90ee501e602a802b005e4b6c26c8a8280ef0fb431684db00ee01640ca946280ef24cc08092db0142012a03ad43d0f5e07ea036c07500da00e4012802b00aa00bc2c686c30c92114c1f686fd112101d603680472be201542c68453138200bc28b8a7a80db01b403a924100aa039203ac06d07a6070c02a80752cd601dcb338f5116d61e9c1a382410b5a49645a7407780da01d4b3583d303860154017826b00ee04144c88387177e2f545f88149016101de03681c300aa163421c884680eb) (q (ReplayFast.packedGroup 6 0xd0c57a82eb190609c4133810114b2308427c81e719d204a416c815f258633b2029cc4d15ea04740128054809333c40248cb50dce01bc5bb8af5018e5404085885f1012014c0968ce9024e320ca8991ad193a0af4a02832921b10126037804915e901be6788af500de031c17c8375189901be6788af52a02041427f807123f232d40f493c300de1964195833919063274a898c4c80e32bd4a80810509fe33c4192806f196a0d3c626864901ca0152037c0b32cd6320a032ccdb11b633b2024ccf116ee2f9c1a381e10dbe042c3f987d119da202c66d403983d21b8c1b78ab106ee1e3c39a8b77007200f6299952080732ddc01c853119d900e604381e90dc60dbc55883770f161c9c5bb803d007214dc671804914b203640328cf119ae1a642708ce9021604a4b044065aafa2dda024c537082a14043c387610f1e1ec43c587c901a656f475c8dbd091602d41818c2119e21ecc2468603254e207c37b918725fe4d1c1db845c807b2ddc66d808f007500e601c836f19523f6201cc45703d21b8c1b78ab106ee1e3c3c28b77082a121465487b319da461c92f93cb0a050006afe9261000222cc0d682750b1600944378dbf0b1616a42f789270aee3c72000c2a90072000401895fd24c2063c0bf403181d2041c01e83df009200c481840498492091c7ac403d81d2034c01e963f0e8900f607480d3290a00c40328ff6806303a41268ab90eaa3c0a000c0392bfa49840c780d305520124060800102fe041c01894851cde38ec10c803d00e2399c6eb8e72806300c472690211d8d00c62f080c30e921e6c8f885871c8e10c49c6806f1d8209a40ff8e8e8003030401c804901a60aa40188035040a57143a4804f004a1c3c3cd82cf0002052c83c85b923e23c5c9218f12806300e402495fd24c2063c06980311fee00940b88107290a0196a5a9030806357f4930818f00623bec012875502e23c0a018c039009257f4930818f01a600c40be804f0eaa019432a82690e1a1c5c9b3817702ff00940b8417d804a3fe20bbd02b03fe3ffa060c039009257f4930818f0176034c15480c102fa05dc39f812d032605fc012901c832739ac7578b19251229ac7518ea7086e4dea0bfc5b92ca24182060ce431dfe3c3cb1e8f40809357f4930818f0176596c13a803b08ee47e419f8bd680730aa40bf8025059e0b1c079827124c2034c01c81f52cb656f442180c10092041c5b58193159614243bb83cf2cd61e9c7804193920e2e0c8058c1682ff09041388269004a07fc16782c701e605fc2d885bb1d063594041417f848257f4930818f02fe506c118417f848207fc138899124c257f413a803919c20acc08d88870b66384c43d81f508e6210c42383a30b4505c647e82ce829f3fbc1da901081c7038c872411b84ea221c4ba84772cb621ea071c0d31d5e52d4830400b808a1c24005811a8127007c13492bf1a3e07fc6648093042209c40a782030326038c2898d3f03da33d20a7c21101c614e4acc823d1a7e0b12071d1d50af6064c29f401f84e209d400f803b03ea47a495f966b10b6599c23985b6803f09c40fa80e3017e3ae48f492bf003e009407095fd05c208c447682b3061e0b5c4c840e192ba034c07580f1028e2f1ca5a401f879e03843dd866703ea09c4134814f003e57f41978f44829f09d41e7814f08fa09ac5f88bd52cd613a45f6401f879e038413a81f502f6037c012966b01f64cdc46180110476016c00f88c5294a0b3c58d40e182e20f3c070866326522e1cb359337004a088426b849d12d103860708171abfa19da0a1cee508a104e63418275089e213c30340fb89fe02aa01bc037191503560228396819303ec559400f801e322a042c58f07d60eac8c288a10026021203ec6490e5900de063800f293e00dc37288c10c020d9403e8975066217940628ae1191e544c146956519622d943f1865709da04a40648cb30d2214b440d88148193527c01b8657123a05c44a0848d043a07fc262851f0f8e14dc3ae81a1298d01f600789750d9e347403e40c78056570a03ec8c1293e1a3c015807d018e0bcc17d8331191d031e65b8cf1184606e464f407d95c22bd40dc8ad6806f031465b400f92ea01f401b80c7001e1b5437a407d92ea01f4a4f82892a7e09a4b35802b051a33ec2b2800f285e0b0c6df80c909fe487c07e40c792ea1eec03e8237006e099400781d916a901f6129807c806f25d4129807d2cd61eec0128237058e0dac250858b0b1e00da042c7bb046d003e4ba825300fa0214129800f0f76163c73a902f094102164ba82892a7e59ac01284ff1b5101f64ba800f191654fcb35801b018e1b4c117807d0daa374c44582e705c6073412f95ab004a163c01b82bd09fe07f201bd49f12ea0b444d58243136e00dc06a899f042e1d4c387821509fe0e5203ec97504d208bc00d8013051259ac0158821027207341738e8d0d921b3c196807d0b1e0c2c042413992ea004c14488210aea08bc063966b138e04e44ba82e3293e004c01580251b7e13fc24e969f01f904e636482df121e163416582c713da069c27f930281ab0c9467d8978818b0d7c4ba80c505f61b9c06a89df02862b5c19586930d621e1c3bd817f154e59ac09c8af104f6195c36b91cd061225f453e8af3043a17e496186c91f2905fe4ba802b15ea18043ee86572cd62bc20a1cc8b12ea) (ReplayFast.packedGroup 6 0x30e00089d08183000450040bf800229ba05ac001143d029600089dc8147000452740a180022922049c001141d020e0008a2e80ff00044f340178002005a018c85f2afa2e32016c1e524d500a643c93ee803f011406b400b884a4072000c02d035a55b41e780310052002cb2d95fd24c20b9c36486cf2602495c138802507d6007c4b1853d01c227140008c88801700b40d683cf006200a40fa85a701be041c041800b004a01fa005c0df19b2002a041d66b11e612742bb85690afe39d203fc0d3106a3b6483989af2c7d00b601880292cd607d401680a103a6076409895fd018200944ad810700fe59cc8f58841006d01feb3584ff0aa2067426b8835135e0492018c029017e00c4012802d2bfa0764b3580e309fe15440ce8082806302fc014966b03ea0f3cab681ad00fe028c06f8dc504d209c401280e307d222a401880a50126216a052c107010e09d4069899302da116c06380512036030c8e28d1f199202941548c5f0a2a2022018d425111e15dc01840a59a3e33242f384d718be30b2051c07f017e00a4b3581f5117e028c05288b10d92495c29b80df004a032203fc1ad2ada0f3c05f80292cb656f403f801f020e02d409740bf805202842d395fd05ce1b241f59300814300a43ad802d2bfa22b4945402dacd619dc17384ff1fa900a60fa8275005200b4b2d95fd24c203e413881370076028427080bf07d64dac921858f02f61c84b4f84ff025a005409f8c7b1f4a02ec23b810b152d02fe09b80c101f200b4ade80bf2cb600a4083807f0186046c1e781950f761df208dcb170236141a050c137018203e401695bd2cb600a40829545079e0284083807f025f2c5c28380c3023716e40a740a1805a09c4014813701f20414aa285ab0b664c0436586c70d921dcc08d8025018257f4ade841b014213744fd853d086e0e8c11e85d92c0e0f041ab411b804a030407c802d2b7a02fc75c802903fe48ec0d889970aee1eec08d83cf027204bc082413987d613dc2a3892b044904de01280c101f200b4ade80bf1d7200a40fa8989132248ec2bb87bb026e153c0a1880511920fac0e54137805200b406080f9131256f491d811b0f760f3c75c81ff132e00942a38985025f04bc20d83c6825f00a401680f901823ae40ff89972cb609d44b1810704d6030c279849682371eec561856281f300b4b2d802903ea09d40608271110e046c43d80f908e6153c42383eb08a903e60f9800124c23ae4b2d81f504ea1e9c12b8887097a046c43d8601079e11cc423853d06ae02d41d183eb10864c0414986dd0d8e0c8c10e92a70ec21fa42f2861a816b596c0698963020e03ac07894b5028d00b601481f501a600b41e781ad016a169c138802501be2b1c07c8773060a1bfc83a81c32c7a027207cc0b5005209d41388887158e07cc01681ad0b4e041c06f802503ea13dc1f480f9060a27042a988470d9611cc6c3887a81f30b2c24e8124816b169c01280b501be038a05ac0b5014a009401681f509ee037c4d080c90a6e244a064c9a110962fea05ac025005a06b401480df01c613dc0648d1f199202d42a3883681c707d43b983050f49032601681ad004a257406180df04e209a401481f509ee0fa442d80c7284a15dc2b188f30a8e0892063c0e32c5601440b640b59a3e33249b8808389ae2fea016c0c1005207d413a80df004a05ecb50802d00620c144e088c50a9e133411240318f4a244c5fd80f9025d00b6b508107005209d4138872102f6009406f81f5006e2b1c0f9888708ee11f443d88471952340c05180a51382581c58f80c9005a127c4618124805307d4376956d17720d741108269018200a446880df010600c41008710810709d442588f30a16066c23486148063041c06f84d7004a034c0e38ed91bfe41cc5fd8125006a082c1cc804f1a46066499b8741227a42944e48457033e00448c3814123de35f47e6402997721a0c01280c10b6216a4138826903ea0884ab686ed2cb656f405f81d1006214f49b588e501063d44b2b802917bd00c6376956d177207d411082710b5216c4060868304d256f40e880bf016a0d7449e965b04ea031c29b962726d6239404183250d9a0d0401840c784d2148c27082750a7e04e442c813702de00ec05d847717822a5c5eb80c717e505be42683d9028d04de0388ac9183e1f8c0b781370176091453e416f97ca0914579413798e605bc56a8137105505be0b7898915250496069883512d23f7a071c0d32c520c8422d40c7824e0a3a061c95101c503060fa8275035a162c2f787f72ce61eea059c025055902662f28071805600e2037c0251d79019616d831b0249014e32b84e51af101260f38ae08073012457a803b00a6019401c8b772d5a32d4a6181e9067a0de464e869300de336c3b1852f253101be024803905062dda01cc05300762bd40ba810b03c200e465a91f9069232742b7821f04ce3082032c05315ea01240328b7702160784299812d007232d48fc8349193a380c398872700de0b0c1568ce880df139c40c403980722bd2032c05300762bd402496ad196a07a4037853d0a720192037c40b0091014e01d8af500921bb4626810d0686014c65a82f506e220240968ce905ba13e4330828705da0264984901319b610440d2899680a72bd4626810d00a601bc072812c80df012437680530ae63274349803b189a))))) (q (q (q (ReplayFast.packedGroup 6 0x4e60158138819300ac064442180562db220fc02b158110760158c64882f00ac66944138056325a208c02b1619103e0158a84881b00ac668440b805630aa05fc02b017d02d601580b4881300ac64344078056304a202c02b1a21100e0158b3687ff00ac58843fd805622121f8c02b1a250eee0158888875f00ac574439d80562e321c7c02b17250e1e0158c2486bb00ac680432b8056315a190c02b19410bb60158c68854300ac5c84277935e4132113c6df17e106460998190844b0a840eb832b040105d67278ee1049639ea050c30f057a0d4a04dc891013e0c8203ac075019500ee01d837717c211ec0be407b870e3ac2026c02b06ba02840ba81210136079c1138225199e330436f8cbb0cae550c0e08299197a14e40b382ed073a09dc92c8103071e4e2403d804d108e0c842ad840e873b0c941a68bd5192238b4349897d29910bb604d8cbf044e33041128cbb0bfe180465c8c1925be0ebc263803f108d0a6636f865709961f1479342758a72239a0bac22726fa09ac085817501422f540578e2d068e02247a58f6f1de23bda113c2270b7632b2113c02b07390896112802b197d089630b82ed073a0b9465641c1844e00ac621847b0056310c1138c3d044a120461c8c3b05ca32a461f8c4104ea24e43728657156a2b9c348852703820534b3a42758056310c1138c3d090230ec6548c41044a30e41728c3f09fa3c6c3328ab5167e0ca4a23812902ba1a44273918d1af61ab42c1403f819e45d41dd8275007e16cc0dcc1b905320bfa1f2c3e115010f760158274818b0dbc06241198c2e0462058c623016101260f5804887b71c4c031434180560d021ecc97f0db50cce19986be87a33c7c75841cd8c1e07320e0c6df03810f1e028869e87830d241be837b12890ee6311859a873340546d78ffa863b188c1f48466852f12746ff4225844e120c6214171876a091a066c623019a00e418e822523f223dc3eb8170844b0c7431180cd044a09640fd805d048e138414b839904e2439c1ef8eb08733188c2ed848308f221142a58cc6852f188c2ed8296863b08943244297800231dc2a581eb02fd089631180cd00720a0c3328e1b02e31cb4001811395a2120c15640cd913a188c5c48c2f022603342f9805d048e0474058835b09ee4c1429b8499038d058e4618ffc8227188c123859b0c462e2461780b1019a17cc02e824709ee23dc29e91ff03e20d4c36486c702ca05c456382972652044c90f816310a505c648992210449033631185f3048e13f427b8939019a23dc3c88171036724e410c822710be085a066c623048e13f449f836109ee2e242f9805d06b604742f5930505b614dc24c81b316ae0334044847b168905c623d8abb187a217c62d4039863a0e640b88038876f151c226937c876b188c3fb436d8dca186a123c0250c46032c8f58247056e25ec4aa836d0b9a363c27143b3903a083c3f043a58c462e2217ace8b065d0bae44d89af1f010ade3118dbe80eb188c03a424d849a077a06bc2b7074a0bd417580d6875b1b7c2a0439781be0aa408e864900a9071608e81b3855a12420ced66b033a13fa0c8c191059106060c081c508623b1a0c0c42b0389010602081b3030105c61cb831d08e605c21d0c47f08fa04e2000c0010741035600080d480bb000402e41fb8002536a066c00103f5005e00b80cc837f00040df43ab80022a3a019c00100650e9600085ec850b000414243a380021f621b0c00106c10e7600085de873300042384397800218ea1cac00109b10e4600088ae871f005c2b8438d8002182a189c01706250e2600087f886ef000425c437180023a421b6c0170c410d9e000866e86bb00041ed435580021bc21a8c0170d290d0e0008686868300043a8432f8002130a033c00100cd044e00b811281a30004068421b802e086a196c0010e8500860008020865300044184321802e2eda18fc0170c8d0c7600084ae82d3005c0b4431b802e254a186c0010a890c2e000865c8613005c31f430580022eba181c0010cd50bfe00b8e7485e7000453342ed800237ea173c0011b05084e0008212812b000404a42df80023cc2006c01700190b6e0008e9c859300049fd42c5802e24a2160c00114550ae6000942e856f000449142b38002233a156c00111550a8600088fa853b0004a4140278002009a00cc01700310a6e00b88ba852700041d9428f802e197a144c017116909e600087b684eb000496d42738002577a138c0012bc509a60008a3a84b70004a48425980024b8212bc0012451093600b887e815b000405640af800202ba123c00104f108d600089e8845f000450d422b800220ba113c001144908760008a268433000451642178002275a108c0011409080e00089d28403000450541fd800228620fac001140d07ce0008a4283db000452241d7800228220e8c001148107360008a3e839700044ed41b9802e16020d8c00113dd06b60008a0283430004508419f800229920cac00113c5064e0008a4a831f0004523417f8002277a0bec001141905de0008a5682e30004529414f800229520a1c001149904fe0008a3682730004518413780022852098c00114b504be0008a1c824b00044ea411b80022882083c001142503e60008a2881c700044f840e18002279206fc00113d5035e0008a3481a700044fa40c9800227fa063c00113e5) (ReplayFast.packedGroup 6 0x311c062968309c25a2c49c40f588f6120c07a85310b762d0207acb4918963174951833f021609b4172878b0f1e06f463187270e6a139c01e80ef81b2582205ecca90a6e5a8c624406992721384afa4057823a19c4248805702160ab42f58e1f090211ec55f815319522aea02bc11d0ce212441568a7509e6120c240807d02a647ac27b9305168e14dc14c8b488097007429e804b02261242025c537003a012c16580ff071613fc1c5801d03ee1bcc8fc834902f61eec3d189692cd61a8c52883d902c5012e00e853d0a6e105415b91f905960d2413d80ff17f6066c04c80bb02fa1f0c5e481e32ab5007698286f3016647e413391eb19ce007429b853d0096110c21b8445029e015c07a806d2d3e004499b816900d20aa4077406999ce47ac982801d0096110c21b814f088a03d48fc86f30166099c27085370a7a015c05d969f00224cdc0b4806d017a0d242418107026e07d403481d682d319dc0ec8469005503d637991f901664c1413391eb19ce007429b853d0096110c222814f00ae1a0cb4f801100264cdc4d6816e80af148c02b819d013203d20a7c04b248647aa07ac07101ea29f459880550b822d041a48b5881eb01c407a814f107605da07ac0710dc202244788ef702162bca02bc0710dc20c94340863924a2004c4d68057017605f45f28a930f86079c3f9405780e21b84122814702fe29f457980d90879012e982801d0a7a14dc20a8ce70166012c0b482db012a0b2499b849b00ae03d404c8c2d004a066a0e3d1251fa20f1c763419b9bfe44f413b93a281eb00944b4405782d2021c0259305003a14f429b91eb19ce099c29180b323f20c9405d819b004a03d402b419b97c62e6c0be8be5152604a41b280b703ce225a0b4d305003a14f429b8ce704ce02cc0cd8169033b02ec5f18b9b02fa2f94549812906ca02dc0f3815d0e7246320b4c025003a47ac13383b902d1066e025801d23d6339c13380b3004a03d402b817102d3113c0ff806481eb198c9949337033a25a202bd305003a14f4036805701df08f4241830a80af012c982801d0a7a14dc67380b323f2015c1e08968817b2ecc545821117621a44030858280974c1400e853d0a6e47ac2708ce70de6099c29180b323f21f5c31c8a5d1c0e0af42f082a906920f041da86830462113c4ae8b870b9e0064313804b12763d140fc820d00da02ec3a0848300da1b8411581f5020e04dc07783630cb6557a025c065017900768f58ce70de64c1429180b323f24df412d802f0d0616a42d89369003a03943eb8e07057a0b141a489ad009603d462f8f51072609e41c48f45013201c41098ded1935012e1848038803b4df48f58ce726d200bc4ae8683260a47e412d80b3003a4ca40ce933716ae3b646ff9073038e25a46b4401d83ee1bcc98291f904b647ac673936900961a0c017937d04ce02cc09a806502d20074188819b05e60e22188d369080a126462f867c82d307dc9be91eb005e339c9b486f3260a47e412d8683016604d4032804b09c24cdc202831100ae12740b4846506b214e42924405805e25a418243c5887637d2089c11307890bee2358405084a353c1c742f3970a2d5a142c02105e60bec142430580e20e2417fc48102f90b7e324916082d305a419142d7871e022405f429d8b6e11ec16f4285850a10b423a814282c73ff40b1801b003a05ca124c6a51dc104f6012832f25be112409e8891008a06940d18249013e1ff42dd83952d1a22c2124c13d1122068c022832f25be1124182829d015a0b1c2d985bb0b56264c2e88291072904f612491a10b7604f417f82d7108e0b2c167828d04b61fb217fc13d049216ec2d991a1065e4b7c258825b09ee0bfa258c2cf05760b0209ec2490b764684224813d1992347c12d8da5132504f603d812d12ba0cbc12984e104d6013425a813d2bea1252124c32f04a611241e7841507d62574258807b096a04b420a8913203a10fc12484b921a639843cc889e89731cf402890ee896b418487283a921d912c61f585bb0b660cbc96f83952cd60bfc29e8537012a3a244ac849b13ee446217fc3950efe127408f857705fd11269bf885d113a4df42208449005e389c05880cd14ba37d416544af8bca0322254c48705f6118a253c5e5081d12862f28234893f094c1974465805e018a22fc48b09210f6623283d88077117c9fb9458805700ac01d43a180560e82089c02b022500fe015803e800300ac0004031805600c216ac02b05a907ee01581fa875700ac1d54499805618d2142c02b05090d860158360892f00ac40444958056125a1cac02b07290e460158390871b00ac1c6438980560e221bbc02b06ed1236015884485ef00ac17b436780560d9a245c02b15a1121e0158e3e86ab00ac1aa448580561e42033c02b00cd11de01586c488e300ac584432d80560cb2010c02b004100e60158038861b00ac186446b80563b520bdc02b02f50a8e01582a285e700ac179446780563caa173c02b05cd118e0158e2c858300ac160445b8056221a22cc02b10dd114e015961484e700ac1394451805656da12cc02b04b108d60158234889b00ac5a541f3805607ca225c02b16c1111e0158adc887300ac65544338056329a218c02b180110be0158aae885b00ac663442b8056342a213c02b160d067e015819e884b00ac58a4423805632920a1c02b0285)) (q (ReplayFast.packedGroup 6 0x14c24e82e308a500ce0388029004209ac29383ff195211e42134021805200cc036808d082a4df42f4807f084a1b7c010840f015e078c29a8c4f11e20d1c7a5844707fe209c40787d11ede1d7c24582bf112623e2010c03300fe109403685e900521054041805707fe14ac34888b7101a20443e487850116104423f802100e1022e32b84e50701020e019807f084a01b42f48029091a0ebc3d0833d0f121f9ca75407f806601b42f48029011a0074197848d075e1e8419e87890eba11d412784a5084d015e20a937d0ce247e429c834f00ad00ce24080298106080c01480c3006601fc11a801d0942037c37083470a5a4ac440687fb23d6138443a882a806700cc29b9305010700a40618203068e128405283290f421e243f388268067080c01480c304d6020c00e803301be00f41569518810700a4061826b0a6a080c1a38235014a0ca43d087890fce4bd2019c029018609ac29a80af040612849be808f068e3d2c1a48267072100a60418029003a02f432480df0de6038c11a86e123fe4df413585e30a5e1a9c8b0853900fe11cc0ca82e501c200cc43b4083805208d40bf93050a7a11f41354029817a00f4052833901c600a4041808b00fe149c19382710706035a045c539017a020c3f2808a81c71a4c0e58ccd005102f61ba80bd01c603b4143808281db0dd4134966b0105038e11a80e3032a17fc1ba80a504060cf425087da81c702f41ba80a504060cf41978235195248048ba91ff0c2601fc36486ed01c64fbc3c487e725d9038e1349565242a3e5205ec0bd23f2038a05ec26b046a0d3c05e40e3846a09ac05ec47d010605fc010c2e50041022e06f802903961a4c01e80a5046a080c2f283bc8107020c25082028107038405e802903961a4c04580a506be08d437080df0cae1aa440688070ff61f7407a883d0bfe1804134817f032a00fc0924029846a080c2f2832f03e200a4291852f0a4e09ac03f82d308024c3c0ca85ff0106038413a8acf069a48ec12f87010dda037c01982711afd020e11a80290a5e09ac04582030bca0a1c06f80832cd609a2041c1dd046900a601480b301160cbc01486ed03e20384041807f0a72494c567930f0bae48ec12f87008107080c11a85e5091e020a05ec283017a09aa014c2350406179404580a5005209c41bc8268817b08d423e8f1b02fd022e052833d0405020e11a86e1036e029203ec1a3058d015e29782de807b00f40e09305003a015c03e832b0a7a02f203ec03d0382007402b93050a4647ac27089390de60e84160807105ca107405e865725860bb4348848f029a22dc03e84290f7e12da01ec05701c603bc041844d067e03e43c780ed0e6a0cac045803c81f303bc226833f0dc65a3c04140ed81da03bc22680e301f20bb429b96a32afa24e207cc78f0e6a0cfc296848b030503d632b84e52aa503be07680ef1e3624e4172836f00ae1212077c05701ea24e407780ed010607ac1b7846705820cacb4184f700a6107207acf1b01d903be19e805700d903b602b807101da24e40fd841f09ea0dbc23380f9010607ac07780f481f30cf403640f59a2e35e2077c5270a5e0bb4654832a81db03d4077807103f60e848ba832b07f603b207ac0ef089a0cfc0418071083e01843718431016e0374045832b03f632a407640ef80e21bb41d091ff065503b620f844d0a620bb2071c057083d02f608e845e8107015c09c406983c60cd202bc06900ae24e400e80bd038101a602b893900d2227407180830dda13f478d8217055a04741d380f90582178c1728fe509ce0862071c06900ae24e400e8f1b0382085c29880e280d3015c49c821d03f60e8410b86ed003a03e48ff81c11952038c298808280af03bc02b8069043219c407684e1042e0a640418537260a06ca076c0ed01df015c034821901f24df42f180ef0ce21394ac540ef8bc619c427082170a5e0b7c14c854701064b0c0e2406980ae01a407c83a105820b9410e406980ae19c407684f7042e03bc47b81c104e207a403440ef82260542076c0572d0647ac07181c12afa085a03ec7c50f9a03b202bc07d090219c402b80ef18a607048f5930509c209ac2448299024214e462a405780ae053c07a8ca900fa054c55f826314ea346455e415390be2d1c2988c6280af19c40e088f70c92015a07ac07d08f612046288c5b01ea148c29e8537168a3174348815d091e06ec55d40f580fa11ec62d93050382217c55d407d88f61204338807d189231441f984f703825a0c5a2957d157501f6241848105ca311c6548c4b01ea070447b811d00f903d6241836f029e0d1413e8b4081df02f449c814f0dd211ec241848105ce314409082e52546314c3c587fb0cae139433940bd829e0dbc23d848102c65a8c29180bd04d631440908de505ca4a8c629878b0f1e04a4393873502a6061c27380ee817b02f40b1814f03d611ec07a826314ea2aec55f924b05ca1a443c78abd0f0a0fda07ac0bd029e03d20b1c14f0906120455b8c47168202f42988c4a829f120c240814f1e360a0c623414f8dd20d7c23d84811272053c0b4968302c6138427b861902ee195c42f8abb19522c943488abe82ef24e455e8db52d1505a61358c5105ca1dc20b1c9390dd25a0c27084f702c62aec55e8ca90cae259455f416392721ba4b0e87890fce217c62d8ca92d72318a0a7c4830902) (q (ReplayFast.packedGroup 6 0x19c2cf8355051a59ac934823680cf099c02e804913220034338806719f60d52033c267004a0124167924300ba090400092151ea2113c27540498092017401280648093003433882670002012492180e117760d52024c00d0ce21eec12f825d004a05ec048818927b608dc0098023054e037c237969f001f017422780388003099c007833d001e012400080710fc6019cb418dd10185019e63387e2801f0264038800d0ce2003c0ee404981320034338800f00e2063c19e81dc80030034338800f09c2019c0008071001a026419e804880cf033c745807125be0f74033818f090201346548cb31c3e2d940f8819925cd019e270800d0ce2003c02e802500ce0c9402b80d71321019e00680710132012637283730f161fec77e867a801b019c05980ad0b620094376832f001a012402e80ed00ea0d5c06e836b01de1cec0b740ef804a01747a28a5d015602441a882950fe903760b5822d051d01d605980250dda0cbc02e876f03e20a0c341822104b64dac0d3846d1e8a024403a80dc81db019c05980ad0dda0cbc006804900ba0d6c1a981650ede07c4141868312b6088412d936b02d6396a074c5c72065038e2ea829b121102b600e8066801b00340718067004a47e402b8955065e01142ba8343050602b2006c0e300ce01247bf91f901da00944838057018a16a40cc80451122065c0c580f30019038e033804900ba090407483e301c62152076c06700920174197802501c616c402b80c5136e01149fa882313860892071c02523f21a2c19780c504be18dc10d40d784ba03b412b40c5858e45a401e4067818a0124071806701ae018419e80a281af0cf4575406781c6019c2f280d700ba009489040e3818a035c03785cb01c60cf42f2841681db065c3e9805b111d038e037805d01d2009402b81a504923b7a06bc0c5065e038c06b40e58bca10aa071c0c5065e1eec20d80df00920174071807b12a2179403340e3818a0d52070c05d14ed037eb35836b266e006c9ec823a81af4b7c12c40c584ce01248fc8325018a035c05f840b05ae0e3c05b81e308fe0964982835d1952148c1f8815d030a1ccc38f80670c9d035e02480c50bca1b8424193050236148c30084c1072e07b4068cd73007903168fc834f007a039447b864900aa023a024c0710092007437980c50ae6327c1338c23019b337c2e040c580920074098807116f2120470f847b19ba33bc6548ce4818711ec6574049813201c40688325018604c465b804924d611ec3c48ce5018a01ec06c875d02920bd2061c0250132017406b803d06b601cc06680c30171035e2d886ed01660094197805d01ae024406f876f01c2097c30983ab048a06a439d83c481c31a0c06f834d004a02442d8832f00ba18dc10d832d1d160a9c1d58015048a46140d483c481bf009404885b1065e01741df8357055e0a543fa801906a217644ec916300c9035e012809900ba3b8442c82bd05521bb405980250132017406b8955133a41c206bc05d004a21644ae8b870dda02cc04c868314ba037407880d701d50376197816b026a07c41ab40d780ba035c3958f0881af01c4b1f848127450346012809900ba015c890832f0fc60cf4451967f196e523408b8115104a0062066c05d0132406c2d485b12d0230c48128b8708b20d4c9fc81d9068206e2061c05d03464fe403240b9903a441203ac5a90b6219a414885d080e709dc882405d82e20e949be85db00ea21741b0889d064a017437992bb260a23dc2918537017203341a489670c3a1b6c1338651018631b403985110dc20c1a039c2d700e600cc17d813b1c9d030e065805d00ea0d8405c80cd26fa4c1429b83a50c3a1bcc1a489670db61944291832509c2176c36f8df907f102f63728df925e902e618e80ca80bb032c02e80b9017a112437783b6817b0fa406540b9913a01d41b0885d074a4df48ff86110b9a0d042e488a703aa27144c140a58a1a05044d340918596018c01e408f804209aa03fc083007a01fc0d48f7f0096018c401877e80ff020c665807e81174e8c60493a3262616d2041c0911121012e00e91f90692012c1a58095237901ce045838e8097020c8fc8349007a0d2c05792bb009626bc03191eb1efe202c07f8dfe8097020c8fc8349007a47ac7bf90e70082018c1a583db00960f3c0578415059225741cf87950f3a1d5c8c3874b011e406c039843f260901ce7fd83cf06920c0480a8399200601cc22b822904a60dec1be80d1054659ac2d583cd1c41023e0058208811702fc20585fd07e1012e8f591f906920d2c041803d015e202c7bf806301fe1dfc7bf804b015d020e8fc83490c9101fe32480578576014e167803c80a319242f5403380da00a40198053081e02241a3805107fe1a446f3815d075e5aec00e8735084a20444164051805200841358ca9084e014423c807080a300a4010826b1952109c05c853700da014c20783470112078c01983fd07760f3cb519305084a0ebc36f89cd0f4237a406e84470f1e1e240ab815924a61cd43d887e707de061c416810f0d7a1be4028845c80a7008413588f7004200cc0368029091a0ebc3d0878b0f121fec3f3833d04d60a0c21292130d765a0c270862a806700841358533081e0a0c299840f0a4e0ffc0b3852300da00841358029084a00ccb4191ff260a13dc36486c7091a0ebc208851d067a) (ReplayFast.packedGroup 6 0x47ac90982d50d6502265b4842108f6034a016d1eb019600b41a385330146022405f8e1f08f61794662853722c102fe0f18533082e1b7c21e8333081a104c29b925311a63db2051c0a304e6064c0a184ab01cd00b619d802d0f121f9c07280bf033e179441340bf867600b43c687ef0dc602fc073c5e525f102fe07380be81cb0cec016878f0e6a039423d853b0065039619d802d0f1a1fbc3c487e703ca1b8c07780e50856186c29983c281df0cec299957d25ea00ca076c01507ce0fac8f5832f25be16ec03680ed01de02ec23d8bd717ee55f454b40ef81da01b400a83e707d647ac19792df2d0612042ce40ed80da00541f383eb23d60cbc96f85bb03fa0684076968308e6024a076d1eb040202ec073d57d0051038e19f8254810b19c43dd951a802b00947128057002a02448f5808501c3029c01580d527b60bd2042d1eb014e015c015830505ea5a0c44f404785d6041200ac02f1c4a015c00a858f1c12106c0488f7f010a011c9b4802b08ee170c23840dd80020372042c30f01090056712802f0122015c2c7801511420074197936911160a0c1ab829506b500562d486830d16389401780910b1e1b4418d80e3230a0054440801d0659037e35a8c890209037696f802a81af029c015406b80da2f4c56a806b152503561e780a7065e45d41bb40cf9d7e3a0474785c51d81030ead18461089d02f63ba8388816302c419781f70de61f5c1bf40b1a48601fc0b880bd007a099c0588c890186297491e89cb08aa0e22066d5e51eb9030e0bd8025135215e2058c26700fe02f4012803d0d16016c05891690c6e184c01540b1823a07c434587d480b716c401e888b06a20d4c0d7405989f213f499b87b500b601640f8899b0441029e000832e806300c407a841080ff027c27e84f7017a0fac1f492df04ce01fc1d1820080ff01b403f83cf00f6120407340a1818600a204fc02f04ce028427e80bd0162033406791ff0a7a029c04f86c90ffa1e9c19b8c88819f13f413384f7017a216c036836709020e8a066c0af09fa02841338f7f09ee02f44488051059a1274036877f223210fc43685970b962f648ba828d10be2f5c23d83028187041c0fe8299026d028613380c31efe13f427b80bd015e0254448806d005e0284013853722ea126c14e8bfa814300bc06184fd1122028404840c3805e02f427e8f7f018606a40d1877f12261e9ca9f811e818706a40d18c890c92244a050c3571efe16941ad828d065e028405ec067000102863d3891281375614548407f88f616da033c049065e094c02e83cf09c2019c2dd83e907d6009496f813d12ba026c03f80a1017a030c0478463090e02b44c540c380ba258a05ec05d01e203ac1d4884c815b12a404740a180920fa4012813d00ba05d203fc05d12ba0cbc129807f00c602b403789951d8e051c0508f1f274502b689e90790752452a04dc05d082a0a14b33407f9fee39e481b9485075240c203ac79b122d019e192804900ba0fa4012813d06d10126024801d09ee006c270806700ea47e41a48a7916c6031c2258b5d053212045af880b024101d600e805d007a192408e81c508be01542f28a791dc2012c06c8f6e80cf548c00e826709ee006c012806700ea033459c40758bca1a4c02e83cf0ad6441483c880d06621f240d88b3514e611ec59094f280cf1a4c18084f70036103c1ce80c9080604a40f3821f05b205540af82a11016229409080af011a3ca2024c26709ee006c1a3801d00ca01240198075021647e41a4806702b615bc349821f075a102a033c01d068e10e421186df1a321f44219880b0641012666f8065003a13dc00d805d09c21b842f280670112387c627807523f20d240128049101602bc7b7404980922b6a03ac03d023a04442484067803a099c8fc8067025e17040e2834903a1019e8fc801d04ce019c08d83970b8200f41a481ec80cf195c1a380bc80cb078c0f0802880c7257403993a3038e4392024c347104e49cc29d401ba3f20d3c1a5801b06fa07bc07b803d04ce009411882dd00c5006e012801b008f01740324023821a023a00dc083004a40d403f400b868e0cf42104001808e01740128065008e006c0068e250016000402e94b9118e092c277852907be3d5200dc049001a19c43dd802502f6002c0008091061e08dc009801b00460a9cb35969f1081011e024800d0ce21eec01280470f3e51041878090808f002c006867100ce011c94584512d060d0a033ce8b00160004033826503aa073c56580aa80cf3a2c024800b0002098405593dd03220daa024c05d004a0da400680010016012412e802500ae0314338817b01aa035c45494930e7602aa024c05d13660f8c4db400b801a19c4024800b00ce009416788910512065c27f87d30266223c04d8e8b0071019e0058049001a19c452e80250f76388c133800b0092019c0128a5d05923dfc0008e8b243a01d4006867112b206fa03ac05d00f639841ea816c80cf002c024802503520d3452e8f7f0fda0242005c03d00923dfc012800b2856011435c400b804a003433887bb02f6099c01e800100ba024402b94ad00ea3a2c1ad81f115961a74005404980ba00940328049007a009400686710f7605ec000806700ea018c1e8924307be03a203ac25f061e05e411b406780ba0da2024c025001a19c43dd826700ba01241208991018a)))) (q (q (ReplayFast.packedGroup 6 0x135c2a3807709fe24141c495e50bba113c29b84cf044600ec18c8900804f1384025801104ce002401282cf020616ec18980270c260dda025d66b051a0a44008826700120094167810300960404031806b06c216ac2d985d1023e214402f907105261c8c2a1406b97d22f4c549812317c5018e1e787bb01564cdc919836a809759ac023807f09fd011e3fa866304363e52020c06d023205f45de8bd317d22a4c2d78dab29f5009e5de806b024e2a4a010c4e1005e0052009c70f00de0f84834821521b1004600491f9065d003e477910c8013003c00482bd0fad003e00482bd27ea004c010942b036a009400780b1048e004407e803d178a3412010c2bd061e3ce411b4011804259ac00482bd27ea004405882f512650086b35800f00120af405880da801f002415e80b1020203cc01289550dda0a7a004c025004e012c020800f004e00241548021008e01cc9d14021811a008415480cb12ba018c03a808b03121fc41c5407580523b4c0194041801e009c0048041009700f44d784b318650106123895d00820aa410587490f36012c1cf8073882a096c158404b808e2a4c8f580a6808f01e403d8ec5028a3962007c02723d6003a013c009004e4df42208097260a017419780d5013e45d418640278012011c0138073009601d4033800d003619c4057809502f610542ac82a480eb0024b0587ed082a096a039c32f013e01c405382ff2c15009e619803d0012011c4ae8087064a01cc0258267069e4d04057841500ea0fa4033808901761fc4982806d004e033c839810b08323f2a03ac41500ea022c04c8f251cc101d603886e102fa02ec5e481e3260a1a4c0ad85230f7901ce1978063013e035a031c0bf065d011e0238009001e012c3f883df1db1011e0048c33007a0f3c4ae80410416011c3a08747014e0004006801b0e9a1de41b783490ce20b2404a934102f63e5c73085b505a259ac4ab82fd266e44940528fca808f30cc004803d064a09ec0078349069e02bc05d806d09060ddc0eb8ca925ca04dc3bd880725d9003e1e780e08013003c1e78009008e01746d8937c808f002400783cf01be16241e7804100ce0824b0587490f3609bc05480e68013003c004805d10ba4df4065889d00fe0cbc24e84e11016058405040099866003c1e7804112ba082c3a4870f0012070c03c85f120e900264ae80411866082c3a4870f001e0f3c0fc83e900c63d440c0966727b6011c39180d907ea316489280090709018e00783e912ba0104619820b0e921c3c1e780631d921c8c79b80479dda4b4c7a7400f801e0f5c4d7817100e6439c7a1824b086a01d4249804680eb10d412580cd09922fea007c00f048e003c4ae8085038601d41f280de80eb010410580750e91021600781c300f200a40428a9307c603647aa4079a3da3f3a007c3b5001e01e49d180e30ee901e61da800f00f2396477687231fa101e61da8085001e01e418240858002003404280ea80f30ed400784150082257410587490e1e113c9ed8ec900f21c8c79b92d31e9e132425640799eb21c0c851400f801e01044ae820b0e921e6c03c89770992039a03cc95d0356132476c86290959003e01e8079014e0004075834906f60df40ff84d5001d01e603c80e5017901e601e80e50072152403c80e3071101e605380011e8a0d2403c82aa81cb1154020895d04161d243cd80e5089e0a04073ced90c522d5a072c53701fe000c76480e50282439a072c1610051038e7a8828105e5037e2aa86410dfd036e05380de80cb01b405d830300ca036c2418a930f8634545de40db80da120c5f440bf87ba062474540b5845a38aa046c2670119013e4ae80af082a015c12b89ab136e264c4d98243009e052c1cd40a384ce0152046c32f01130084060805504d61bcc00e91eb101647fc27b836500da2a6c54f80bb15321b94400405580aa2a2402a832f016a023202ac32f011235cc01e801d0c9247ac0588054811302245448089014602d605f808e81470224046c029085e023c5398e1f155a11ec6548aaa8113022400e80a3016a102c0f386df00da036c1c3808d0bd24bf4201801b23d5036e00e840b00da548c34980bf0806034e0ad83ac817f1bcc00d853d2605028e00e80a3174a030400640a38146178c2f28b9d017e034c1f98b9a81a706b44b7966b172d02fe2798b9f0532202c5d040a38dc2022440b91eb0146006c0d686f323fe12045ce40a3836202ec02484831661022620380a3182a02fc5978aa3065e2e6402e95230bca006c2798089223502fe55180bf1816028cabe8c14817f02fc6068b99018301248f540bf880e120c11740a3803a1bb40518b2f23fe08bc2038481181d028e203822f0146120c60640a3845e101c6058481181e1bb40f584fd074e038c608402d807a042417c802c81130d3c336803c80630d3c01e402d820a02c40964015807a2cf40588056801700541f580cb0b1e0094076800b2d06319c047935f248a24543a78091049603fc4758642801703b400a83eb23d60094065800b015e4dec02b889f01b6023a005c0ed002a0f9c1f591eb065e4b7c2dd802523d6032c1e7802d0112002c25782b3018203240ee915f229641e417884e50b41002e8f5808903d6002c19e85e525261af44fe400b8dc647ac005838f2d1e1e2c3c487fb0fce028c291884902560e5401840a3871e) (q (ReplayFast.packedGroup 6 0x5c0078025003e029c00281010025003e012849f000a02040078015000a005e033801e802b024400785bb00b61a2c31b80150055004e04d805f05d100160208017006e127c03f80cb0076002c0128019002602b41f6803f2cd6001402996830f6a142200bc025003e00dc012800b093e01fc01d87a700c61e9c08f806a800b16ac2d9800b00c60c7c0398005007a010c367823b05c2005c0e9804b064500ee2dd8037808200ec24f803706aa59ac00587bb01f659ac70b933700de0134919403b80760106012801e807702cc053849f0016009401d810100ae2b5201dc00b014e010456a803b00210106031804680770164027402780f6010401d872b004d011e0238054805b0aa401640018002015202dc0550552016a042c2530111020615480b080ff01fc02a403d8dea00f201fc03f00a901f6154828a800b001404e4017802e00f2028c2a900a101e6154849680ef0aa417b407584a60aa425140738ba20152037c36b00a901ae00283ca80cf0aa46444063aa7e00f202fc2a929cd015e00294b8809f001449d404d851a00f2025c22d00a90116129823280870af401e4041800a404201dc0051dfd00e60028250806b0014803402f800a3c2a013c0051fdd00860028e7a803f001480e4019800a413200ac61300a9004e22d85e50f4d00460028297012100260029484800f00147848e791fee1cac8184005804a001400480c514ba0242002c00b1c660044154800500ba08143a4879b0e821d34123937d076a0fa420a83cf28f2004a002c00b000a00947648007079e002c0028011055206049d14007800e002400a8e170016001403d818104d600648f5804d05de31fc2048483027d006600480250122001c0058011002a00140c08e1700f6066402c87bb108e099c6b981f7071208e40a34007802a00240128091018a002c002801108aa14dc00388510016115429b844f0b3e030c0cc80590a921cdc3dd870903be1df4040817305e9005600a800b000a060401c83890556051a00ac00b1c660044154802512ba082c3a0874d0026001420a93a3004a3b42009c00500f600247408e9b0abe3afa003d22727d602cc0bd40058022002400283d30122004c003807d1121004e002824707d20ed2003c005048e0024002800b006a0044154805d040a1d2438d870f0e821d341da83cf26fa105400393a3008500160128005082a00540088009002601f4057401380162f1c002c015001200140128a5d01890016009803500220aa40058005004a257410587490f3644f4a3c8013118d0016005801300220aa40178005274644f2002c00b00320024009802f12ba00d400882a904161d043a4879b003e1c6c06283e90332001400780011e8a0e341a48882800b24141ef80d9218241b40028624803f245c7ac40198016004c01a801105520024017895d04161d043a4874d0f36245c87290c1224a157c836400781b2001c1fa4013804a004c20a800b002a00240628371178d004e00882a900264e8c005801500120094062801904a6007c125823f1eb61e7c852401f801200d400882a92c5e1d049d180c50eae1c8c7ad879f0572076c852401980220aa49d1832f0106009a009c0130016005400c859f079e00440048025018a008400f807d05921e7c74583c8803f0f3c010800104ce00d400882a92c5e1d2438d801f00964f3a010c009018a0f3c01a8011055258bc3a4871b065e0e34041837d0692008426a83148033002c055801380260054004802f018a297401d40138032105400a8009005e031452e800b079e01042cf81991ea21dd43d481a7008a00040094045871a077c289853e80830f3c06e83cf00320054004802f018a29740058011065e0df41a480411cb6178c0364019802a002c00c801105524e8c004802f018a297401340439e263d3c79b855f1e590066004802f018a00541e7804304ce000400c825d008a06640c680bb009701b41e780d506ee0e2424183ef07f6080444a8136808b010c1e780dc8087002401780c5079e0cbc1be801106920064020c3172b1e08cc2b38696803300240178019018900ee391800b006a0044154962f0e921e6c8f88f5a804f1c8c7ad4021803e1e4c4da401f87be0f8c7aa4019802a297400882c3001600d400882a92c5e1d2438d83df1eb61e4c852401580120094048401388fa01b2008c03d001200440129168802300f400980b1048e002ca1580250021004e00481c8802300241d880b907661904074400f80ce029a004c00b001e006402e802500120da4a138056801f003c00c8025002200241338021191206d4682400f803200248fc803d004a16ec00a800f008635c43a48013056a083cb404019804a006400880010b5616cc004801100020f3c03382cf01e6007c01d8117004e0a54412831e804f0044000806726c6009c0d2805e807701740278368803f0024008800100ce0b3c148811f0ba2009c00f8045032e062c144824c804f017407e4019809600441338025001209ec01380190f4e00ec02085b300c60a5418f888b0169018e9b18d0480771e9c10781048033009c00880250012255401d8295016a006201dc027004a0024025855704fd009e025801104ce0094154827b004e1e9c81182070e821d5c01d807f008100ee3d3807b00da002401282cf0022094c1e7817b0f7609fc18083b50ffa) (ReplayFast.packedGroup 3 0x14024800d23f20c9400e87bb008a003c0058071006601840f9869301a5002e002801d00921eec022800b001a01748fc83250c0217941b683310fd61d7401c80871e8a0732007c05d001e087c01a8099095e0184253400f818e29e40308b58801300940104007800a028c036860123f200c405d84e106ca034400e800b004a005427b8085004200449be80af1372001c0048027092a024c5e58bed044e04ec05b800e8023001440580130022001404180d9005d0056002801d09fe59ac0324013800a0074050400f8cae01a2002c005004a003c00985bb002a007c12380770bca006200ac025002d004e0128005014e))) (q (ReplayFast.packedGroup 2 0x12000c0050006006c003800d000200cc17c8078800300140038003003647e40008009011e120c53e8e1f15e6002c29b80748017000c0068671135100260028003000e003400d848305f201f2001c00523d6001400380810de600744df8051000647fc0114007800a47ac0028007014647e401880d10012) (q (ReplayFast.packedGroup 1 0x24270801b019200b4014400b800a47ac0028003001a000400384e1003647e4192802905f200b425781dc8003001400180c1000a00048f54009a3d6) (ReplayFast.packedGroup 0 0xa000c06080050002000c003800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35072 : (runProg 6 (evenMask 217) (s35072,get4 s35072 0) p35072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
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
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h40 h42 h58 h62 h76 h84 h86 h88 h104 h106 h112 h116 h126
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R Z7193 u82 82),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4766,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1905,Z5428,Z1905,Z1905⟩,⟨(R u63 Z2815 63),Z6555,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4100 u76 76),Z7421,(R u65 Z237 65)⟩,⟨Z1242,(R Z4913 u76 76),Z1242,Z1242⟩,⟨(R u40 Z2046 40),Z5611,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3100,(R (R Z6769 u68 68) u83 83),Z3100,Z3100⟩⟩,⟨⟨Z455,Z4326,(R Z7683 u92 92),Z455⟩,⟨Z1447,(R Z5027 u76 76),Z1447,Z1447⟩,⟨Z2295,Z5814,Z2295,Z2295⟩,⟨Z3325,(R Z6906 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z693,Z4534,Z693,Z693⟩,⟨Z1659,Z5163,Z1659,Z1659⟩,⟨(R u113 Z2540 113),Z6162,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3594,(R Z7048 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3911 u86 86),(R Z7243 u82 82),(R u65 Z27 65)⟩,⟨Z1037,Z4811,Z1037,Z1037⟩,⟨Z1930,Z5470,Z1930,Z1930⟩,⟨(R u116 Z2896 116),(R Z6669 u58 58),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z284,Z4140,Z7448,Z284⟩,⟨Z1283,(R Z4953 u76 76),Z1283,Z1283⟩,⟨Z2135,Z5677,Z2135,Z2135⟩,⟨(R u127 Z3166 127),(R (R Z6818 u68 68) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4372,(R Z7732 u58 58),(R Z510 u106 106)⟩,⟨Z1497,(R Z5078 u86 86),Z1497,Z1497⟩,⟨(R Z2347 u111 111),Z5947,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3397,Z6936,Z3397,Z3397⟩⟩,⟨⟨Z713,Z4590,Z713,Z713⟩,⟨Z1750,(R Z5322 u86 86),Z1750,Z1750⟩,⟨(R u113 Z2632 113),(R Z6226 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3644,Z7101,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R Z7278 u82 82),(R u1 Z44 1)⟩,⟨Z1084,Z4843,Z1084,Z1084⟩,⟨Z1960,Z5537,Z1960,Z1960⟩,⟨Z2995,(R Z6718 u68 68),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z331 79),Z4182,Z7595,(R u79 Z331 79)⟩,⟨Z1324,(R Z4976 u76 76),Z1324,Z1324⟩,⟨Z2209,Z5723,Z2209,Z2209⟩,⟨(R u63 Z3241 63),(R Z6840 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z579,Z4426,Z7771,Z579⟩,⟨Z1517,Z5105,Z1517,Z1517⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6022 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3488,(R Z6980 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z733 15),Z4682,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1800,(R Z5344 u86 86),Z1800,Z1800⟩,⟨(R u49 Z2706 49),(R Z6302 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3708,Z7122,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z159,(R Z4050 u76 76),(R (R Z7341 u83 83) u92 92),Z159⟩,⟨(R u88 Z1165 88),Z4874,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2016,Z5564,Z2016,Z2016⟩,⟨(R u127 Z3050 127),(R Z6746 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4278 u86 86),(R Z7647 u92 92),(R u88 Z393 88)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5002 u76 76),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2242,Z5763,Z2242,Z2242⟩,⟨(R u63 (R u62 Z3266 62) 63),(R (R Z6883 u58 58) u68 68),(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4484,(R Z7851 u58 58),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5135,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z6095,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3536,Z7014,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z759 15),(R Z4742 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1833,(R Z5374 u86 86),Z1833,Z1833⟩,⟨Z2766,(R Z6474 u92 92),Z2766,Z2766⟩,⟨Z3774,(R Z7162 u58 58),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R (R Z7201 u58 58) u82 82),(R u1 Z9 1)⟩,⟨(R Z887 u20 20),(R Z4787 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1913,Z5441,Z1913,Z1913⟩,⟨(R u127 Z2841 127),(R Z6567 u58 58),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z261,(R Z4111 u76 76),(R Z7425 u92 92),Z261⟩,⟨Z1259,(R (R Z4937 u76 76) u86 86),Z1259,Z1259⟩,⟨(R u40 Z2053 40),Z5623,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u116 Z3111 116),(R Z6780 u68 68),(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z471,Z4334,Z7692,Z471⟩,⟨Z1469,(R Z5034 u76 76),Z1469,Z1469⟩,⟨Z2319,Z5830,Z2319,Z2319⟩,⟨Z3351,(R Z6915 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z697,Z4546,Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5170,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z6170 u82 82) u83 83),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3615,(R Z7057 u83 83),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3979,(R Z7248 u82 82),(R u65 Z31 65)⟩,⟨Z1049,Z4817,Z1049,Z1049⟩,⟨(R u40 Z1936 40),Z5486,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u49 Z2927 49),Z6682,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z294 u86 86),Z4148,(R Z7460 u58 58),(R Z294 u86 86)⟩,⟨Z1288,(R Z4957 u76 76),Z1288,Z1288⟩,⟨(R u42 Z2141 42),Z5700,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u62 (R Z3199 u58 58) 62),(R (R Z6823 u68 68) u92 92),(R u62 (R Z3199 u58 58) 62),(R u62 (R Z3199 u58 58) 62)⟩⟩,⟨⟨(R u15 Z519 15),Z4386,Z7742,(R u15 Z519 15)⟩,⟨Z1503,(R Z5083 u86 86),Z1503,Z1503⟩,⟨(R u42 Z2355 42),(R Z5958 u68 68),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3437,(R Z6945 u58 58),Z3437,Z3437⟩⟩,⟨⟨Z717,Z4610,Z717,Z717⟩,⟨Z1761,(R Z5328 u86 86),Z1761,Z1761⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6242 u83 83),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3663,(R Z7107 u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4012,(R (R Z7286 u58 58) u82 82),(R u65 Z70 65)⟩,⟨Z1094,Z4850,Z1094,Z1094⟩,⟨Z1970,Z5543,Z1970,Z1970⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z6723 u68 68),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4258 u86 86),Z7618,(R u79 Z341 79)⟩,⟨(R Z1337 u92 92),(R Z4981 u76 76),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2217,Z5730,Z2217,Z2217⟩,⟨(R u127 Z3249 127),(R (R Z6847 u58 58) u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z583,Z4438,(R Z7793 u58 58),Z583⟩,⟨Z1527,Z5110,Z1527,Z1527⟩,⟨(R u112 Z2493 112),Z6031,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3495,Z6988,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z741 15),Z4700,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1814,(R Z5353 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2731 113),Z6330,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3719,(R Z7127 u58 58),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4070 u76 76),(R (R Z7352 u58 58) u83 83),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4889,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5578,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3061 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4290 u86 86),(R Z7654 u92 92),(R u1 Z415 1)⟩,⟨Z1395,(R Z5009 u76 76),Z1395,Z1395⟩,⟨Z2250,Z5776,Z2250,Z2250⟩,⟨(R u63 Z3273 63),(R Z6889 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4502,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5140,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6106 u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3543,(R Z7030 u58 58),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z764 15),(R Z4748 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u116 Z1852 116),(R Z5380 u86 86),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u62 Z2773 62),Z6510,(R u62 Z2773 62),(R u62 Z2773 62)⟩,⟨Z3826,(R Z7169 u58 58),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R (R Z7228 u82 82) u92 92),(R u65 Z19 65)⟩,⟨Z935,(R Z4791 u86 86),Z935,Z935⟩,⟨Z1922,Z5449,Z1922,Z1922⟩,⟨(R u127 Z2850 127),(R Z6599 u58 58),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z269,(R Z4125 u86 86),(R Z7432 u92 92),Z269⟩,⟨Z1265,(R (R Z4941 u76 76) u86 86),Z1265,Z1265⟩,⟨Z2109,Z5654,Z2109,Z2109⟩,⟨(R u63 (R u62 Z3127 62) 63),(R Z6784 u68 68),(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨(R u42 Z478 42),Z4346,Z7700,(R u42 Z478 42)⟩,⟨Z1479,(R Z5048 u76 76),Z1479,Z1479⟩,⟨Z2329,Z5860,Z2329,Z2329⟩,⟨Z3359,(R Z6921 u83 83),Z3359,Z3359⟩⟩,⟨⟨Z705,Z4558,Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5184,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6190 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3619,Z7071,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3988 u86 86),(R Z7255 u82 82),(R u1 Z36 1)⟩,⟨(R Z1070 u86 86),Z4823,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1940 40),Z5511,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2946 113),Z6695,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z298 u86 86),Z4156,(R Z7485 u58 58),(R Z298 u86 86)⟩,⟨Z1293,(R Z4964 u76 76),Z1293,Z1293⟩,⟨(R u42 Z2149 42),Z5711,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u62 (R Z3203 u58 58) 62),(R (R (R Z6828 u58 58) u68 68) u92 92),(R u62 (R Z3203 u58 58) 62),(R u62 (R Z3203 u58 58) 62)⟩⟩,⟨⟨(R u79 Z555 79),Z4400,Z7757,(R u79 Z555 79)⟩,⟨(R u62 Z1509 62),Z5092,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u42 Z2366 42),(R (R Z5982 u68 68) u92 92),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3454,Z6969,Z3454,Z3454⟩⟩,⟨⟨Z721,Z4628,Z721,Z721⟩,⟨Z1770,(R Z5334 u86 86),Z1770,Z1770⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z6258 u83 83),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3686,(R Z7112 u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4026,(R Z7297 u83 83),(R u1 Z92 1)⟩,⟨(R Z1102 u24 24),Z4859,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z1974 u104 104),Z5551,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3018,(R (R Z6731 u68 68) u82 82),Z3018,Z3018⟩⟩,⟨⟨Z349,(R Z4263 u86 86),(R Z7632 u58 58),Z349⟩,⟨Z1341,(R Z4988 u76 76),Z1341,Z1341⟩,⟨Z2224,Z5744,Z2224,Z2224⟩,⟨(R u127 Z3254 127),(R (R Z6855 u58 58) u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z588,Z4460,(R Z7814 u58 58),Z588⟩,⟨(R Z1547 u86 86),Z5118,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6054 u92 92),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3503,Z6993,Z3503,Z3503⟩⟩,⟨⟨(R u79 Z745 79),(R Z4733 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1819 40),(R Z5361 u86 86),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2739 113),Z6410,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3737,Z7135,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4078 u76 76),(R Z7368 u83 83),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4905 u76 76) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u40 Z2031 40),Z5596,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3071,(R (R Z6755 u68 68) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z437 65),(R Z4306 u86 86),(R Z7662 u92 92),(R u65 Z437 65)⟩,⟨Z1401,(R Z5015 u76 76),Z1401,Z1401⟩,⟨(R u42 Z2257 42),Z5786,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6893,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4514,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1627 u24 24),Z5148,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2531 113),Z6126,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3559,(R (R Z7037 u82 82) u83 83),Z3559,Z3559⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4754,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1873,(R Z5388 u86 86),Z1873,Z1873⟩,⟨(R Z2802 u86 86),(R Z6531 u58 58),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3830,(R (R Z7177 u82 82) u83 83),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R (R Z7234 u82 82) u92 92),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R Z4797 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1926 40),Z5455,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u40 Z2862 40),(R Z6627 u58 58),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z273,Z4132,Z7438,Z273⟩,⟨Z1274,(R (R Z4946 u76 76) u86 86),Z1274,Z1274⟩,⟨(R Z2130 u106 106),Z5661,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3162 127),(R (R Z6806 u68 68) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4358,(R Z7722 u58 58),(R Z506 u76 76)⟩,⟨Z1491,(R Z5074 u86 86),Z1491,Z1491⟩,⟨(R Z2342 u111 111),(R Z5907 u92 92),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3376,(R Z6930 u83 83),Z3376,Z3376⟩⟩,⟨⟨Z709,Z4572,Z709,Z709⟩,⟨(R u42 Z1727 42),(R Z5315 u86 86),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u49 Z2610 49),(R Z6202 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3635,Z7080,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3996,(R (R Z7264 u58 58) u82 82),(R u1 Z40 1)⟩,⟨Z1075,Z4830,Z1075,Z1075⟩,⟨Z1956,Z5532,Z1956,Z1956⟩,⟨(R u113 Z2955 113),(R Z6713 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4170,(R Z7576 u92 92),(R u15 Z309 15)⟩,⟨Z1302,(R Z4970 u76 76),Z1302,Z1302⟩,⟨(R u42 Z2158 42),Z5717,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u63 Z3235 63),(R Z6834 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z568,Z4414,Z7764,Z568⟩,⟨(R u62 Z1513 62),Z5100,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u112 Z2378 112),(R Z5998 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3460,(R Z6974 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z728 15),Z4640,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1796,(R Z5340 u86 86),Z1796,Z1796⟩,⟨(R u116 (R u84 Z2692 84) 116),(R Z6278 u83 83),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3696,(R (R Z7117 u58 58) u92 92),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R (R Z7332 u83 83) u92 92),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),Z4865,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1978 40),Z5557,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3025 63),(R Z6738 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4270 u86 86),(R (R Z7642 u58 58) u92 92),(R u40 Z366 40)⟩,⟨Z1361,(R Z4993 u76 76),Z1361,Z1361⟩,⟨(R Z2237 u111 111),Z5756,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3261 127),(R (R Z6873 u58 58) u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4476,(R Z7839 u58 58),(R u15 Z620 15)⟩,⟨(R (R Z1551 u86 86) u126 126),Z5128,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u49 Z2510 49),Z6078,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3521,Z6999,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z751 79),(R Z4738 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1825 40),(R Z5367 u86 86),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2750,(R Z6446 u58 58),Z2750,Z2750⟩,⟨Z3756,Z7146,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4088 u76 76),(R (R Z7397 u58 58) u83 83),(R u65 Z226 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4909 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 Z2037 40),Z5602,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R (R Z3095 u52 52) u58 58),(R (R Z6762 u68 68) u82 82),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z447 65),Z4318,(R Z7676 u92 92),(R u65 Z447 65)⟩,⟨Z1410,(R Z5021 u76 76),Z1410,Z1410⟩,⟨(R u112 Z2274 112),Z5794,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3319,(R Z6900 u58 58),Z3319,Z3319⟩⟩,⟨⟨Z689,Z4522,Z689,Z689⟩,⟨(R Z1631 u24 24),Z5155,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2535 113),Z6146,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3585,(R Z7043 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4759,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1896,(R Z5405 u86 86),Z1896,Z1896⟩,⟨Z2806,Z6547,Z2806,Z2806⟩,⟨Z3859,(R (R (R Z7187 u58 58) u82 82) u83 83),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R Z7194 u82 82),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4784 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1906,Z5429,Z1906,Z1906⟩,⟨(R u63 Z2826 63),Z6562,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4104 u76 76),(R Z7422 u58 58),(R u65 Z238 65)⟩,⟨Z1247,(R Z4915 u76 76),Z1247,Z1247⟩,⟨(R u40 Z2049 40),Z5614,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u116 Z3105 116),(R (R Z6770 u68 68) u83 83),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z459,Z4328,(R (R Z7684 u58 58) u92 92),Z459⟩,⟨Z1452,(R Z5030 u76 76),Z1452,Z1452⟩,⟨Z2300,Z5823,Z2300,Z2300⟩,⟨Z3326,(R Z6907 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z694,Z4536,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5166,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,Z6163,Z2541,Z2541⟩,⟨Z3595,(R Z7051 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3974 u76 76),(R Z7244 u82 82),(R u65 Z28 65)⟩,⟨Z1045,Z4813,Z1045,Z1045⟩,⟨Z1931,Z5471,Z1931,Z1931⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6670 u58 58),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨Z286,Z4142,Z7451,Z286⟩,⟨Z1285,(R Z4954 u76 76),Z1285,Z1285⟩,⟨(R u42 Z2137 42),Z5678,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z3175 u126 126),(R (R Z6819 u68 68) u92 92),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4374,Z7736,(R (R Z511 u76 76) u106 106)⟩,⟨Z1499,(R Z5079 u86 86),Z1499,Z1499⟩,⟨Z2348,(R Z5951 u58 58),Z2348,Z2348⟩,⟨Z3417,Z6937,Z3417,Z3417⟩⟩,⟨⟨Z714,Z4592,Z714,Z714⟩,⟨Z1751,(R Z5324 u86 86),Z1751,Z1751⟩,⟨(R u113 Z2634 113),(R (R Z6230 u58 58) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3649,Z7102,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4006,(R (R Z7282 u58 58) u82 82),(R u1 Z45 1)⟩,⟨Z1085,Z4846,Z1085,Z1085⟩,⟨Z1967,Z5539,Z1967,Z1967⟩,⟨Z3006,(R (R Z6719 u68 68) u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z334 79),Z4184,(R Z7596 u58 58),(R u79 Z334 79)⟩,⟨Z1333,(R Z4977 u76 76),Z1333,Z1333⟩,⟨Z2211,Z5726,Z2211,Z2211⟩,⟨(R u63 Z3242 63),(R Z6842 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z580,Z4428,(R Z7775 u58 58),Z580⟩,⟨(R u62 Z1518 62),Z5106,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6023 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3489,(R (R Z6981 u58 58) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z734 15),Z4684,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1808,(R Z5349 u86 86),Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z6310,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3710,Z7123,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4052 u76 76),(R Z7343 u83 83),(R Z162 u20 20)⟩,⟨Z1171,Z4877,Z1171,Z1171⟩,⟨Z2019,Z5572,Z2019,Z2019⟩,⟨(R u127 Z3051 127),(R (R Z6747 u58 58) u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4280 u86 86),(R Z7648 u92 92),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5003 u76 76),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u42 Z2244 42),Z5765,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u63 (R u62 Z3268 62) 63),(R Z6884 u82 82),(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4492,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5136,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6098 u58 58),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3538,(R Z7015 u58 58),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z760 15),(R Z4743 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1836 40),(R Z5376 u86 86),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u62 Z2767 62),(R Z6486 u92 92),(R u62 Z2767 62),(R u62 Z2767 62)⟩,⟨Z3813,Z7163,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R (R Z7215 u82 82) u92 92),(R u1 Z11 1)⟩,⟨(R Z888 u20 20),(R Z4788 u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1918,Z5443,Z1918,Z1918⟩,⟨(R u127 Z2846 127),Z6570,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z262,(R Z4112 u76 76),(R Z7426 u92 92),Z262⟩,⟨Z1260,(R (R Z4938 u76 76) u86 86),Z1260,Z1260⟩,⟨(R (R u40 Z2056 40) u48 48),Z5630,(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨(R u116 Z3114 116),(R (R Z6781 u68 68) u92 92),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u42 Z472 42),Z4336,Z7695,(R u42 Z472 42)⟩,⟨Z1470,(R Z5042 u76 76),Z1470,Z1470⟩,⟨Z2326,Z5835,Z2326,Z2326⟩,⟨Z3352,(R (R Z6916 u58 58) u82 82),Z3352,Z3352⟩⟩,⟨⟨Z702,Z4548,Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5178,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6174 u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3616,(R Z7058 u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3980,(R Z7249 u82 82),(R u65 Z32 65)⟩,⟨Z1063,Z4818,Z1063,Z1063⟩,⟨(R u40 Z1937 40),Z5506,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u49 Z2932 49),Z6683,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z295,Z4150,Z7477,Z295⟩,⟨Z1289,(R Z4958 u76 76),Z1289,Z1289⟩,⟨(R u42 Z2143 42),Z5705,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u62 (R Z3200 u58 58) 62),(R (R Z6824 u68 68) u92 92),(R u62 (R Z3200 u58 58) 62),(R u62 (R Z3200 u58 58) 62)⟩⟩,⟨⟨(R u15 Z531 15),Z4388,Z7744,(R u15 Z531 15)⟩,⟨(R u62 Z1504 62),(R Z5085 u86 86),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2356 62),(R (R Z5962 u68 68) u82 82),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3439,Z6960,Z3439,Z3439⟩⟩,⟨⟨Z718,Z4612,Z718,Z718⟩,⟨(R Z1762 u106 106),(R Z5329 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u84 Z2683 84) 116),(R (R Z6246 u83 83) u92 92),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3665,(R Z7108 u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4014,(R (R Z7289 u58 58) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1095,Z4851,Z1095,Z1095⟩,⟨(R Z1971 u104 104),Z5546,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z3015 u106 106),(R Z6726 u68 68),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4259 u86 86),(R Z7622 u58 58),(R u79 Z343 79)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4982 u76 76),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2218,Z5738,Z2218,Z2218⟩,⟨(R u127 Z3250 127),(R Z6850 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z585,Z4440,(R Z7796 u58 58),Z585⟩,⟨Z1529,Z5112,Z1529,Z1529⟩,⟨(R u112 Z2496 112),(R Z6034 u82 82),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3496,Z6990,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),Z4704,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1815,(R Z5354 u86 86),Z1815,Z1815⟩,⟨(R u113 Z2732 113),Z6342,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3722,Z7128,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4072 u76 76),(R Z7353 u83 83),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4891,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5579,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3062 127),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4294 u86 86),(R Z7655 u92 92),(R u1 Z420 1)⟩,⟨Z1397,(R Z5010 u76 76),Z1397,Z1397⟩,⟨Z2251,Z5777,Z2251,Z2251⟩,⟨(R u127 Z3295 127),Z6890,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4504,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5142,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6110,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3553,Z7032,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z766 15),(R Z4749 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u116 Z1858 116),(R Z5382 u86 86),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2776,Z6514,Z2776,Z2776⟩,⟨Z3827,(R Z7172 u58 58),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R (R Z7229 u82 82) u92 92),(R u65 Z20 65)⟩,⟨Z936,(R Z4793 u86 86),Z936,Z936⟩,⟨Z1923,Z5451,Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z6610,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z270,(R Z4126 u86 86),(R (R Z7433 u58 58) u92 92),Z270⟩,⟨Z1267,(R (R Z4942 u76 76) u86 86),Z1267,Z1267⟩,⟨Z2121,Z5655,Z2121,Z2121⟩,⟨(R u63 (R u62 Z3128 62) 63),(R Z6787 u68 68),(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨Z480,Z4348,Z7707,Z480⟩,⟨Z1480,(R Z5049 u76 76),Z1480,Z1480⟩,⟨Z2330,Z5866,Z2330,Z2330⟩,⟨Z3372,(R Z6922 u83 83),Z3372,Z3372⟩⟩,⟨⟨Z706,Z4560,Z706,Z706⟩,⟨Z1712,Z5190,Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R Z6194 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3620,Z7072,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3990,(R (R Z7256 u58 58) u82 82),(R u1 Z37 1)⟩,⟨(R Z1071 u86 86),Z4824,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1942,Z5518,Z1942,Z1942⟩,⟨(R u113 Z2947 113),(R Z6698 u58 58),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z299 u86 86),Z4158,(R Z7488 u58 58),(R Z299 u86 86)⟩,⟨Z1296,(R Z4966 u76 76),Z1296,Z1296⟩,⟨(R u42 Z2151 42),Z5712,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3232 63),(R Z6829 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4402,(R Z7758 u58 58),(R u79 Z556 79)⟩,⟨(R u62 Z1510 62),Z5093,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 (R u42 Z2367 42) 62),(R Z5986 u68 68),(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,⟨Z3455,(R Z6970 u58 58),Z3455,Z3455⟩⟩,⟨⟨Z722,Z4630,Z722,Z722⟩,⟨Z1787,(R Z5335 u86 86),Z1787,Z1787⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z6262 u83 83),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3689,(R Z7113 u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4028,(R Z7298 u83 83),(R u1 Z100 1)⟩,⟨Z1129,Z4860,Z1129,Z1129⟩,⟨Z1975,Z5553,Z1975,Z1975⟩,⟨(R u63 Z3019 63),(R Z6733 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z353,(R Z4264 u86 86),(R Z7633 u92 92),Z353⟩,⟨Z1343,(R Z4989 u76 76),Z1343,Z1343⟩,⟨Z2229,Z5750,Z2229,Z2229⟩,⟨(R u127 Z3256 127),(R Z6858 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z590,Z4462,(R Z7817 u58 58),Z590⟩,⟨(R (R Z1548 u86 86) u126 126),Z5121,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6062,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3505,Z6995,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4735 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1820,(R Z5363 u86 86),Z1820,Z1820⟩,⟨(R u113 Z2743 113),Z6411,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3738,(R Z7136 u58 58),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4080 u76 76),(R (R Z7387 u58 58) u83 83),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4906 u76 76),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u40 Z2033 40),Z5598,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R (R Z3092 u52 52) u58 58),(R (R Z6756 u68 68) u82 82),(R (R Z3092 u52 52) u58 58),(R (R Z3092 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4308 u86 86),(R Z7665 u92 92),(R u65 Z440 65)⟩,⟨Z1404,(R Z5016 u76 76),Z1404,Z1404⟩,⟨(R u42 Z2258 42),Z5790,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z6895,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z669,Z4516,Z669,Z669⟩,⟨(R Z1628 u24 24),Z5149,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2532 113),Z6127,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3561,(R Z7038 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z792 79),Z4756,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1892,(R Z5392 u86 86),Z1892,Z1892⟩,⟨(R (R Z2803 u86 86) u126 126),Z6538,(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,⟨Z3832,(R (R Z7178 u82 82) u83 83),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R (R Z7236 u82 82) u92 92),(R u65 Z24 65)⟩,⟨(R Z941 u20 20),Z4801,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1927 40),Z5462,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6654,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z275,Z4134,Z7439,Z275⟩,⟨Z1277,(R (R Z4947 u76 76) u86 86),Z1277,Z1277⟩,⟨(R Z2131 u106 106),Z5663,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3163 127),(R Z6808 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4360,Z7725,(R (R Z507 u76 76) u106 106)⟩,⟨Z1494,(R Z5075 u86 86),Z1494,Z1494⟩,⟨(R Z2343 u111 111),Z5915,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3378,Z6933,Z3378,Z3378⟩⟩,⟨⟨Z710,Z4578,Z710,Z710⟩,⟨(R u42 Z1729 42),(R Z5317 u86 86),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6210 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3639,(R Z7081 u58 58),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R Z7267 u82 82),(R u1 Z41 1)⟩,⟨Z1081,Z4836,Z1081,Z1081⟩,⟨Z1957,Z5533,Z1957,Z1957⟩,⟨(R u113 Z2956 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4172,(R (R Z7577 u58 58) u92 92),(R u15 Z314 15)⟩,⟨Z1305,(R Z4971 u76 76),Z1305,Z1305⟩,⟨(R (R u42 Z2159 42) u58 58),Z5719,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u63 Z3237 63),(R Z6837 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z573,Z4416,(R Z7765 u58 58),Z573⟩,⟨Z1514,Z5102,Z1514,Z1514⟩,⟨Z2383,(R Z6006 u68 68),Z2383,Z2383⟩,⟨Z3462,(R Z6976 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z730 15),Z4642,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1797,(R Z5341 u86 86),Z1797,Z1797⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z6286 u83 83),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3697,Z7118,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R (R Z7333 u83 83) u92 92),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),Z4866,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1980 40),Z5560,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z3037 63),(R Z6739 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4272 u86 86),(R Z7643 u92 92),(R u40 Z371 40)⟩,⟨Z1362,(R Z4997 u76 76),Z1362,Z1362⟩,⟨(R Z2238 u111 111),Z5758,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z6876 u68 68),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4478,(R Z7842 u58 58),(R u15 Z621 15)⟩,⟨(R (R Z1552 u86 86) u126 126),Z5129,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u49 Z2511 49),Z6082,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3524,(R Z7000 u58 58),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z752 79),(R Z4739 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1827,(R Z5370 u86 86),Z1827,Z1827⟩,⟨Z2753,(R Z6450 u92 92),Z2753,Z2753⟩,⟨Z3763,Z7150,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4090 u76 76),(R Z7411 u92 92),(R u65 Z227 65)⟩,⟨Z1235,(R Z4910 u76 76),Z1235,Z1235⟩,⟨(R u40 Z2040 40),Z5605,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3096 u52 52),(R (R (R Z6763 u58 58) u68 68) u82 82),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u65 Z449 65),Z4320,(R (R Z7677 u58 58) u92 92),(R u65 Z449 65)⟩,⟨Z1413,(R Z5023 u76 76),Z1413,Z1413⟩,⟨Z2276,Z5802,Z2276,Z2276⟩,⟨Z3320,(R (R Z6901 u82 82) u83 83),Z3320,Z3320⟩⟩,⟨⟨Z690,Z4524,Z690,Z690⟩,⟨(R u88 Z1646 88),Z5157,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2536 113),Z6149,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3589,(R Z7044 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4760,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1899,(R Z5406 u86 86),Z1899,Z1899⟩,⟨(R u63 Z2808 63),Z6550,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3860,(R (R Z7190 u82 82) u92 92),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R Z7197 u82 82),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),(R Z4785 u86 86),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1911,Z5432,Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z6563,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4109 u76 76),(R Z7423 u92 92),(R u65 Z239 65)⟩,⟨Z1256,(R Z4918 u76 76),Z1256,Z1256⟩,⟨(R (R u40 Z2051 40) u48 48),Z5615,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u116 Z3108 116),(R (R Z6773 u68 68) u83 83),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z462,Z4330,(R (R Z7687 u58 58) u92 92),Z462⟩,⟨Z1464,(R Z5031 u76 76),Z1464,Z1464⟩,⟨Z2316,Z5825,Z2316,Z2316⟩,⟨Z3327,(R Z6908 u82 82),Z3327,Z3327⟩⟩,⟨⟨Z695,Z4542,Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5167,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6166 u58 58),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3613,(R (R Z7052 u58 58) u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3976 u76 76),(R Z7246 u82 82),(R u65 Z29 65)⟩,⟨Z1046,Z4815,Z1046,Z1046⟩,⟨Z1934,Z5478,Z1934,Z1934⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6671 u58 58),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨Z288,Z4144,(R Z7452 u58 58),Z288⟩,⟨Z1286,(R Z4955 u76 76),Z1286,Z1286⟩,⟨(R u42 Z2138 42),Z5695,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u62 Z3197 62),(R (R Z6820 u68 68) u92 92),(R u62 Z3197 62),(R u62 Z3197 62)⟩⟩,⟨⟨Z512,Z4376,Z7739,Z512⟩,⟨Z1500,(R Z5080 u86 86),Z1500,Z1500⟩,⟨(R u42 Z2353 42),(R Z5954 u68 68),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3432,Z6941,Z3432,Z3432⟩⟩,⟨⟨Z715,Z4600,Z715,Z715⟩,⟨(R Z1759 u106 106),(R Z5325 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 Z2678 116),(R (R Z6231 u58 58) u82 82),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3651,Z7105,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R Z7283 u82 82),(R u65 Z66 65)⟩,⟨Z1086,Z4847,Z1086,Z1086⟩,⟨Z1968,Z5540,Z1968,Z1968⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z6720 u68 68),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4254 u86 86),(R Z7604 u58 58),(R u79 Z335 79)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4979 u76 76),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2212,Z5727,Z2212,Z2212⟩,⟨(R u63 Z3247 63),(R Z6843 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z581,Z4432,(R Z7786 u58 58),Z581⟩,⟨(R u62 Z1519 62),Z5107,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6027 u58 58) u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3491,Z6982,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z737 15),Z4688,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1812,(R Z5350 u86 86),Z1812,Z1812⟩,⟨(R u49 Z2719 49),Z6311,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3716,Z7124,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4058 u76 76) u86 86),(R Z7344 u83 83),(R Z164 u20 20)⟩,⟨(R Z1181 u83 83),Z4880,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2022,Z5574,Z2022,Z2022⟩,⟨(R u127 Z3056 127),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,(R Z4282 u86 86),(R Z7650 u92 92),Z406⟩,⟨(R Z1390 u92 92),(R Z5004 u76 76),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u42 Z2245 42),Z5766,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3269 63),Z6886,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4494,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5138,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6099 u58 58),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3540,(R Z7026 u58 58),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z761 15),(R Z4745 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1846,(R Z5377 u86 86),Z1846,Z1846⟩,⟨(R u62 Z2768 62),(R (R Z6491 u58 58) u92 92),(R u62 Z2768 62),(R u62 Z2768 62)⟩,⟨Z3817,Z7165,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R (R Z7226 u58 58) u82 82),(R u1 Z12 1)⟩,⟨Z889,(R Z4789 u86 86),Z889,Z889⟩,⟨Z1919,Z5444,Z1919,Z1919⟩,⟨(R u127 Z2847 127),Z6582,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z263,(R Z4114 u76 76),(R Z7428 u92 92),Z263⟩,⟨Z1262,(R (R Z4939 u76 76) u86 86),Z1262,Z1262⟩,⟨Z2083,Z5650,Z2083,Z2083⟩,⟨(R Z3120 u92 92),(R Z6782 u68 68),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u42 Z475 42),Z4338,(R Z7696 u58 58),(R u42 Z475 42)⟩,⟨Z1471,(R Z5044 u76 76),Z1471,Z1471⟩,⟨Z2327,Z5854,Z2327,Z2327⟩,⟨Z3353,(R Z6917 u83 83),Z3353,Z3353⟩⟩,⟨⟨Z703,Z4554,Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5180,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6182 u82 82),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3617,(R (R Z7067 u58 58) u83 83),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3986 u86 86),(R Z7251 u82 82),(R u65 Z34 65)⟩,⟨Z1064,Z4820,Z1064,Z1064⟩,⟨(R u40 Z1938 40),Z5509,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2940 113),(R Z6686 u58 58),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4152,Z7481,(R Z296 u86 86)⟩,⟨Z1290,(R Z4961 u76 76),Z1290,Z1290⟩,⟨(R u42 Z2145 42),Z5708,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u62 Z3201 62),(R (R Z6825 u68 68) u92 92),(R u62 Z3201 62),(R u62 Z3201 62)⟩⟩,⟨⟨(R u79 Z550 79),Z4390,Z7746,(R u79 Z550 79)⟩,⟨(R u62 Z1507 62),(R Z5086 u86 86),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2358 62),(R (R Z5966 u68 68) u83 83),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3451,Z6961,Z3451,Z3451⟩⟩,⟨⟨Z719,Z4616,Z719,Z719⟩,⟨(R Z1763 u106 106),(R Z5330 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2684 116),(R Z6250 u83 83),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3668,(R Z7109 u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,Z4018,(R (R Z7292 u58 58) u82 82),Z88⟩,⟨Z1096,Z4856,Z1096,Z1096⟩,⟨(R Z1972 u104 104),Z5548,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z6729 u68 68),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4260 u86 86),(R Z7626 u58 58),(R u79 Z344 79)⟩,⟨(R Z1339 u82 82),(R Z4983 u76 76),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2219,Z5740,Z2219,Z2219⟩,⟨(R u127 Z3252 127),(R Z6851 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z586,Z4448,(R Z7807 u58 58),Z586⟩,⟨Z1532,Z5113,Z1532,Z1532⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6038 u83 83),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3498,(R Z6991 u58 58),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),Z4722,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,(R Z5358 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R Z6346 u58 58),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3733,Z7129,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z194,(R Z4074 u76 76),(R Z7360 u83 83),Z194⟩,⟨(R u88 Z1216 88),Z4892,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5584,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3063 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4302 u86 86),(R Z7658 u92 92),(R u1 Z426 1)⟩,⟨Z1398,(R Z5012 u76 76),Z1398,Z1398⟩,⟨Z2252,Z5780,Z2252,Z2252⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6891,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4506,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5145,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6118,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3555,(R Z7033 u58 58),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z786 79),(R Z4752 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5384 u86 86),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R Z2800 u126 126),Z6519,(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3828,(R (R Z7173 u82 82) u83 83),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R (R Z7230 u82 82) u92 92),(R u65 Z21 65)⟩,⟨Z937,(R Z4794 u86 86),Z937,Z937⟩,⟨Z1924,Z5452,Z1924,Z1924⟩,⟨Z2855,Z6622,Z2855,Z2855⟩⟩,⟨⟨Z271,(R Z4127 u86 86),Z7434,Z271⟩,⟨Z1268,(R (R Z4943 u76 76) u86 86),Z1268,Z1268⟩,⟨Z2122,Z5657,Z2122,Z2122⟩,⟨(R u63 Z3136 63),(R Z6788 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z491,Z4350,Z7719,Z491⟩,⟨Z1481,(R Z5054 u76 76),Z1481,Z1481⟩,⟨Z2338,Z5879,Z2338,Z2338⟩,⟨Z3373,(R Z6923 u83 83),Z3373,Z3373⟩⟩,⟨⟨Z707,Z4568,Z707,Z707⟩,⟨(R u42 Z1723 42),(R Z5313 u86 86),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2575 113),(R Z6195 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3632,Z7073,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3992,(R Z7260 u82 82),(R u1 Z38 1)⟩,⟨(R Z1072 u86 86),Z4827,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1943,Z5519,Z1943,Z1943⟩,⟨(R u113 Z2952 113),(R Z6699 u58 58),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z4160,(R Z7567 u92 92),Z300⟩,⟨Z1299,(R Z4968 u76 76),Z1299,Z1299⟩,⟨(R u42 Z2154 42),Z5714,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3233 63),(R Z6830 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4404,Z7761,(R u79 Z557 79)⟩,⟨Z1511,Z5096,Z1511,Z1511⟩,⟨(R u62 Z2368 62),(R Z5990 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3456,(R Z6971 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z723,Z4632,Z723,Z723⟩,⟨Z1788,(R Z5337 u86 86),Z1788,Z1788⟩,⟨(R u116 Z2690 116),(R Z6270 u83 83),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3690,(R Z7114 u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4030,(R Z7305 u83 83),(R u1 Z102 1)⟩,⟨Z1141,Z4862,Z1141,Z1141⟩,⟨(R Z1976 u104 104),Z5554,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z3023 63),(R (R Z6736 u68 68) u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4266 u86 86),(R Z7638 u92 92),(R u40 Z357 40)⟩,⟨Z1355,(R Z4991 u76 76),Z1355,Z1355⟩,⟨Z2235,Z5753,Z2235,Z2235⟩,⟨(R u127 Z3257 127),(R Z6861 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,Z4470,Z7835,Z618⟩,⟨(R Z1549 u126 126),Z5125,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6063,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3506,Z6996,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z748 79),(R Z4736 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1822,(R Z5364 u86 86),Z1822,Z1822⟩,⟨(R u113 Z2744 113),Z6430,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3739,Z7139,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4084 u76 76),(R (R Z7391 u58 58) u83 83),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4907 u76 76),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u40 Z2034 40),Z5599,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R (R Z3093 u52 52) u58 58),(R (R Z6758 u68 68) u82 82),(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z441 65),Z4314,(R (R Z7666 u58 58) u92 92),(R u65 Z441 65)⟩,⟨Z1406,(R Z5018 u76 76),Z1406,Z1406⟩,⟨Z2262,Z5791,Z2262,Z2262⟩,⟨Z3317,Z6896,Z3317,Z3317⟩⟩,⟨⟨Z671,Z4518,Z671,Z671⟩,⟨Z1629,Z5151,Z1629,Z1629⟩,⟨(R u113 Z2533 113),Z6130,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3572,(R (R Z7041 u82 82) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4757,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1893,(R Z5394 u86 86),Z1893,Z1893⟩,⟨(R (R Z2804 u86 86) u126 126),Z6539,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3854,(R (R Z7179 u82 82) u83 83),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R (R (R Z7237 u58 58) u82 82) u92 92),(R u65 Z25 65)⟩,⟨Z1023,Z4807,Z1023,Z1023⟩,⟨(R u40 Z1928 40),Z5464,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u116 Z2886 116),Z6658,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z277,Z4136,Z7440,Z277⟩,⟨Z1280,(R (R Z4949 u76 76) u86 86),Z1280,Z1280⟩,⟨(R Z2133 u106 106),Z5669,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3164 127),(R Z6809 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4362,(R Z7726 u58 58),(R (R Z508 u76 76) u106 106)⟩,⟨Z1495,(R Z5076 u86 86),Z1495,Z1495⟩,⟨(R Z2344 u111 111),Z5931,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3380,(R Z6934 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z711,Z4580,Z711,Z711⟩,⟨(R u42 Z1730 42),(R Z5318 u86 86),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6214 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3641,Z7096,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4000,(R Z7270 u82 82),(R u1 Z42 1)⟩,⟨Z1082,Z4838,Z1082,Z1082⟩,⟨Z1958,Z5534,Z1958,Z1958⟩,⟨(R u113 Z2958 113),(R (R Z6715 u68 68) u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4178,Z7586,(R u15 Z320 15)⟩,⟨Z1320,(R Z4973 u76 76),Z1320,Z1320⟩,⟨Z2189,Z5720,Z2189,Z2189⟩,⟨(R u63 Z3238 63),(R (R Z6838 u58 58) u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z576,Z4422,(R Z7768 u58 58),Z576⟩,⟨(R u62 Z1515 62),Z5103,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u112 Z2389 112),(R Z6010 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3465,(R Z6977 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z731 15),Z4644,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1798,(R Z5342 u86 86),Z1798,Z1798⟩,⟨(R u116 Z2694 116),(R (R Z6290 u58 58) u83 83),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3706,Z7119,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4042,(R (R Z7338 u83 83) u92 92),(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 Z1158 88),Z4868,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2003,Z5561,Z2003,Z2003⟩,⟨(R u127 Z3045 127),(R Z6742 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4274 u86 86),(R Z7644 u92 92),(R Z374 u24 24)⟩,⟨Z1364,(R Z4999 u76 76),Z1364,Z1364⟩,⟨(R Z2240 u111 111),Z5759,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3264,(R (R Z6877 u58 58) u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z622 15),Z4480,(R Z7845 u58 58),(R u15 Z622 15)⟩,⟨Z1553,Z5132,Z1553,Z1553⟩,⟨(R u49 Z2514 49),Z6083,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3528,Z7007,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z754 79),(R Z4740 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1829 40),(R Z5371 u86 86),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u62 Z2755 62),(R Z6454 u92 92),(R u62 Z2755 62),(R u62 Z2755 62)⟩,⟨Z3765,(R Z7151 u58 58),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4092 u76 76),Z7413,(R u65 Z232 65)⟩,⟨Z1236,(R Z4911 u76 76),Z1236,Z1236⟩,⟨(R u40 Z2042 40),Z5606,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R (R Z3097 u52 52) u58 58),(R (R Z6764 u68 68) u83 83),(R (R Z3097 u52 52) u58 58),(R (R Z3097 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z450 65),Z4322,(R Z7680 u92 92),(R u65 Z450 65)⟩,⟨(R Z1415 u20 20),(R Z5024 u76 76),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u112 Z2285 112),Z5804,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3321,(R Z6902 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z691,Z4530,Z691,Z691⟩,⟨(R u88 Z1647 88),Z5159,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2537 113),Z6150,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3591,(R Z7045 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4762,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1900,(R Z5409 u86 86),Z1900,Z1900⟩,⟨(R u63 Z2811 63),Z6551,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3861,(R Z7191 u82 82),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3873,(R Z7200 u82 82),(R u1 Z8 1)⟩,⟨(R Z886 u20 20),(R Z4786 u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1912,Z5434,Z1912,Z1912⟩,⟨(R u127 Z2840 127),(R Z6566 u58 58),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z247,(R Z4110 u76 76),(R Z7424 u92 92),Z247⟩,⟨Z1257,(R Z4919 u76 76),Z1257,Z1257⟩,⟨(R (R u40 Z2052 40) u48 48),Z5622,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z3109,(R (R (R Z6778 u58 58) u68 68) u83 83),Z3109,Z3109⟩⟩,⟨⟨(R u42 Z463 42),Z4332,Z7688,(R u42 Z463 42)⟩,⟨Z1465,(R Z5033 u76 76),Z1465,Z1465⟩,⟨Z2318,Z5826,Z2318,Z2318⟩,⟨Z3328,(R Z6912 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z696,Z4544,Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5169,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6167 u58 58),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3614,(R (R Z7056 u83 83) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3978,(R (R Z7247 u58 58) u82 82),(R u65 Z30 65)⟩,⟨Z1048,Z4816,Z1048,Z1048⟩,⟨(R u40 Z1935 40),Z5479,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2912,Z6674,Z2912,Z2912⟩⟩,⟨⟨Z291,Z4146,Z7459,Z291⟩,⟨Z1287,(R Z4956 u76 76),Z1287,Z1287⟩,⟨(R u42 Z2140 42),Z5699,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u62 (R Z3198 u58 58) 62),(R (R Z6821 u68 68) u92 92),(R u62 (R Z3198 u58 58) 62),(R u62 (R Z3198 u58 58) 62)⟩⟩,⟨⟨(R u15 Z518 15),Z4384,(R Z7740 u58 58),(R u15 Z518 15)⟩,⟨Z1502,(R Z5082 u86 86),Z1502,Z1502⟩,⟨(R u62 (R u42 Z2354 42) 62),(R Z5955 u68 68),(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨Z3434,Z6944,Z3434,Z3434⟩⟩,⟨⟨Z716,Z4604,Z716,Z716⟩,⟨(R Z1760 u106 106),(R Z5327 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z6234 u83 83),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3661,(R Z7106 u58 58),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4010,(R Z7285 u82 82),(R u65 Z68 65)⟩,⟨Z1093,Z4849,Z1093,Z1093⟩,⟨Z1969,Z5542,Z1969,Z1969⟩,⟨(R Z3013 u126 126),(R Z6721 u68 68),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4256 u86 86),(R Z7611 u58 58),(R u79 Z340 79)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4980 u76 76),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2214,Z5729,Z2214,Z2214⟩,⟨(R u127 Z3248 127),(R Z6846 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z582,Z4436,Z7789,Z582⟩,⟨(R u62 Z1520 62),Z5109,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u112 Z2492 112),Z6030,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3493,Z6987,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z738 15),Z4698,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1813,(R Z5352 u86 86),Z1813,Z1813⟩,⟨(R u113 Z2727 113),Z6326,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3718,Z7126,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4062 u76 76),(R Z7351 u83 83),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4881,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5575,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z3057 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4284 u86 86),(R (R Z7651 u58 58) u92 92),(R u1 Z414 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5006 u76 76),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u42 Z2246 42),Z5774,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3271 63),Z6888,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4496,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5139,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6102 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3542,Z7029,Z3542,Z3542⟩⟩,⟨⟨(R u15 Z763 15),(R Z4746 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u116 Z1847 116),(R Z5379 u86 86),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2769,Z6494,Z2769,Z2769⟩,⟨Z3823,(R Z7166 u58 58),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R (R Z7227 u82 82) u92 92),(R u1 Z18 1)⟩,⟨Z934,(R Z4790 u86 86),Z934,Z934⟩,⟨Z1920,Z5445,Z1920,Z1920⟩,⟨(R u127 Z2849 127),Z6594,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z267,(R Z4116 u76 76),(R Z7429 u92 92),Z267⟩,⟨Z1264,(R (R Z4940 u76 76) u86 86),Z1264,Z1264⟩,⟨(R u42 Z2084 42),Z5653,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3124,(R Z6783 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u42 Z477 42),Z4340,Z7699,(R u42 Z477 42)⟩,⟨Z1478,(R Z5045 u76 76),Z1478,Z1478⟩,⟨Z2328,Z5855,Z2328,Z2328⟩,⟨Z3357,(R (R Z6920 u83 83) u92 92),Z3357,Z3357⟩⟩,⟨⟨Z704,Z4556,Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5181,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6186 u82 82) u92 92),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3618,(R Z7070 u92 92),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,(R Z3987 u86 86),(R Z7252 u82 82),Z35⟩,⟨Z1065,Z4821,Z1065,Z1065⟩,⟨(R u40 Z1939 40),Z5510,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2943 113),(R Z6687 u58 58),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z297 u86 86),Z4154,Z7484,(R Z297 u86 86)⟩,⟨Z1291,(R Z4963 u76 76),Z1291,Z1291⟩,⟨(R u42 Z2147 42),Z5709,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u62 (R Z3202 u58 58) 62),(R (R Z6827 u68 68) u92 92),(R u62 (R Z3202 u58 58) 62),(R u62 (R Z3202 u58 58) 62)⟩⟩,⟨⟨(R u79 Z551 79),Z4392,(R Z7747 u58 58),(R u79 Z551 79)⟩,⟨Z1508,Z5090,Z1508,Z1508⟩,⟨(R u62 (R u42 Z2365 42) 62),(R Z5970 u68 68),(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,⟨Z3452,Z6966,Z3452,Z3452⟩⟩,⟨⟨Z720,Z4626,Z720,Z720⟩,⟨Z1765,(R Z5331 u86 86),Z1765,Z1765⟩,⟨(R u116 (R u84 Z2686 84) 116),(R Z6254 u83 83),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3670,(R Z7110 u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4020,(R Z7296 u83 83),(R u1 Z91 1)⟩,⟨(R Z1100 u24 24),Z4857,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z1973 u104 104),Z5549,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R Z6730 u58 58) u68 68),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4262 u86 86),(R Z7629 u58 58),(R u79 Z346 79)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z4985 u76 76),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2223,Z5741,Z2223,Z2223⟩,⟨(R u127 Z3253 127),(R Z6854 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z587,Z4452,(R Z7811 u58 58),Z587⟩,⟨Z1538,Z5116,Z1538,Z1538⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6050,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3500,Z6992,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z744 79),Z4724,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1818,(R Z5360 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2738 113),(R Z6402 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3735,Z7132,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4076 u76 76),(R (R Z7361 u58 58) u83 83),(R u1 Z200 1)⟩,⟨(R u88 Z1218 88),Z4901,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2029 u111 111),Z5587,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3068,(R (R Z6754 u68 68) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z434 65),(R Z4304 u86 86),(R (R Z7659 u58 58) u92 92),(R u65 Z434 65)⟩,⟨Z1400,(R Z5013 u76 76),Z1400,Z1400⟩,⟨(R u42 Z2256 42),Z5781,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u127 Z3297 127),Z6892,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4508,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,Z5146,Z1606,Z1606⟩,⟨(R u113 Z2530 113),(R Z6122 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3557,(R Z7036 u58 58),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z787 79),Z4753,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1871,(R Z5387 u86 86),Z1871,Z1871⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6530 u58 58),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3829,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R (R Z7233 u82 82) u92 92),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R Z4796 u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z1925 40),Z5454,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2859,Z6623,Z2859,Z2859⟩⟩,⟨⟨Z272,Z4130,Z7435,Z272⟩,⟨Z1273,(R (R Z4944 u76 76) u86 86),Z1273,Z1273⟩,⟨Z2125,Z5660,Z2125,Z2125⟩,⟨(R u63 Z3140 63),(R Z6791 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z502,Z4352,Z7721,Z502⟩,⟨Z1482,(R Z5073 u86 86),Z1482,Z1482⟩,⟨Z2340,Z5903,Z2340,Z2340⟩,⟨Z3375,(R Z6927 u83 83),Z3375,Z3375⟩⟩,⟨⟨Z708,Z4570,Z708,Z708⟩,⟨(R u42 Z1726 42),(R Z5314 u86 86),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u49 Z2609 49),(R Z6198 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3633,Z7077,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3994,(R Z7263 u82 82),(R u1 Z39 1)⟩,⟨(R Z1074 u86 86),Z4829,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1955,Z5530,Z1955,Z1955⟩,⟨(R u113 Z2953 113),(R Z6711 u58 58),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4168,(R Z7573 u92 92),(R u15 Z308 15)⟩,⟨Z1300,(R Z4969 u76 76),Z1300,Z1300⟩,⟨(R (R u42 Z2157 42) u58 58),Z5715,(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u63 Z3234 63),(R Z6833 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4410,(R Z7762 u58 58),(R Z562 u76 76)⟩,⟨Z1512,Z5099,Z1512,Z1512⟩,⟨(R u112 Z2376 112),(R Z5991 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3458,(R Z6972 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z726 15),Z4638,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1789,(R Z5338 u86 86),Z1789,Z1789⟩,⟨(R u116 (R u84 Z2691 84) 116),(R Z6274 u83 83),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3691,(R Z7116 u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4032,(R (R Z7331 u58 58) u83 83),(R u1 Z104 1)⟩,⟨Z1142,Z4863,Z1142,Z1142⟩,⟨Z1977,Z5556,Z1977,Z1977⟩,⟨(R u63 Z3024 63),(R Z6737 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4268 u86 86),(R Z7641 u92 92),(R u40 Z360 40)⟩,⟨Z1356,(R Z4992 u76 76),Z1356,Z1356⟩,⟨(R Z2236 u111 111),Z5755,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3259 127),(R Z6869 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4472,(R Z7836 u58 58),(R u15 Z619 15)⟩,⟨(R (R Z1550 u86 86) u126 126),Z5127,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u49 Z2509 49),Z6066,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3517,Z6997,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z749 79),(R Z4737 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1823 40),(R Z5365 u86 86),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2745 113),Z6443,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3741,(R Z7144 u58 58),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4086 u76 76),(R (R Z7394 u58 58) u83 83),(R u65 Z225 65)⟩,⟨(R u88 Z1228 88),(R Z4908 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 Z2036 40),Z5600,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z3094 u58 58),(R (R Z6759 u68 68) u82 82),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u65 Z446 65),Z4316,(R Z7673 u92 92),(R u65 Z446 65)⟩,⟨Z1407,(R Z5019 u76 76),Z1407,Z1407⟩,⟨(R u112 Z2273 112),Z5793,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3318,Z6899,Z3318,Z3318⟩⟩,⟨⟨Z688,Z4520,Z688,Z688⟩,⟨(R Z1630 u24 24),Z5154,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2534 113),Z6131,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3575,(R Z7042 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4758,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1894,(R Z5395 u86 86),Z1894,Z1894⟩,⟨(R (R Z2805 u86 86) u126 126),Z6546,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3858,(R (R Z7186 u82 82) u83 83),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R Z7238 u82 82),(R u65 Z26 65)⟩,⟨Z1025,Z4810,Z1025,Z1025⟩,⟨Z1929,Z5465,Z1929,Z1929⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6667,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨Z282,Z4138,Z7442,Z282⟩,⟨Z1282,(R (R Z4950 u76 76) u86 86),Z1282,Z1282⟩,⟨(R Z2134 u106 106),Z5670,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3165 127),(R (R Z6817 u58 58) u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4364,Z7728,(R (R Z509 u76 76) u106 106)⟩,⟨Z1496,(R Z5077 u86 86),Z1496,Z1496⟩,⟨(R Z2345 u111 111),Z5935,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3395,Z6935,Z3395,Z3395⟩⟩,⟨⟨Z712,Z4584,Z712,Z712⟩,⟨Z1735,(R Z5321 u86 86),Z1735,Z1735⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6218 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3642,Z7097,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R (R Z7271 u58 58) u82 82),(R u1 Z43 1)⟩,⟨Z1083,Z4839,Z1083,Z1083⟩,⟨Z1959,Z5536,Z1959,Z1959⟩,⟨Z2961,(R Z6716 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z4180,(R Z7587 u58 58),(R u79 Z328 79)⟩,⟨Z1321,(R Z4974 u76 76),Z1321,Z1321⟩,⟨Z2191,Z5722,Z2191,Z2191⟩,⟨(R u63 Z3239 63),(R Z6839 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z577,Z4424,Z7770,Z577⟩,⟨(R u62 Z1516 62),Z5104,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2399 u106 106) u126 126),(R Z6011 u68 68),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3467,(R Z6978 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z732 15),Z4676,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1799,(R Z5343 u86 86),Z1799,Z1799⟩,⟨Z2700,(R (R Z6291 u58 58) u83 83),Z2700,Z2700⟩,⟨Z3707,Z7120,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z146,Z4044,(R (R Z7339 u83 83) u92 92),Z146⟩,⟨(R u88 Z1159 88),Z4873,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2015,Z5563,Z2015,Z2015⟩,⟨(R u127 Z3049 127),(R Z6743 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4276 u86 86),(R Z7646 u92 92),(R u88 Z382 88)⟩,⟨Z1383,(R Z5000 u76 76),Z1383,Z1383⟩,⟨(R Z2241 u111 111),Z5762,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 (R u62 Z3265 62) 63),(R Z6879 u68 68),(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4482,(R Z7848 u58 58),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5133,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),Z6094,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3531,Z7011,Z3531,Z3531⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4741 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u40 Z1831 40),(R Z5373 u86 86),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u62 Z2764 62),(R Z6470 u92 92),(R u62 Z2764 62),(R u62 Z2764 62)⟩,⟨Z3773,Z7161,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4098 u76 76),Z7414,(R u65 Z233 65)⟩,⟨Z1241,(R Z4912 u76 76),Z1241,Z1241⟩,⟨(R u40 Z2043 40),Z5608,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u116 Z3099 116),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4324,(R (R Z7681 u58 58) u92 92),(R u65 Z452 65)⟩,⟨(R Z1416 u20 20),(R Z5026 u76 76),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5805,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3324,(R (R Z6905 u82 82) u92 92),Z3324,Z3324⟩⟩,⟨⟨Z692,Z4532,Z692,Z692⟩,⟨(R Z1655 u92 92),Z5162,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2538 113),Z6154,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3593,(R Z7047 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4765,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1901,(R Z5415 u86 86),Z1901,Z1901⟩,⟨(R u63 Z2814 63),Z6554,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3863,(R Z7192 u82 82),Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35072 ok35072)
