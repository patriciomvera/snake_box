import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s12310 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1098979471933243428) (lf 57349) (lf 57349)) (lf 12953559227) (lf 3490065) (lf 981890277923356696)) (node (node (lf 10470137988) (lf 1098993765584617540) (lf 10470137988) (lf 10470137988)) (lf 102158438020455122562727954) (lf 3277139) (lf 105558888251456)) (node (lf 103364630364300) (lf 7852564517) (lf 783715955829489692) (lf 103360468910140)) (node (lf 32439284424723) (lf 7986667575) (lf 119857707090010) (lf 6936804511016068513804))) (node (node (node (lf 1335435) (lf 1098993765584617508) (lf 1335435) (lf 1335435)) (lf 1564859) (lf 3260709) (lf 8053981208)) (node (lf 10134659219) (lf 12618104422856248573974) (lf 3178857) (lf 8053751884)) (node (lf 4362346525) (lf 15906726059) (lf 95668451049518) (lf 134148204068959)) (node (lf 134153036513428) (lf 16980598971) (lf 7516389392) (lf 1098955282677530636))) (node (node (node (lf 10000375941) (lf 828755796904312874) (lf 10000375941) (lf 10000375941)) (lf 55531042086981) (lf 3227955) (lf 85769423781916)) (node (lf 10537312389) (lf 51132995575837) (lf 3506553) (lf 6375637000)) (node (lf 12282290311) (lf 7449960527) (lf 107215269249088) (lf 846770192460890120)) (node (lf 66524279136281) (lf 139105000128700) (lf 119852807913488) (lf 1062942980480253972))) (node (node (node (lf 13624254603) (lf 945857082321043512) (lf 13624254603) (lf 13624254603)) (lf 119860392116362) (lf 3178821) (lf 9298023804341949300790)) (node (lf 10537361547) (lf 1990885) (lf 89620666875920) (lf 76972794044428)) (node (lf 164929563033612) (lf 16846315699) (lf 13087146060) (lf 945832893064970252)) (node (lf 7010609527555859234970) (lf 8658067521) (lf 1135002771930857496) (lf 91264028819492)))) (node (node (node (node (lf 548869) (lf 129754989035556) (lf 548869) (lf 548869)) (lf 16980091067) (lf 3326229) (lf 5235114008)) (node (node (lf 5301739535) (lf 134148204068932) (lf 5301739535) (lf 5301739535)) (lf 1089990970752647314) (lf 3539287) (lf 1135012667535753280)) (node (lf 221207) (lf 7047274567) (lf 107212853313564) (lf 115455096930374)) (node (lf 16308953267) (lf 66528306077753) (lf 138549404860528) (lf 828739303424589836))) (node (node (node (lf 7158066364012550996100) (lf 134148204068900) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11806492703664705601592) (lf 3211559) (lf 7084369465202851627036)) (node (lf 12013723795) (lf 137453652033738) (lf 3408241) (lf 8053981260)) (node (lf 303139) (lf 16846250155) (lf 95668451344430) (lf 828739301008310280)) (node (lf 93696104730989123407757334) (lf 2072701) (lf 85767007469584) (lf 9002920912068589207564))) (node (node (node (lf 11208417415) (lf 846770195413827626) (lf 11208417415) (lf 11208417415)) (lf 97926681115943859833552900) (lf 3359035) (lf 85767678967836)) (node (lf 5838675991) (lf 12839352759550854397980) (lf 3375485) (lf 6980100104)) (node (lf 1507494) (lf 131407344877742) (lf 107215269527616) (lf 15838248968)) (node (lf 1515703) (lf 1056879) (lf 864776894657298456) (lf 1062952876085051412))) (node (node (node (lf 13624369291) (lf 1062960575082479672) (lf 13624369291) (lf 13624369291)) (lf 42336231399437) (lf 3293509) (lf 100063611830326)) (node (lf 14698111115) (lf 1990887) (lf 10939383824) (lf 81370236551188)) (node (lf 11142328850567594852366) (lf 68727597867123) (lf 13086916686) (lf 1098955282677268492)) (node (lf 9224227823600260169882) (lf 3187075) (lf 100061195714584) (lf 945849385739436068)))) (node (node (node (node (lf 1138821) (lf 6174572580) (lf 1138821) (lf 1138821)) (lf 139101174472861) (lf 3490077) (lf 5637783576)) (node (node (lf 10035172900632860393480) (lf 129755928821834) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 64327135158341) (lf 3178845) (lf 981890277923520576)) (node (lf 86441664369572614215221262) (lf 16577781927) (lf 981874339434151964) (lf 134148203995206)) (node (lf 16443138197) (lf 8389615731) (lf 95660598820880) (lf 7748479264659274694668))) (node (node (node (lf 2483101701) (lf 129753512706086) (lf 2483101701) (lf 2483101701)) (lf 12953559225) (lf 3244331) (lf 864776895597117468)) (node (lf 14161436819) (lf 1126020317460381850) (lf 3539313) (lf 7516880974)) (node (lf 1400995) (lf 15906717924) (lf 864793393975787578) (lf 81366276538376)) (node (lf 7010591510958326464662) (lf 114852675792889672658288700) (lf 864791188308672528) (lf 129751768170508))) (node (node (node (lf 1188959098322862084) (lf 1062960574142955562) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12027736550504384708614) (lf 3350935) (lf 85769960947740)) (node (lf 13745439023113) (lf 843877) (lf 3473789) (lf 76972189581324)) (node (lf 837765199679471754) (lf 7852679251) (lf 13086867532) (lf 6789068428839538032652)) (node (lf 33539064487979) (lf 2056439) (lf 85769423388696) (lf 1098959680724041748))) (node (node (node (lf 1946296333) (lf 1098979471933538360) (lf 1946296333) (lf 1946296333)) (lf 1495245658989871116) (lf 3342663) (lf 864793388137316410)) (node (lf 85835946946058649289785356) (lf 1990851) (lf 138549404860432) (lf 111057050353700)) (node (lf 11745419407) (lf 13724936101522781798484) (lf 138551552344142) (lf 6789167508031340363788)) (node (lf 4094124061) (lf 3285391) (lf 102260219002904) (lf 97861098684452)))) (node (node (node (node (lf 1138823) (lf 15838265380) (lf 1138823) (lf 1138823)) (lf 516155) (lf 3490079) (lf 138546787237912)) (node (node (lf 1204243) (lf 134156257230940) (lf 1204243) (lf 1204243)) (lf 51132995510293) (lf 3318163) (lf 5637783628)) (node (lf 1237135) (lf 7181262891) (lf 819750800632234030) (lf 6980100188)) (node (lf 16443220117) (lf 8255135803) (lf 5100470288) (lf 9002857861673805905932))) (node (node (node (lf 4630618117) (lf 6789203553321033809962) (lf 4630618117) (lf 4630618117)) (lf 614467) (lf 3408175) (lf 864776898415689756)) (node (lf 10182981044251920580612) (lf 68725718605901) (lf 3309941) (lf 119854284357716)) (node (lf 10847144907794593103878) (lf 1957999) (lf 1135009371618508858) (lf 103358119837704)) (node (lf 9076653868811560468630) (lf 139105067245757) (lf 105561169854480) (lf 81368424153108))) (node (node (node (lf 5033517067) (lf 1099008062859935786) (lf 5033517067) (lf 5033517067)) (lf 99739700883462732043010058) (lf 3473729) (lf 95665565368366)) (node (lf 3959660571) (lf 942187) (lf 3383707) (lf 76972189859852)) (node (lf 4093992997) (lf 16443662547) (lf 13086933068) (lf 828739301008506892)) (node (lf 103916399583387) (lf 1958079) (lf 95662746484760) (lf 129752304943124))) (node (node (node (lf 85771370446980) (lf 129754989297724) (lf 85771370446980) (lf 85771370446980)) (lf 12322920488879339913230) (lf 3359055) (lf 102262098264122)) (node (lf 103914386186389) (lf 7852597349) (lf 13086851096) (lf 15838470180)) (node (lf 8781505959233624260750) (lf 138554908754148) (lf 13087211604) (lf 765688909446594572)) (node (lf 8389140541) (lf 3375377) (lf 1135009369000722456) (lf 945857082320945188))))) (node (node (node (node (node (lf 90117) (lf 103358656905252) (lf 90117) (lf 90117)) (lf 106115557187741) (lf 3522833) (lf 105560632983576)) (node (node (lf 1140973579) (lf 15838445636) (lf 1140973579) (lf 1140973579)) (lf 133055538421954) (lf 3424599) (lf 981890277923455040)) (node (lf 103364630315148) (lf 6778560549) (lf 837759151358033948) (lf 6375915588)) (node (lf 11289668611578869858322) (lf 16577880247) (lf 119859854573658) (lf 828739301813977100))) (node (node (node (lf 1597579) (lf 15838445604) (lf 1597579) (lf 1597579)) (lf 1564855) (lf 3309861) (lf 138546787516440)) (node (lf 10403094675) (lf 51133398278219) (lf 3211625) (lf 138546787287116)) (node (lf 2214797329) (lf 16040943819) (lf 95668451065902) (lf 666609712007053320)) (node (lf 134153036562580) (lf 16846315739) (lf 8053260304) (lf 129751767891980))) (node (node (node (lf 2617319431) (lf 1062950678538158122) (lf 2617319431) (lf 2617319431)) (lf 11953868503918561476612) (lf 3424567) (lf 85769960652828)) (node (lf 85771907383428) (lf 68725718556701) (lf 3539321) (lf 6375899144)) (node (lf 15503646887) (lf 7449731119) (lf 981890282822516800) (lf 129753780928520)) (node (lf 66524816023577) (lf 139105000063164) (lf 7516880912) (lf 1062950677061763092))) (node (node (node (lf 11476787339) (lf 101161244327992) (lf 11476787339) (lf 11476787339)) (lf 128656485138570) (lf 3195205) (lf 100061195894838)) (node (lf 12550643867) (lf 1876163) (lf 102265520603152) (lf 129751768096780)) (node (lf 164930771042316) (lf 16309182643) (lf 10939727948) (lf 76971988254732)) (node (lf 9224227824150620029098) (lf 8658034801) (lf 864791188308672536) (lf 129753512460324)))) (node (node (node (node (lf 155655) (lf 4698177572) (lf 155655) (lf 155655)) (lf 139100906021021) (lf 3424537) (lf 7516815384)) (node (node (lf 5301985295) (lf 134148203970630) (lf 5301985295) (lf 5301985295)) (lf 51132995625029) (lf 3359067) (lf 105558754050112)) (node (lf 221199) (lf 7047274535) (lf 89620667285532) (lf 6376095814)) (node (lf 8929061901273685835922) (lf 13872528070710259515448) (lf 138551552344176) (lf 1062950676524892172))) (node (node (node (lf 1089541) (lf 134156257230884) (lf 1089541) (lf 1089541)) (lf 96718788228421268288241696) (lf 3309863) (lf 819740902141902876)) (node (lf 14161207443) (lf 120410617757850) (lf 3457393) (lf 138546787582028)) (node (lf 319523) (lf 15772246187) (lf 1135002774548742190) (lf 846753699786227720)) (node (lf 101717107957911) (lf 68727329235005) (lf 85767544340496) (lf 945832893736435724))) (node (node (node (lf 91269532598407) (lf 1062952877561446442) (lf 91269532598407) (lf 91269532598407)) (lf 12027736550504854511682) (lf 3391803) (lf 85769960669212)) (node (lf 12282159251) (lf 778331) (lf 3391869) (lf 15838470152)) (node (lf 1400875) (lf 202317723713640) (lf 107215269593152) (lf 15838265352)) (node (lf 12953526455) (lf 1007727) (lf 85767007469592) (lf 945837291111743508))) (node (node (node (lf 13624500363) (lf 945857082992246840) (lf 13624500363) (lf 13624500363)) (lf 51132458688525) (lf 3342661) (lf 100063075008566)) (node (lf 14698373275) (lf 1990891) (lf 119857706909712) (lf 81370840555540)) (node (lf 11142328850567594819598) (lf 68727597867093) (lf 119859854393422) (lf 6272640659568023879692)) (node (lf 1548349) (lf 3195139) (lf 1135007169977434136) (lf 93465468026916)))) (node (node (node (node (lf 1204357) (lf 6979878948) (lf 1204357) (lf 1204357)) (lf 16980091037) (lf 3522845) (lf 5772001304)) (node (node (lf 1224988445433233416) (lf 1098989367538188362) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 46734814781461) (lf 3244381) (lf 105560633147456)) (node (lf 1269911) (lf 135255904018598) (lf 89620667564060) (lf 111057050501194)) (node (lf 12685090965) (lf 8389615723) (lf 100059182202896) (lf 846753701934104588))) (node (node (node (lf 4630585349) (lf 129753512722470) (lf 4630585349) (lf 4630585349)) (lf 106115624304824) (lf 3391789) (lf 864776895999770652)) (node (lf 46731190542357) (lf 51133398294605) (lf 3178869) (lf 8053751886)) (node (lf 1466531) (lf 16913375466) (lf 102265520750650) (lf 129752304353288)) (node (lf 9076653869361651925158) (lf 14020102025499227422780) (lf 100063611633680) (lf 1099008060846669836))) (node (node (node (lf 1188963496369373188) (lf 1062964972189532202) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 98531217821735768159698950) (lf 3375425) (lf 95663149383726)) (node (lf 31337759285257) (lf 942181) (lf 3506557) (lf 801717705861644300)) (node (lf 1053944579064422562) (lf 7718199347) (lf 10939433036) (lf 6936642381429482881036)) (node (lf 94905178124558541550665754) (lf 2056431) (lf 85769960259608) (lf 1062960572666560532))) (node (node (node (lf 42333143965709) (lf 103358791188540) (lf 42333143965709) (lf 42333143965709)) (lf 1495245658989821964) (lf 3162443) (lf 8043645209526441345082)) (node (lf 85837127663781805736280084) (lf 1990819) (lf 95668450738200) (lf 115455096930340)) (node (lf 16040452263) (lf 13724936103172250566740) (lf 119859854393428) (lf 765688907030675468)) (node (lf 8389107771) (lf 3178761) (lf 981886979388424216) (lf 846777889042399268)))) (node (node (node (node (lf 1335431) (lf 111056849027108) (lf 1335431) (lf 1335431)) (lf 516151) (lf 3522847) (lf 7516880920)) (node (lf 3422724115) (lf 64327672045589) (lf 3514795) (lf 119852807864396)) (node (lf 104463940632718) (lf 16040960235) (lf 837765199141748782) (lf 15838470236)) (node (lf 103366442500244) (lf 16980599027) (lf 5234688016) (lf 945832893065232396))) (node (node (node (lf 2483200005) (lf 6936804527508742930474) (lf 2483200005) (lf 2483200005)) (lf 680003) (lf 3506479) (lf 85767142080540)) (node (lf 10182981046450943836164) (lf 51133398229021) (lf 3252619) (lf 8053981268)) (node (lf 12282355879) (lf 7584211051) (lf 105564055633984) (lf 15837986824)) (node (lf 1515577) (lf 139105067180221) (lf 5235114000) (lf 129752304484372))) (node (node (node (lf 9597722763) (lf 945853783786160178) (lf 9597722763) (lf 9597722763)) (lf 99740291233316286277107722) (lf 3506497) (lf 864791189114060854)) (node (lf 6107144219) (lf 106994141370981130044981282) (lf 3408255) (lf 909804096918732812)) (node (lf 2885984269) (lf 16577880275) (lf 119857706909772) (lf 846753699786424332)) (node (lf 138001394393259) (lf 137455464202430) (lf 95663149137944) (lf 1098959680724238356))) (node (node (node (lf 9463480452) (lf 129754989396028) (lf 9463480452) (lf 9463480452)) (lf 1728595) (lf 3490127) (lf 981886981401952314)) (node (lf 103914386186381) (lf 7047258181) (lf 5234778136) (lf 134148203995172)) (node (lf 1581231) (lf 2023543) (lf 138551552344148) (lf 1062942979943383052)) (node (lf 68723839311901) (lf 3408145) (lf 105558217064472) (lf 101161244229668))))) (node (node (node (node (node (lf 155653) (lf 103360267517988) (lf 155653) (lf 155653)) (lf 139101174472891) (lf 3195157) (lf 105561169854488)) (node (node (lf 1140973575) (lf 134148203970628) (lf 1140973575) (lf 1140973575)) (lf 119860928987282) (lf 3473751) (lf 105560633081920)) (node (lf 270363) (lf 16443613413) (lf 878307490923020316) (lf 6980100164)) (node (lf 11289920815357025861650) (lf 16577781943) (lf 119859854639194) (lf 7453313345080875483148))) (node (node (node (lf 1335443) (lf 134148203970596) (lf 1335443) (lf 1335443)) (lf 1564847) (lf 3326245) (lf 138546787581976)) (node (lf 12013707411) (lf 104576584825608357357961242) (lf 3285391) (lf 119852807929932)) (node (lf 4362346521) (lf 16040943787) (lf 981891932828155950) (lf 76968229961736)) (node (lf 65424633159703) (lf 16846250203) (lf 138546786795536) (lf 7748542315054057996300))) (node (node (node (lf 4764803079) (lf 9002839863767970807850) (lf 4764803079) (lf 4764803079)) (lf 11953940561512599404548) (lf 3506487) (lf 1134992876326453276)) (node (lf 1237015) (lf 68725718491165) (lf 3187075) (lf 6375915528)) (node (lf 8486322024707295297670) (lf 16040943791) (lf 981891934036115520) (lf 129754720567304)) (node (lf 1405189058732695576) (lf 139104597409980) (lf 8053751824) (lf 846758098370002964))) (node (node (node (lf 13624270987) (lf 129754720665656) (lf 13624270987) (lf 13624270987)) (lf 1053962173196812426) (lf 3227973) (lf 981884780365316150)) (node (lf 14698127515) (lf 1876131) (lf 107215269134352) (lf 81370236370964)) (node (lf 164930770993164) (lf 9224480056519836713138) (lf 13087211596) (lf 76972793561100)) (node (lf 9224227824150620029082) (lf 8658034753) (lf 100060658843672) (lf 828755793682972708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 111055641018404) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12953559197) (lf 3490073) (lf 8053686296)) (node (node (lf 11745222795) (lf 15838543942) (lf 11745222795) (lf 11745222795)) (lf 64327672045651) (lf 3391835) (lf 105558888267840)) (node (lf 778267) (lf 6912794663) (lf 89620667334684) (lf 6980100166)) (node (lf 12685090995) (lf 13872528070710259417144) (lf 138551552344184) (lf 9002839847275296391180))) (node (node (node (lf 872488965) (lf 6936741474914936373286) (lf 872488965) (lf 872488965)) (lf 11806492703664705601568) (lf 3162411) (lf 837755297698627612)) (node (lf 12013756563) (lf 137453652033690) (lf 3482023) (lf 5772050510)) (node (lf 352291) (lf 138554371817700) (lf 100066497495094) (lf 76970377445384)) (node (lf 135801968418983) (lf 14020102025499227619420) (lf 85769960259600) (lf 129751768072204))) (node (node (node (lf 13745036271623) (lf 129753781141546) (lf 13745036271623) (lf 13745036271623)) (lf 12027664488512300269574) (lf 3506491) (lf 85769423847452)) (node (lf 12282159239) (lf 778327) (lf 3416479) (lf 134148203995144)) (node (lf 3959808043) (lf 202318730371182) (lf 1135012670153392192) (lf 134156257230856)) (node (lf 1581241) (lf 1007711) (lf 85767141687320) (lf 81370035027988))) (node (node (node (lf 1155085) (lf 9002956965054864048184) (lf 1155085) (lf 1155085)) (lf 51132458639373) (lf 3162439) (lf 100063611879478)) (node (lf 1286173) (lf 1925315) (lf 119859854393360) (lf 129752304967700)) (node (lf 11745452199) (lf 112434676557187077582389332) (lf 10939662414) (lf 6936723446222775697420)) (node (lf 4362575931) (lf 3219847) (lf 864793387331960856) (lf 129753780928548)))) (node (node (node (node (lf 1335429) (lf 15838248996) (lf 1335429) (lf 1335429)) (lf 1135012671898730652) (lf 3359007) (lf 7516831768)) (node (node (lf 1224996691971784716) (lf 129756465692754) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 64327135158293) (lf 3277149) (lf 105561170018368)) (node (lf 1269903) (lf 1621357445551800420) (lf 1134996726765027356) (lf 129755928846410)) (node (lf 16443220153) (lf 8389615707) (lf 102258473893904) (lf 846753702739410956))) (node (node (node (lf 1409392645) (lf 129753513000998) (lf 1409392645) (lf 1409392645)) (lf 565315) (lf 3457325) (lf 8043645193033766928412)) (node (lf 10182728842672787832836) (lf 68725718605909) (lf 3195253) (lf 138546787303502)) (node (lf 1315106069256880132) (lf 138554371817700) (lf 107214866579514) (lf 93461307228168)) (node (lf 9076653869361651925142) (lf 14020088513050675216444) (lf 105558217064464) (lf 828743699055018004))) (node (node (node (lf 1188963496839159812) (lf 129753781338154) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1663051) (lf 3408193) (lf 95663149400110)) (node (lf 10330428900450345598996) (lf 876647) (lf 3539325) (lf 828739303625916428)) (node (lf 1053937981793255562) (lf 16577896691) (lf 13086916684) (lf 1062930885315297292)) (node (lf 94905178124558541550600218) (lf 2056383) (lf 1134992876326060056) (lf 945837291782946836))) (node (node (node (lf 5167521805) (lf 909830483788464188) (lf 5167521805) (lf 5167521805)) (lf 61028197556295) (lf 3457357) (lf 102260219150394)) (node (lf 85837127663781805736280076) (lf 8929278100447367282850) (lf 107215269134360) (lf 6376095780)) (node (lf 16040452239) (lf 16980549875) (lf 7516880931) (lf 7748398199865981878284)) (node (lf 68723570860061) (lf 3211529) (lf 102262098051096) (lf 101159633616932)))) (node (node (node (node (lf 1597575) (lf 129755928674340) (lf 1597575) (lf 1597575)) (lf 516143) (lf 3178789) (lf 8053751832)) (node (lf 5570207763) (lf 64327135043605) (lf 3162467) (lf 119852807913548)) (node (lf 2214830105) (lf 16846266603) (lf 107214061273134) (lf 134148203970623)) (node (lf 134153036562610) (lf 16980599019) (lf 5637341200) (lf 76971988516876))) (node (node (node (lf 4630683653) (lf 828755794488393770) (lf 4630683653) (lf 4630683653)) (lf 1663171) (lf 3522863) (lf 85767544733724)) (node (lf 10182981046451145187332) (lf 68725718605853) (lf 3424633) (lf 138546787516500)) (node (lf 11745419399) (lf 7584211023) (lf 107215269232704) (lf 129753512460296)) (node (lf 35737953558553) (lf 139104664527037) (lf 5637767184) (lf 1062940781456965652))) (node (node (node (lf 10403029131) (lf 846777891995222072) (lf 10403029131) (lf 10403029131)) (lf 99740291233317385788735498) (lf 3522881) (lf 864791189248278582)) (node (lf 6107389979) (lf 1892581) (lf 3506559) (lf 945832893937762316)) (node (lf 4093992973) (lf 16577880243) (lf 119859854393420) (lf 76970377641996)) (node (lf 138001260109995) (lf 8658067577) (lf 981880382318559256) (lf 765703198936973348))) (node (node (node (lf 10470137994) (lf 129755928674372) (lf 10470137994) (lf 10470137994)) (lf 50033618231379) (lf 3539279) (lf 105558351380544)) (node (lf 103914386137229) (lf 7047258149) (lf 5235040280) (lf 101161445654584)) (node (lf 1573038) (lf 8121147479) (lf 13087211606) (lf 9002776796880513089548)) (node (lf 8389107741) (lf 3440913) (lf 105558351282200) (lf 101162049536036))))) (node (node (node (node (node (lf 286725) (lf 103361072824356) (lf 286725) (lf 286725)) (lf 12685107357) (lf 3277077) (lf 1135012667535654936)) (node (node (lf 3154255887) (lf 15838543940) (lf 3154255887) (lf 3154255887)) (lf 133055068520594) (lf 3490135) (lf 105561169952832)) (node (lf 270351) (lf 16376496357) (lf 89620667269148) (lf 15838470212)) (node (lf 12550856883) (lf 135805928259766) (lf 1135026965952036954) (lf 7748461250260765179916))) (node (node (node (lf 1597587) (lf 15838543908) (lf 1597587) (lf 1597587)) (lf 1581121) (lf 3162407) (lf 783712102170083356)) (node (lf 14161191059) (lf 104576584825608357357895706) (lf 3375473) (lf 119854821228620)) (node (lf 4362346513) (lf 16846250187) (lf 95668451278894) (lf 765688905285599240)) (node (lf 93696104730989123407855638) (lf 16846119099) (lf 864776894657298448) (lf 1062960572129689612))) (node (node (node (lf 4765048839) (lf 846770194608521258) (lf 4765048839) (lf 4765048839)) (lf 11953940565910645915652) (lf 3211577) (lf 85767544750108)) (node (lf 3691192343) (lf 12839492372788973043788) (lf 3219847) (lf 6376095752)) (node (lf 1515687) (lf 16040911023) (lf 105564055928896) (lf 129754989035528)) (node (lf 12953526455) (lf 1056891) (lf 819740897712504856) (lf 846758099980615700))) (node (node (node (lf 11476885643) (lf 1098979471933341752) (lf 11476885643) (lf 11476885643)) (lf 51132458688581) (lf 3260741) (lf 100063611813942)) (node (lf 14698111123) (lf 1925351) (lf 10939367440) (lf 909808494965243924)) (node (lf 1433647) (lf 2007157) (lf 138551552344140) (lf 129751767613452)) (node (lf 9224227824150619963546) (lf 8657969217) (lf 100060793061400) (lf 93463052107812)))) (node (node (node (node (lf 1106053) (lf 115454224400420) (lf 1106053) (lf 1106053)) (lf 16980123837) (lf 3473693) (lf 138546787221528)) (node (node (lf 11745222791) (lf 945866978596896842) (lf 11745222791) (lf 11745222791)) (lf 51132995624981) (lf 3490139) (lf 105561169969216)) (node (lf 516111) (lf 16040911015) (lf 107212853379100) (lf 15838470214)) (node (lf 16443220147) (lf 2056315) (lf 85763786211344) (lf 846753700323491852))) (node (node (node (lf 1409359877) (lf 1062952877293010982) (lf 1409359877) (lf 1409359877)) (lf 11806492703664705568800) (lf 3195179) (lf 864776895462899740)) (node (lf 14161240211) (lf 137453651968154) (lf 3506545) (lf 119852807913550)) (node (lf 1368227) (lf 138554371817700) (lf 100066497790006) (lf 129751767416840)) (node (lf 135801968320663) (lf 14020102025499227619388) (lf 95663149137936) (lf 1098955282677727244))) (node (node (node (lf 13745036271621) (lf 129753781157930) (lf 13745036271621) (lf 13745036271621)) (lf 12027736546106338197510) (lf 3178813) (lf 85769960718364)) (node (lf 100065692762246) (lf 778319) (lf 3441021) (lf 666609717040283660)) (node (lf 90068884532267569981440010) (lf 202318730371176) (lf 10939383884) (lf 666609713080860684)) (node (lf 1531963) (lf 115457138689183988937637950) (lf 85767544340504) (lf 129752304746516))) (node (node (node (lf 1140957195) (lf 129754720862264) (lf 1140957195) (lf 1140957195)) (lf 1495237412451287052) (lf 3293511) (lf 1135007169977974838)) (node (lf 51129237020685) (lf 1925283) (lf 10939662352) (lf 6375915556)) (node (lf 11745452175) (lf 13724918087124272316500) (lf 13087211598) (lf 1062940780920094732)) (node (lf 35738222026781) (lf 3252619) (lf 102259682131992) (lf 1098971775351734308)))) (node (node (node (node (lf 1597573) (lf 134148203773988) (lf 1597573) (lf 1597573)) (lf 532543) (lf 3408159) (lf 8053702680)) (node (node (lf 1224996691971768328) (lf 1098993765584699474) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 64327672045637) (lf 3342685) (lf 1135012667536113728)) (node (lf 1564827) (lf 1621361843598311524) (lf 1135014318951071772) (lf 115455701016658)) (node (lf 16443187349) (lf 8389615675) (lf 105557411430416) (lf 1062952875548180492))) (node (node (node (lf 2483134469) (lf 1099008062591500326) (lf 2483134469) (lf 2483134469)) (lf 581699) (lf 3359023) (lf 864776897878818844)) (node (lf 10182981046451145187346) (lf 51133398294557) (lf 3277173) (lf 7516897364)) (node (lf 1368103) (lf 16913375460) (lf 102265521045562) (lf 101158828146696)) (node (lf 9076653869361651826838) (lf 14020102025498824769596) (lf 105558753935376) (lf 846758097832935444))) (node (node (node (lf 5033271307) (lf 129753781436458) (lf 5033271307) (lf 5033271307)) (lf 50033081294923) (lf 3440961) (lf 95665028497454)) (node (lf 1269787) (lf 942183) (lf 3359103) (lf 76972189843468)) (node (lf 1053944578863022218) (lf 16846332147) (lf 10939449420) (lf 747674506507878412)) (node (lf 103916399648939) (lf 2023663) (lf 95662612267032) (lf 9002956945263654748180))) (node (node (node (lf 5167620109) (lf 129754989101116) (lf 5167620109) (lf 5167620109)) (lf 12322920488879339945998) (lf 3490125) (lf 102262635069498)) (node (lf 86322065875085) (lf 1876069) (lf 10939367448) (lf 6980100132)) (node (lf 96218744414351) (lf 16980549861) (lf 7516880963) (lf 765688908641288204)) (node (lf 4362575901) (lf 3293449) (lf 102262634922008) (lf 909828284765110308)))) (node (node (node (node (lf 1204363) (lf 115454895603748) (lf 1204363) (lf 1204363)) (lf 1581247) (lf 3195173) (lf 119854284357656)) (node (lf 5570453523) (lf 12618104422856248672278) (lf 3195235) (lf 7516880972)) (node (lf 2214830097) (lf 15906726091) (lf 95668451000366) (lf 15838543967)) (node (lf 134152768077972) (lf 16980599003) (lf 5771558928) (lf 129751767875596))) (node (node (node (lf 4630814725) (lf 828755796099006506) (lf 4630814725) (lf 4630814725)) (lf 1728707) (lf 3195187) (lf 85767678951452)) (node (lf 10537312403) (lf 68725718556749) (lf 3449251) (lf 76972189384712)) (node (lf 15503581351) (lf 7584210991) (lf 105564055650368) (lf 828755793682972680)) (node (lf 66524816023607) (lf 139105000128748) (lf 8053686288) (lf 6789167512429386874900))) (node (node (node (lf 11476770955) (lf 1062952878500970552) (lf 11476770955) (lf 11476770955)) (lf 128657491845314) (lf 3547567) (lf 864791189650931766)) (node (lf 10537361555) (lf 1925349) (lf 3539327) (lf 76972190040076)) (node (lf 4093943821) (lf 16846315731) (lf 10939662412) (lf 909804095509135372)) (node (lf 138001260109979) (lf 8658067569) (lf 95665565057048) (lf 846767993437601828))) (node (node (node (lf 85771370446980) (lf 115454895603780) (lf 85771370446980) (lf 85771370446980)) (lf 102158438020456222141603906) (lf 3162451) (lf 105558754033728)) (node (lf 103364630364308) (lf 7852564549) (lf 119859854393368) (lf 101161445670968)) (node (lf 1466419) (lf 8121147447) (lf 138551552344150) (lf 6789203536828359393292)) (node (lf 11658900736126696767516) (lf 3457297) (lf 105558753935384) (lf 129754720567332))))))
set_option maxRecDepth 524288 in
private def p12310 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10e2262c0d9072e131407a48bb88260ec245cc3d5078522de205845702d109fe13f8236916b08b4459c0f51163104422d48af89ae091a070c08904a1037e06f80e1005122b6072810091570d6423948a9894e0d320f3c0e303cd229e1e883c2914b0f840fc84dc91470e841e1489d868609da1aec35d07b522161a1814e90ff0c5c21f841e90170e7c1e14803810e0cfc12844b183f612c23f8c08701291f861eb81788f7303641cb81d48f4f0f8411683b309bf12dc22a44dd824e01d426344db829a075226cc0710999135e212846a899b021c0a68095080e0db41fc42a78732095c15344cb823e01c4043833f07be0942158c3a70561131e1168403012913161d984138826135225fc0dd073207521f6c0f507da025225dc0dd054d0b5616a80f489630f8411644ad81ca0aba24dc33d04ed0fc61ca82a687930e5c11b833f029a129c1b6844907e2053a087c3970766043c264836d029d0d3e05980f286970d3c1e4834a891f048422fc3e70459103e1d983cb0699100e200845a87eb1174258416580ee05921f8c10b03a90fb6199840e86e70fc423342a5872a0a9213fc3f507650976088849c84a302541a684030961071617f81c480f3010403c423787be0fba048c11f012105ae10e816a846b085c1f6422f846a0dca09ac237113904a6094813482d3085c117414f843a05a2096c12d029d08e611c825c849708dc12541a9846e094209cc21b035104ae09581388457085c1154229842e08a2122c2350489092611a8248849b08dc126424f846e093a129c23704a508ee11d827e854f0b2c1534277859e09da20ac45f0829117622f845c887b117c21e440388be100a088c49b0221104624d841088ef126c23b447b893611ea228c49b091d100624d8400881b126c206442588a21092255c4ad095510d62568434890712fc24144b7899a132a246c4cd0919112e266844a88671334219441b89b2106a1f5c4d907d5122e26c848a8893136422444a5894a12da24ac4a50929124e25d84928833131420c447f898a11fa1e7c4df079d127e26d83ce893b13741e7441b89ae0f3a16dc49f05b5106624e82da822310640884415883604421f5c415022100361f5800c83a708640e941d584320752152c2cb05490a7e166829e85430b341504279859e09e212cc23904b1096e11c825a850308ec14044b3844212ca234c22108d10a2611f828885b308f416c4179844a05e20a8c13102a10556098815482a704c40a94261847a098212fc23d04bd06ce11181b2836f088c0db41b9844606e2141c23f050507a611081e883c708840f141e1844207820a2c12f0289055e098815682ef018c0bb4285847e0a120d8c223036106d611181b4831704cc0c54263847a098a132c23d04c9102e25f840a882f105c08844c1807a091a243c49b090d110e25f84428973091c21684b881d303a4003439b82660e841cd818a811f023c0468028848f08d412344bd873e0f02058c23f016112d614a887e8827117c20944b38742078a251c4bf097912663ed88850526225a1b1c3d1077d0a1e11a803d0172109c12340b186c602c414341e58442079223cc11301fd0a26053828886230c4418783da88e708fc053828688d30e840f2444f847e0a1a1fbc49907ed10de451843682d7021c0b541e784420e840f3444781c60402220c2fb062d0d161a3834505e9090e11a824288631eb43d382670f3d10be1358269110510b624c8468884f11ac204c451081108ce10f8232880f0cfc10e808702d10fd626584cd09510fbe19f834c87db0f8411541a78436069a1f4c1d108c50dce019824486db136421b42f7914611e2040c39d07360bd203ec07d0022020216cc06104c50b56085809485a701040018028826b0bf409a41ff80a2076620f81d1898e0fd20e2c129083a04d20c2c129026903de236846080f301e407b811a8307076408d40a381f6046a050c473098a1182027c473098a1072016c421094a101a015c40d09361302003c39f0559000e05180a102350006044804f010e10bc0168033006200bc0158007000a000c3dc8815010201ec16f80fd003e008c02f80610752200c40887e7101a0c6440981c5084e00040c881470fe21fd40e882d505b2053c1f6842d0862128c1f483ef089e11040ff818503060b4c0df8316800300cc01880010fc10716019803105c20bdc182881709661f841b681c5028e1fd21b6c28d050e203a0e2c389000e000c1b9836d096a0fa41f6842d088e053c0f681c4896700cc01880018002202a213c2df06620c741e040098966109a000c009000e00041868139049e11be215849908dd228e26c84a691431314239446d87d211b244fc46d096713142504475895a11d2240c4c5085910be076842f005b00b401880330eb90db625084b306d90fc61f88480913b0c24127443f87da128a1b6c31705ae0db2214c4c7085110be015808087ff0f8c1c542d9887e10bc00380050006061416c814e866f131421342d585ae0b540038005000606140a78441097610c2199c4ad07fd0b7e19b82df0665033606680cb0051043e087810b072e07541d9844909b21322116c21704590246038809082ef04bc0bb81509137044c080486d822a04023a7c297051621b2391c27d0ab100d601a8723005a00c43a74723806a1cc401b8722806b00bc01a803b0e49) (ReplayFast.packedGroup 6 0x1f3e00a802100f50d7e3ec87cf04ce1f4a1adc35f06b60f6a205c28d101d0d5e148881e86ab0d5c1aa83da871b0e5415a83ac8717049c116c1f9045902fe05f80c1011d0a561be838c82d303241be83e502d2115c205848309462404469829507150a8606482a0912f04bc0bc47e18fc206e242dc1270459212e15a827d112d212625183fc900f235404a47e981c6081c07f445f82f205f221dc33d0fdd074e04488d681eb047c0fe807101e9069e22b8453088611240e981a6820b083c46740bd83da05341f3833f017a053c083810b119902f621c836d0896114c0ea810508bd02de045889d08f610ea002c0bd000a02da13bc10b04ed027604e809b10b51e56181884a8b4f048c2d34189870606223bec1c112051dd61cf84ac8ed30c8c16c447d859e11f233dc19b077a067a249c8270cf61ec2232c8070f2a056c42442c7858e124c23247618ee61dd43f4815d0ec20a443b4477582be05643ba82910ef9088e181803f04451f9e33f81f70c791f763ab815d0fb91dce3f3815902be1dca43ec12107eb0fd42e341ff85fa01140ff40d58166035242bc7ff0f16056c42147ef88be0fd61fa85b28fcf1f9c0ae875c8ed7057c0ac876a8e4f056439347e98fde1f9c14887e881d303a4472473582ba1cd2414c2ff10510a1e04e8293050d212e17d8826903b0bf418188868c570d441b841ef83de18aa3e6c1bf0bcd19ee0ad88568cdf1cbc478873a8087010c0ffc03103fe061202ac22f0066015232ec045008620ca315c0d9115d10c60e0865c8283050421842858f2e212c0ad880883e307c433840ab81560a120a0c1c3028117963ea82910f99171e1f381688b7306fc0e185e4891b0fd422f4143839212340a145b387ce0d32079c39701b203cc1d944318c5606f42e9442f8c4a06f433741d38212074a057c431015e10bc136887c869f0b0c1a745b186fa09722d3c125023a169a18cc5b30632070c0e085b08b6716e42d181bd0b6505062e481bf0b8d033600d8019001e0504066804a80bb036c06c867a80b7017402d811a893f019c08d4413803e030a015c1c100550a9e1f281c3054d0c961928152854f07dc05982b701a900ae1ee811d01660dac015422b859e0a9c1cc841281ab0474115845708b6102c20880d48057031c1bf802a891b04bc09981b281ab207406a4413891a127a03fc017004601fa0c4c1c9027606240d940f3882603ca20bc44b082d24161ee836b120900ae015838a922f1004226491584fa0a7a489c25704e1240e0638902801b074400640e7855e0aa4073844e85430df4150491186121112487c03f0491243600180ce920b0afc1db48f3815a046a411c30d085310a40c24037806200dc397430d861a23ca11ac12103f608d207ac0db01ea231a40ec10901e510b626483ae87d303ac0f44315903a2054133882280ab0fa402a4009861623ac0048314862f10b448240518066010c475831700a10f260f983c892170bec26041b5807206d2153c0dd054d241e1818906891f07dc247472d807e1cb2484c20d119d12c609084b0920f00fc122490585f608ba470c2fb11c1240e1bf81a69203049406a48ff8242049c092858e91fb0f7c1a6427981120cf413c428180be055a0ecc3d3077d00ee01d8280805b0bf4016800b03b123ee01d8184880b07442024317866e0fca095c043062e0024095469d8516099c34e48f98c9e01c42e248858642055a23ec47d04ed093e2358425007204a20dbc2a3013d011e023830d049d06d61368248828706d40db818902860bd2045c08b110908a61f38228814f029c14240e18246038247bc31f04bd23d6055844e91e7011c09548f182b61d0a477c39f05511a76151869c91db0c84198426586560992475c30b008604aa474c309008a093a473c309062d111e10584468e5b00dc018872c91b70dcc12444298852107a45ac30311c10fae25883eb08a522be09088b486a70c0c457428191b602ea04fc09f06a60a02472c31f04c5238e182831f0669130e1f2838b098611740b448af807e22ba470c03f0309237e00c807a8027007c009807a8cbf07040e1865e89af0c2418a435986b2113a111c18509ae0912110c221044608940a2c153028a054246ec30511ba0de2173c14703350b7616e82e706610296052818a805700ac06a48dd85d60cd2458c04500a5076601d80d303b122be457818490ff00c4094460d8c1a164e33381bd03821a1a222c2fd10fe04a218cc593037e165a016c03b01a600b20a2c2e70032051212dc8b101e5092e184824a80b3016418c825a881b111420680d481730d641bc402d817200b409441a9861201140d448db805a061210fc225043e05f246cc219072e106a46bc3e7098f049c263488f84fa095c159888e86bb0d841ae489d811622720ecc05303b2061246ac40302d11ee60fe814d0f71234e064837d053d234631285f7098b07d42624891867a0d32169c05f02620b4a09cc1c1018e0dfc09c40af886210bc44840ab815e02ac08d48cf839a08ca25fc14d097d23360ea822d08961152465c32102a9079e10581e6917b0e6445e48c980e6200a454c41b11510b5608f840108220b52463c3950765032e06581b0821f053408748c5847e08f415548bd829a101c45e81d49187053420348c187be22fe08f807104a111f620a847c81eb104c07a48bd8896)) (q (ReplayFast.packedGroup 6 0x3d615e80f484a301cc16a421b80e2131a0fac2b9067a09da0f4c46f0619005e00b83a281bf005c06f40bf802e02fa0a1c0170285033600b80cc83c7005c16941e1802e0d12040c0170101071600b82f48373137c11e41b7851606da050c269014106ce17f849e834b0c0c407408f802e059c00a808e81e707d4079416b807e07120a0c2270281037606e88bc826701d4128413192120462097c8cf023300540b3817c8223114c1b6845b043a021c093816b034a0442089c3e110b612c4270402b856a1432014c3e10715006e09385c6802b006c00a4021824e10ea00dc2ef05ca0cc43e7802104c602ba00ac4e7005600542af801b07c6158a00dc5070a9e0cf404488be802b157c2738133004a006c01082ef025e04c400a82630a9e0b3c19e80890366155c08c879f0fc20f4c0628113095a07a4014855b0a66048c2b18219073203741f185b0823304cc0978557004a006c0108131002a045408c81b906f60f4425681e90ac600a42ad853307c6032409182190732037412e41b389ce04bc098852d036605e427380250036008400a85530aae158c01481c1024605a429d820d0f9e21b20d9c52d0a9e022416782ef0042098c1128025003600541e98175095a154c014855b0aae033c0648123070209f408d829f01ae086c244402b82fa00ac0d9851909e614a40e082a302660b9417781cd033609d4197885e805714a40d9851909e6083c106852b005614020d9c1cb026604bc29181b306f608cc0f0820f0a55078629482a303c6078428d839707ba149c15282cd03c2146c10c84c908360cf428f42a587be0eba151c1cd03d604cc0ce819b074a09d627a837283c70d9c09981e30a56083c0e6819c83c714a41b5852083c304cc09881b10a0208040f081e309e604bc08983d10372146411f852b0a5200ae0158520845703ac115423f826604c410484b2847b0edc1e383b4845704cc09883a703d1030e17f824680ff0f4c1e04027842e036c1f54023840608ca00ec20502f9005e00b847b0aaa1c8c11e4017845611ec03f8023002e14d400e850900f6111a00ec47b0aaa08f415b80ed004e00740118017047e00a406180b30fa908ae23d8567047a0c74196836b07ba127416782f105c60de423d82b5072a0e34115888b0e3a132413a84ed0835095e1c9839105b508f623d807f047a08fc29a82b10ab9042613e829f02120a92115c23d1125041e06d82bb03ee041a03fc3b104560a8c03f832d07ba143c3ca857305720e5c12b84bb091613240f988c684af143c3ca857304ae15a2151c3b104560afc196836b05e20b8c151837905da0cd444c43b1865a08ac17882e305460de411f83b10f2a15542ae836b109615621d8c07f0a1108ae03f82a30a2e15ec3ca856709720a8c03f85170f2a161c19685710ace0fc42c5821907c608aa03fc2a307620e5c03f856687630a8c1d883f5058a0b042bd43f58ace0b0c2aa43b185460cb403f85670aaa0f740fa836b0762132426a844908ba12c424d87b90a3901fe076807f05472074151400d801a014a151c47b07ea0e6410c832d0aaa0b2c013801d0046005c2b082a3090e00a444e8558893b154423dc2e300460bb400b823d066211ea06ac3e503860352151c3e305461274276c37d0ab108ae19e822a87eb073c01182ed0a0a055c276814d0a4a0fd424d44ed847a08fc426885110a61a7442a43f58b060cb42b584ff09da0cf409181c307e915263b587dc8a8b1e743d582910f5d150644f88e6865b15e417882e30ade15942be85410b0a20741bc832c8a8308f411f888e865b15942bc823f0b1a0cb415f889511060a4444c447b80f602ba1f8c37d0afd06c610181b084ef11ec228825704ee0fc203fc2e305da08f419a807f015d096e12d885a8a7b2004422815b0f1907961c383da836f00fc181826711b606da0d8c0e303c1061e0c381b303620f440f242a3867a154202cc2a300b1141617182ed0661043e0f9810e89eb0844119449b82f6126a272c72b0e4e1c9224dc53d0a82152419e84e50a9613d424d84af0699126e044840108f6025424d807304ae151428244f5824613d22a2c7950a89152e1f1854a903b08f411f88ee8f2b039446244b9857e0acc2c3431d89720b8c176823d063a155225cc023002e01ea18ec331015d0c6e18d831d07b5023640e8795102901a6112808d00d2046a1b8c4b906e117fe01e8244865705442ff428186420a020aac8e908de23aa035c06b0656055227cc08900e20252201c403012513de08f88c8893f0a5c0da441586ba062a083c077115d025e31282c50ba5024e0498107012d086e10d80c70829079608981e482a318742ce861b1212173c1f18071023e200c0bd85da80c70544031849e89b3047c26c402989f213dc014489d84fa234a44bc125116d20a6486811a8ef71d9c0ac877a901f0bec414432d85da0b8c196479f8262225a315c84d102a056c3cf446981ca03fa209c20508d1071e0e38232869f07ec1a743a585ca0bcc1bc434f858622ec1a742b181d60ac21d1c3a3074a0bd21d5c301051a0eac315423b85fe08ea1b9c015004a030a11cc0110825028601c805701420912027c04f04710966030804100f5015e16782cb00ad08ee148824706e60b2c16683510475092e16782cd0495015e02b8258849b0114126426580d609923e9c2130789) (q (ReplayFast.packedGroup 6 0xeb20d0c273076611d426840bf817e09820bcc301006105a60e1816882eb0f841164111823e0fb206fc12505e5005e00b82e108e502fe0e18430817b1cd439c40ad827e05e2052c74f10cd012e02582e2804f233c013404b82be0a6a013c04b015a05f40b3807d05be069425e88f70752031411c828902220f041d080a5110a051c013827f0e5a09fc0c2841d066e02f43b080df061a088c439402780fa0a9401384e50fce1dcc01980de80970b7c05680c502220f040ba83d5018200740be8147017e012c00781de82eb0444052814902fa05b40f341118392050a056c1a3039207340be82250342069416f84bd018a0a0c1d488f700fe0f0409883a1015a04441cd80ff002600d415280df0316009a0a1c149027704ec0be410182ea05f206fc221030a108425280df0202057c16c410185ee009a06fc2e505b5012e436889b00960402066c86d0202033406f40a7838a050a00bc0a701ca005a0d2c2f5034a205c17c8812851f0a3c02941df8182077a034c8e5003201a2174c033007a1cc200bc473014e0ba400b43178d5e170434880210d71019603288e485ef0bdc13387a507561ea2054c0a9082903a607488f685ab0a0c22782d501cd0c4633f887d0d3d0bf632686330b56008432342f78f1e1e841d5879a85eb069418082fd111109fe17a827f0816205a17ac82506ae204216cc26b04da21d2155c0e5055509fe14b828b104107c6039809283bb0c9c16c405b80fa030402d41118652077408884148317062c0f8862e83d309fc0f485c884ff07dc13f41bd8cda06f434a41e983f21752023c1e9008d0ac60388141828218a42e481c10c7107ce432878b04da21ba0bbc1770c0e07cc2f640a5833a02940d142a5854a01dc03a85aa854b18f403885bc83db0cf423e41db91d601442158075062d05de0fc81ed0bf1051615887fe80c7076c0a2832502ee0f6c0d78062853705743f2428f880a001213cc89105ee09e213ec15f0f6107660ec827c84bf01dc0b140a9815223ca098c2a502620a6c147411b84be0c8c08d42c387961e9a079c11d01660b0c07942b5860a0c6c198422184420ad4408826b0eb90ad613382690ec508863af880d04da206a024c221009100c60188184843707dc10d40b7856a02da0b4c12502d102b61b080ac84b7047c12d42f387c20d3a154c6870d120dac33f428f851e0aa444042f1838606fc2f542a589320a9425a813085df0f4c1e142ed843e0c42175c15b0e810b960af81590eed077e06f8828831707b40fb862c815b077c056818a85c71e043f9815b10750b6e423879302b62012013c78f0f321e44013875a85ab007c47242d3907a1e0c0ad87f4857b1cec15e8742850b0a143bd815d02be1fb215ec1590e8d0ac6421815910bd012e02580de84570d541ae81a0830718340c185b90bf5060e11585928273031c206813881b7036c33940638306018a0edc32903b503e61d383e88033006407c41db83b6054a157c35b089d0ab614c829d10490aa614c8130854b04c414e849883c7078c34b402b871200aa115c22b0382196a0e2c3850706071208dc32707b503e600f80ce8007000c07c811a85470d4c3ce429f87760f6a13fc1fd0c0d09f6189808083c719840e0860680f30c6c0e2404980be01e402481e28237033c08d4277853a0d4a13ac42510fd016e02d807a84c71d9c17e87b084c31a3c0de866884bb0c0447d423f90321e8c0ad884e802f005c157423d8eb21fec07787b4845706f40e18666838f08040e3420b86d60b0c11e41d58606243a047c08f02f101ae0b6806a82af0bfc260405984ce0162098c13102ae1f5c14b87ca82af0a2c14687d0826317943ed411984c6098419382ac804f0d44013411380621112088c01f02ad042601e80bb084e090a06ec41709b5031617582e10661003e00788de817b1524416876d02b61f7a05bc4d308a2133c2418108811720ac3d9815b10b100ae2a081a8804f0c0c01f829106e10096118817c803b04640128027003a04bc106851507be04bc0f58015079208dc28184a9045612dc288802b118d009600a808b004e007409781eb05e6009408c8211040a142c28180dd029a144405b839f04aa113c154408b803a009c097801509c213a404584f10422082c06284e3029a02f405b838f0732095425684ea811704640978015040609d200ec027003a044427484e301b2005419f812f03d60534045843906da112c25381d5078e0d32088c01d004e047c088807104b90446013801d0222047c00a808700e202541fc836d080e044c0a685308227083c0974111802a021c09781eb07ce086a00ec0270222007400a8087025e07ac03888d7047e08042a6401d825e00540b3801d09e10446115802702220054265802682230f7c09781eb002a13ac1ca82bd04fd031609781eb002a14fc2a6820b0a62053405b808b04aa10e43ba844b097e150a013c1310ada09dc2c484ef0a26047c00a8343059e04bc0f580270b0208ac29b839701b201c426d89170fe1009e2778513023e0054043812f03d6087417282ef01b60e5415e827d0a8e0f84089802708a6031420d837b0222050c297427d825e07ac00a82010a6e01c426d82d5089909de27781310a26047c2b6812f002a059c03887f107f20db4045814d003a14da13ac3c909c5097600a87f1099a100429c84af046d) (ReplayFast.packedGroup 6 0x27205cc8570ee21e0c05c878d0f120a5c1a9875881731d64182822d0f0a1e243c181590f020ef40c780b90efe06dc3c3413f88ca04fc0ac815f0ef1045643d810d84fa209a07bc3890471037e04486b081bb00fc17440c38eaa1eec0ad87c0818318942ef83c90bed02ee06087510f6a02ec3e140c1822e1f0a05dc15b00ce1efa01cc039006600fc39240a18192245204ec09d0c5e172c321863f02d218f204ec5a90c820734321863f06fa0f8c119817b0402189c316833f010e05340a7843d041e087401683970c89019e08a82df1196019c0be832102a6104c04e811502f902760eb8232807700ec1a9809c813f067c1038260802b059c00a81e08017002c06e4065801622a202bc00b11b100b600583ce8057106c005c00b0e06002c015802d00ae065c372405780161bbc385829906a500b6005870b00161bfc38680570dde019437282990059019601588ab00161bbc384828b06a5015e362800b80ae1c1c08b800a80af015c04f8471084a22d437b4057849611c4212805711c21b0202bc24b08e2109443f80570dea099c37c80c10de1015e03282fb00ae092a032c09f08da118448386f680af11b42308907045e1b02005c05700ca030c01c82cb021a09b400580bb01de028205dc0df0dc9002e03280c304da037c07b86eb00ca030c1368039059e0b2c16680ef0592124424b849508da102423381b505a2094c00580ba821b1b1c37a80df0dd2030c18188fb083a11b4126870a80af015c061810d05321c2c38c80f7018205aa086c0df01860194374826d0dca1bac07bc0c305f6019401c829f0489015e08680df00ca030c01c82cb00ae1c4c37380ef05320286164849508ce090a02bc10d00ca030c01c8057114211841218065021a015c450846101be030c07b86eb05f6028207bc0c305321c6408680c305f617fa06fc0df00ca00ac16782cb021a1a6c2dd80f700e218ea086c0c300ca09a4136871281ef066445640df81ee00ac0cc810d115a037a086c2650509037e07b802b032e0664119880b00560d9c1e682cf021a0b3435686490d1a184c06f86b481ef00ac45580f682d7030c032826d0e35030e383802b11ba0ef4380830511da1dca04fc24b049a1b22032c6d70dc60194367802b013e1b7c14588ab0db9027e01580650d9e22ac01580650d9e0b2c36e80c303aa118423f809f03221b4a061c0c30db603de07488e30055030e13386de818300ac182822c80cb1b8436f86d90dae0a6414f890a805700ac3838065005605ac13a4065818600ac13a823b05fe00cc03280c101ee0abc12c871504ce0924235842502f1030611d80c304ea0a0406082a2855f00ac38d42a380561c3a140c02b0dd908ee015870681ef00ac37c40c380561b2a060c24d01ee0302032c06500561b8a032c02b0e0e019413a803900561c3c061816b852e1c6a032c71f005709d408b82af0056019401c823b0e2e1bcc384824b08da05aa032c6dd047600cc35f402b84ea045c157806505fe0b3403486d50dc21b6401586be80cb0a8c062806505010a8e13a82af05fe028416f83a905461c4a157c275059a1c1438186c305f200ac03486fc83ab075436842a3859606cc1368297058d08e617f82388187030c14fc0f704950a6e1d384ac84eb1b3438887210df6092c13a8470849b0b3c166824c85230f4c3b484ac851f049c403428d8cae176c32a85af024619641f18089067a04cc32941df83be0e7c08d410f821e1d5a144c17302f9087e1588318815b05f41a380ac83cb087c0f24063843e018a141c21f055d0a0610f88f48147087c051411b843e046a13fc21f056909ce10f829e8007087c0014261843e1052055c21f0155097e10f835483bf087c1ed4121824217ea0dfc7c9037e045c3a941bf8f6e1f143e3826d044506f60de865f0bd206fc19541bd837a18720e2c897120102fe05f81c50c2d055e0ab85a703bd091e3dd81590f8108e61238463087e119c252836f05ae1102116c31f066106be035849280b7087c02d41ad83fa097a09cc1c1027105761cf83be82af047408f81210b2d03f61ef80fc827f1d943f5815d08c904f611687fc825f194c34f86a3079219d208bc2df00f201f2052c117014a21c208bc11710d60a4443141178e9e0a34430411582da0522087c82f02be1dba07ec33f021d030614e8156815303f403e40a7841e0b7a040c403003501e600e80790182084c3e983770fd211e407f88b90786229c1778081022a0e7418980a701520b9a081c13d02f9038e0be80cd82e2052203cc2130182040c03f80c501fe038c1408117022a01a4013807909ea0ad433d81ad08bd0306109812f047213d406083c50786229c177837701020c4c09f817c8183084c11c80c10292087c0628027025e01e415a81af00b6033203fc3d707b201fc15a82ee8473065c03487d2845b056c420422b824a0df40e184c281bb086404380dc805f00bc14740bd89ca02f40af82ea844b20bc0ed887683b30efc1b181d88443066414240e7873e039a0f3c2d501d101e616e8387056901a616f806906ea065c0ca83050392073400e817d044a078416e807880d30b7c013821303260eec0f581c9039a06ec16e817d044a031403e82d5070e01a409883db01ce0bf419c8317054a0c4411082bb054501e6115838700f1077e47f85c8838b1f342fe41a587ba)))) (q (q (ReplayFast.packedGroup 6 0xd2200bc6ab0d520f7c100820d0cee03cc04e4015801616742e7804f0655001e0038015078a0d9c45188a705de202c467807900fa034404c4015800e233c03f80c505ba00540128386800f001c03c807d07760ef403481eb018a079c07382d5014e082400e8057002e050c0c1401780ea005c005804900b1015e03481430631005e03a8017067a02c402480de802f055c3f780170c6618d41598544802f015c00b80890d1601261608544802f055c099811107c60b040374007800e051c0038195060e03e2003c14900f204dc02e820f041201f40ab809f01420d8c0ae811b009200f404e80e900e6005c0038139056e1992050c20f07720dd4176828903c9027e03e81bd0282060c10f80ca80bb083c09d401780f200f400b80e8800f001c35483e7007a03a40598183018e199a00bc09d0166001c0c580d50d5216fc02e8016813300f404e800701321aa400886a70cee0f9c15b81ee8133001c074809d04560a9c3524091824212bc269840e80e3078c178842e80ab22c40ff8123122223a40d484d701120df41ff8849012900162ff846b00aa01c4002406f91f2041c00580df0c9e1a540fb81d2801b0214000800c80b701bc041828e808f0cf4023405781b2036a024c86f0f1609ac43440398072037402480b48033006408b874480331d140488098802f0f9c12d4007802e01e404e8007090a0ccc08e809f0b69001e343868101d2005c1be88d304f600640038683014200f200cc03d01ae1a04074868711a609ec34280c9002e01e404e811d06fa16d4050868301d623bc3388255043219f404481ec802f0aa4052809d0d0e1a241ee868106fa00f4055868301ca02b402b8469115a005c00c806100b6046202bc68903d6081c338839700ae10b2056c685067a19f2055c3dd06fa02dc1c640a585be00f415480e9016603b434485b500fa07f403887970f6606643aa409f89f219f2013c0270c55012e07180ac8077027c0d1402781860a74045402580d2050a00ec04b014a00f200ac27f04e6009a008c153013a01c42df400f832a01f40348307004a004c007823100220f5c1e981010522005405180ab019e06ac1b2401180fa01a40468025028e004c07d801901da00441418119026200f418a835f031a00ea00bc01d002d03e600e81d881e306e411440ef806e0612039c0730079037e35981650c2102f606f805f012202f206fc1170e8d03460ef80ae81970b043d640c7818e0712033c06710ba01a443d40678376019c08b887a80cf0454033813e816b00640a440b182b2191a04cc7290e7e056c39b409180d2019a043c0b10196113a039c0e901660272031c48d0695012e0f980670095016e45580b10339011e19f8046809b004c00780cf00b500b612381be804707d425788908017186c03986bb00161a4c0e1802d0b861a4c014845b0802008c326811f0122042c031803c805b186c039800b0b861a4c01484570946120c22e86bb038615d42bb804d005a1ada005c0730c36008c32681fd0b8601c408f88cf040205ec33c828d01b20e5c3dc808700161134208840101e2034404840738d7a1aec03981050d2501ce011864d0b8601c408f81f707ca216c22d840101be0252011c0230d2601e435e85c3007a037c45240238c3600f40bd85c3051a01d409187f1007a05ec2e18075051a03bc1fe83fb088610cc0b1814b029a19e401181b1039605fc335877d0d75018e0398062805b0f8410b8295054208ac1be82f909ae0c241b484a1087e11b420c8257026a0d04016403d816a00f408287e70cfe1a7c2de82a503a61a6201ec03d0cfe233c1008098807b02d404e869f007a04bc43e40b58d3e02d433f80f900f2049435181f90fde04be19e8698816b01e4084809982f604ba01ec69f0d4206ec01e867f0b7a03a40e0866302f6071c1468675025e136427a809c807b03a40e186a0800b10240028425116a0ab421288b5007a1024002829302d2207a01ec409007a02d404c835882d30a64002416583861a2a083c5c50b3a070c2db404f891e116425584550866116c23b840103ee01c40e983e7020e16cc26e816503e20d2c19d808306a621fc027826e80b3016431b41598b9a18c432581690c9103fe10680fe82430b1412840fd8b4216942ca80fd0b2103fe11980e5115a006407f4063858a08d40fd88b28033010403d805b0392006200bc0170555007e0b680628023004400f411d823a04820a9c07500ee16b20a7c2bf027b0b0c3f740e981f20274074860f0c1618242cc833d0112230207cc0f90bf605ec2eb80e90c1e182c07c85fb079217bc084c203119d03e630580e90c1e07e42cc80210c1103be0f588ce81d303bc2fd860b00f20274247845909560f9c30480e90b3103be0e684f5013a16643058233040a05ec2f784d90bad03a619e808911fa086c3078079013902e60a580f8811f19bc42b80d30185017e397873b02be1d1a00fc01f00be023a04dc1270246180a02cc65103861742025c0b90096026c02c81990a79016616980b900b2056c41f813d049e06ca02cc7fb0172215c04d82d30fca0b7c06283bd0a7a06cc23088a10ff611cc3fc80e900b21fda04dc0bb01720b4c0a7830302b620fc14c81b508d6109404d825d0a79026e05d815b107e0a64077818f1072026c1368108829f0b4c05c87fb04da08f442b82df0426) (q (ReplayFast.packedGroup 5 0x1c16f86230c420f7400685d100fa047c16284c501ea07f43cb85f50c3e002c105836b09a21ecc21a818f017206b2006c0010c42001c311802b00ea003407f861f05720e540a8836b034a134c23b89130c2900360008621000e188c015809b0c0605d40fc8455096e241400540018056003400080150b920064003860680330f7c16281fd0121005600a800d00fa00ac03a800705be174c04b805d023e0f7c0fe88d104021e5a000c00d00fa00ac03a8227024e0f9c401800705be07a442d87ef00c61e5c19d8215039e000200ac007002a089c006807d005601d416f81e90f2e006410a4015802a001c1f1802b001a006c2ea84f70049006e0a8800705be00ac006807500fa011200ac00d00561724003860703d20484269820b002900360158075009e008c00680070032181c1f1801b11fa0cac25484b7095e11dc15f836b071a09c430082550535006e0158075009e008c006800700320cf42fe4019839e05f40b383e30056006422c84ab069a0d2c19d80008033216c014801b03d606ec02b80708003049c22d8455080210cc04980950002020c042805307e60744240841f025a04a40b0400d800e008c015817700b200342f68127029e17c2006c02305be05dc02c8397001a00640178069004100be015807500460b7c0bb8059005e0084022c2bf0f5900be011817d031206ec09d804f07c600ac03a80a9010e008415f81a10fb222541208286804300ac06f80210655006600681c900310036027802302ee086402c8397005e02fc027802302ee086402c8397001a00be1f1802b067a00840248064801b0e5c1f1802b00ea17f427d84fd0bce049c452817500b602041bf81a70302003200cc04f00460b7c0bb805907c600ac03a80ed10be1e2c00c80a910de02ec15f802f010a011426e82790bf901660158607024e10ec30c4023809e0f8c0158023000e04242fc802507de10dc461402381fe013c02c82b9072a008c0a8836b034a1344255823702f6176202cc17b0bba0f2408485f280470f7c011404f80ba00ac02c806f03d6013a037c17b0422080c0604059919e0162027c605024e013a034c2bf10f1016602c805d800e189202cc02b0c0a049c0fc804f829e1872015c04f000e1694015858f01d20b140fe85a10b2e055c09e404f800e1694015858f01d20b1403e82df00ee07f43cb820102f603f2015c04f119e00aa027c20d0057167400385a50b3e01642ca8397009e165c10b85a107be168c1b5837d075e1324015833d0b35016602c82bf01d101662d0804f0b2e168c1b580f103760c6410380578276061a027c1f90b2d01261bf85e2804b05ec2f0401d82e6) (ReplayFast.packedGroup 4 0x892002c00f0291000e0be8167061604aa000c00705be051c00680010276002c00c8003015e060a000c00100160a1400c8005000e000c2498389015e005c01e40058016051c00280150ece0054008800b0c56000c05782228023051c00640058016001400a800d0442022a002c00d0016001400a808a800b00140c7800d000e002c16f8284801b05b4006823302f900160cd800d033e001c46e800b000602bc046800b018619bc04780050c5500360b6817d0402007a005c00d001605f40b8813b02060034009807d019e028a006c147046600540be816d057a051409d800101a60134016400b841a01f2001c00300160664006807d028e0054035808f000100360068323061e0072006c147000601ac006801102760774025825f03c90046106800a801b002c0a38003002a01ac0008199011d002e0a3801500d60af4142814500c201ec020802d01a60002001c00b002a01ac142808b003206ec00684930712006c0be810302760334337823f0612044c0018010803701ac00a8285041a19bc045801909260e2411f8309022600460088766801b0054035800d0033051c42b4015800e0b7a006c03500d606bc045862b004e03da005c061002601ec03e876900160104007820d027600ea005c06100f601040a381a2800303a4015800100ea))) (q (ReplayFast.packedGroup 3 0x10a44754009806610a2002c0010009000e00a808d03d6002c0be81670002000c15e874902de00e439d874b10461cf2001c0110002002c0a4800d002a02340be81670002000c4438827106a223401f88228007005404681bb0002000c41887e3106600fc05a87bd04ee061420e8423083e11b41fb843f00a9000e00080150cba05f40b3800311d600241f1842b07ee004c40c881502aa011c019805101c2014a009c8eb066e10740184011801a07ac005817d02ce0054000805f04c6043c08688eb066e10740778766801b057c00a80010fc607ac036805f001605f40b3881503b60432005c1cd00020522003c0150002) (q (ReplayFast.packedGroup 2 0x1ec411180750085003e005817d02ce000c00280070002052400a8749032a1d3413b81930e650026004800d802a000441881930f7a09dc0ca883680130054046800c800f005403380bd000e1e5a002c0010016000c0be8167002a0234007800500ce02f443b882f001223aa007c149001e2022006c17d02ce) (ReplayFast.packedGroup 1 0x1605f40b38015000200140018767104e1f8c39d81db1029000e0028015006e00040058149000605f40b3808d000e003c0068009110e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12310 : (runProg 6 (evenMask 217) (s12310,get4 s12310 0) p12310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h54 h82 h84 h86 h88 h90 h100 h102 h104 h106 h108 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s12310 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7237 u82 82),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u90 Z1527 90),Z3397,(R Z5007 u76 76)⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z7758 u98 98),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,Z2108,Z3703,(R (R Z5719 u102 102) u107 107)⟩,⟨(R (R Z721 u80 80) u110 110),(R u49 Z2550 49),Z4130,(R Z6495 u98 98)⟩,⟨Z1247,(R u63 Z3037 63),(R Z4698 u120 120),Z6971⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z7282 u82 82),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u127 (R u79 Z1595 79) 127),Z3493,(R (R (R Z5054 u76 76) u120 120) u124 124)⟩,⟨(R u65 Z434 65),(R Z2214 u44 44),Z3793,(R (R (R Z5800 u102 102) u106 106) u124 124)⟩,⟨(R u15 Z761 15),(R u113 Z2733 113),(R Z4342 u106 106),(R Z6707 u116 116)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R u127 Z3154 127),(R (R (R Z4748 u72 72) u76 76) u120 120),(R Z7000 u98 98)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7431 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1729,Z3557,(R (R Z5162 u102 102) u120 120)⟩,⟨(R u90 Z502 90),Z2366,Z3863,(R (R Z5963 u68 68) u82 82)⟩,⟨(R u84 Z951 84),(R u63 Z2820 63),(R Z4524 u103 103),(R Z6782 u68 68)⟩,⟨Z1404,(R (R Z3226 u110 110) u128 128),(R (R Z4884 u72 72) u106 106),(R Z7080 u54 54)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7646 u98 98),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1919 u102 102) u103 103),Z3632,Z5607⟩,⟨(R u79 Z646 79),(R u113 Z2527 113),(R Z3978 u72 72),(R Z6091 u116 116)⟩,⟨(R (R (R u22 Z1099 22) u24 24) u54 54),(R u113 Z2956 113),(R (R Z4612 u102 102) u120 120),(R Z6911 u82 82)⟩,⟨Z1494,(R u63 Z3268 63),(R Z4965 u76 76),(R (R Z7178 u82 82) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7246 u54 54) u82 82),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u90 Z1533 90),Z3420,(R (R (R Z5021 u76 76) u102 102) u103 103)⟩,⟨⟨(R u15 Z309 15),(R (R Z7767 u98 98) u116 116),(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z2134 u106 106),Z3724,(R Z5724 u102 102)⟩,⟨(R u15 Z731 15),(R u49 Z2597 49),(R Z4156 u102 102),(R Z6579 u99 99)⟩,⟨(R u90 Z1265 90),Z3086,(R Z4726 u120 120),(R Z6978 u110 110)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7291 u82 82) u116 116),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1628 u24 24),Z3500,Z5116⟩,⟨(R u65 Z446 65),(R (R Z2342 u110 110) u111 111),Z3827,(R (R (R Z5814 u102 102) u120 120) u124 124)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u113 Z2744 113),(R Z4362 u124 124),(R Z6719 u68 68)⟩,⟨Z1366,Z3177,(R (R Z4759 u72 72) u102 102),Z7015⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7441 u116 116),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1737,Z3589,(R (R Z5166 u103 103) u107 107)⟩,⟨(R u15 Z519 15),(R Z2370 u48 48),Z3873,(R (R Z6019 u68 68) u116 116)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R Z2855 u103 103) u120 120),(R Z4544 u120 120),(R (R (R Z6846 u54 54) u68 68) u98 98)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R u63 Z3234 63),(R Z4910 u76 76),(R Z7126 u54 54)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7665 u54 54),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1931,Z3639,(R (R Z5630 u103 103) u124 124)⟩,⟨(R u79 Z659 79),(R u113 Z2531 113),(R (R Z4018 u72 72) u103 103),(R Z6155 u110 110)⟩,⟨(R Z1153 u24 24),Z2966,(R (R Z4624 u103 103) u106 106),(R Z6916 u82 82)⟩,⟨Z1499,Z3318,(R (R Z4984 u76 76) u106 106),(R Z7196 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z7253 u82 82) u98 98) u110 110),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1542,Z3456,(R (R (R Z5029 u76 76) u103 103) u106 106)⟩,⟨⟨(R Z374 u24 24),(R (R Z7813 u54 54) u110 110),(R Z374 u24 24),(R Z374 u24 24)⟩,Z2144,Z3742,(R Z5733 u106 106)⟩,⟨(R u15 Z741 15),(R u113 Z2635 113),Z4170,(R Z6599 u99 99)⟩,⟨(R u90 Z1324 90),(R u63 Z3125 63),(R (R Z4736 u72 72) u76 76),Z6986⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7360 u54 54) u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u88 Z1643 88),Z3521,(R Z5140 u103 103)⟩,⟨(R u65 Z452 65),(R Z2347 u111 111),Z3832,(R (R (R Z5820 u103 103) u106 106) u120 120)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z2802 u86 86) u102 102) u120 120),Z4470,(R (R Z6731 u68 68) u82 82)⟩,⟨Z1388,Z3200,(R Z4827 u72 72),(R (R Z7034 u54 54) u116 116)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z7466 u54 54),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1789 u36 36),Z3613,(R (R Z5190 u120 120) u124 124)⟩,⟨Z567,(R u49 Z2509 49),Z3877,(R Z6035 u82 82)⟩,⟨(R Z1070 u86 86),(R u49 Z2920 49),(R (R Z4592 u102 102) u103 103),Z6889⟩,⟨Z1452,(R u127 Z3253 127),(R (R Z4918 u76 76) u120 120),(R Z7136 u98 98)⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z7684 u110 110),(R u22 Z261 22),(R u22 Z261 22)⟩,(R (R Z1948 u40 40) u54 54),Z3651,(R Z5654 u102 102)⟩,⟨Z692,(R u113 Z2537 113),(R Z4046 u72 72),(R Z6203 u82 82)⟩,⟨(R u88 Z1161 88),(R Z2990 u26 26),(R Z4648 u103 103),Z6934⟩,⟨(R u22 Z1508 22),Z3324,(R (R Z4995 u76 76) u106 106),(R (R Z7217 u82 82) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z7263 u54 54) u82 82) u99 99),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u63 (R u15 Z1569 15) 63),Z3465,(R (R Z5035 u76 76) u103 103)⟩,⟨⟨Z406,(R (R Z7851 u54 54) u110 110),Z406,Z406⟩,Z2154,Z3756,(R (R (R Z5789 u102 102) u103 103) u106 106)⟩,⟨(R u79 Z751 79),(R u49 Z2719 49),Z4318,(R (R Z6691 u110 110) u116 116)⟩,⟨(R u90 Z1333 90),(R u63 Z3140 63),(R (R (R Z4742 u72 72) u76 76) u102 102),Z6991⟩⟩,⟨⟨⟨(R u1 Z42 1),Z7411,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u49 (R u1 Z1678 1) 49),Z3538,(R Z5146 u124 124)⟩,⟨(R Z483 u26 26),Z2356,Z3848,(R (R Z5844 u106 106) u120 120)⟩,⟨(R Z940 u20 20),Z2806,Z4510,(R (R Z6753 u68 68) u82 82)⟩,⟨Z1393,Z3210,(R (R Z4857 u72 72) u124 124),(R (R Z7043 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7488 u54 54),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1893,Z3617,(R (R Z5492 u106 106) u124 124)⟩,⟨(R u15 Z621 15),(R u49 Z2518 49),Z3881,(R Z6067 u99 99)⟩,⟨(R u22 Z1081 22),(R u113 Z2946 113),(R (R Z4600 u102 102) u107 107),(R Z6905 u82 82)⟩,⟨Z1481,(R u127 Z3261 127),(R (R Z4958 u76 76) u103 103),(R (R Z7168 u54 54) u110 110)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z7728 u54 54) u110 110),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,(R Z2002 u40 40),Z3680,(R (R Z5690 u106 106) u120 120)⟩,⟨Z703,(R u49 Z2543 49),(R (R Z4088 u76 76) u102 102),(R (R Z6227 u54 54) u82 82)⟩,⟨Z1181,(R (R Z3012 u106 106) u124 124),(R (R Z4668 u106 106) u124 124),(R Z6943 u116 116)⟩,⟨(R u22 Z1515 22),Z3392,(R Z5001 u76 76),(R Z7232 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7238 u82 82) u98 98),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1529,Z3399,(R (R Z5009 u76 76) u120 120)⟩,⟨⟨(R u15 Z302 15),(R (R (R Z7764 u54 54) u98 98) u110 110),(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R Z2130 u106 106) u107 107),Z3719,(R Z5720 u102 102)⟩,⟨(R (R Z723 u80 80) u110 110),(R u49 Z2551 49),Z4142,(R (R Z6535 u98 98) u99 99)⟩,⟨(R Z1256 u26 26),(R u127 Z3057 127),(R Z4700 u120 120),(R Z6972 u98 98)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z7288 u54 54) u82 82) u110 110),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u127 (R u79 Z1598 79) 127),Z3495,(R (R Z5055 u76 76) u120 120)⟩,⟨(R u65 Z437 65),Z2300,Z3794,(R (R Z5801 u102 102) u106 106)⟩,⟨(R u15 Z763 15),(R u113 Z2738 113),(R Z4346 u107 107),(R Z6713 u68 68)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R u127 Z3162 127),(R (R (R Z4749 u72 72) u76 76) u124 124),(R (R Z7007 u54 54) u99 99)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7432 u54 54),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1734 u36 36),Z3575,(R (R Z5163 u102 102) u124 124)⟩,⟨(R (R Z507 u76 76) u106 106),Z2367,Z3864,(R (R Z5991 u68 68) u98 98)⟩,⟨(R u84 Z952 84),(R u63 Z2826 63),Z4534,(R (R Z6791 u54 54) u68 68)⟩,⟨Z1413,(R (R Z3227 u110 110) u128 128),(R (R (R Z4886 u72 72) u106 106) u120 120),(R Z7116 u54 54)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7648 u98 98) u110 110),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1920 u102 102) u103 103),Z3633,(R (R Z5618 u102 102) u106 106)⟩,⟨(R u79 Z647 79),(R u113 Z2528 113),(R Z4002 u72 72),(R Z6095 u54 54)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),(R u113 Z2958 113),(R (R Z4614 u102 102) u124 124),(R (R Z6913 u82 82) u110 110)⟩,⟨Z1495,(R u63 Z3269 63),(R Z4980 u76 76),(R (R Z7186 u54 54) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z7248 u82 82) u98 98) u99 99),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1536,Z3434,(R (R (R Z5026 u76 76) u102 102) u120 120)⟩,⟨⟨(R u15 Z320 15),(R (R Z7793 u99 99) u110 110),(R u15 Z320 15),(R u15 Z320 15)⟩,Z2141,Z3733,(R (R Z5725 u103 103) u106 106)⟩,⟨(R u15 Z732 15),(R u49 Z2598 49),(R Z4158 u103 103),(R (R Z6587 u99 99) u110 110)⟩,⟨Z1287,(R Z3094 u44 44),(R Z4728 u120 120),(R Z6980 u54 54)⟩⟩,⟨⟨⟨Z35,(R (R Z7292 u54 54) u82 82),Z35,Z35⟩,Z1629,Z3505,(R Z5125 u124 124)⟩,⟨(R u65 Z447 65),(R (R Z2343 u110 110) u111 111),Z3829,(R (R Z5816 u102 102) u124 124)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2745 113),Z4366,(R Z6720 u68 68)⟩,⟨Z1370,Z3196,(R (R Z4761 u72 72) u106 106),(R Z7023 u110 110)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z7442 u54 54),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,(R Z1786 u36 36),Z3591,(R (R Z5170 u103 103) u124 124)⟩,⟨(R u79 Z550 79),(R u63 (R u15 Z2417 15) 63),Z3874,(R (R Z6023 u54 54) u68 68)⟩,⟨Z1023,(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z4548 u124 124),(R (R (R Z6854 u54 54) u68 68) u99 99)⟩,⟨(R u84 Z1425 84),(R u63 Z3238 63),(R (R Z4912 u76 76) u102 102),(R Z7131 u98 98)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7674 u110 110),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1933,Z3641,(R (R Z5635 u106 106) u120 120)⟩,⟨(R u79 Z660 79),(R u113 Z2534 113),(R Z4030 u72 72),(R Z6159 u116 116)⟩,⟨(R Z1154 u24 24),Z2977,(R Z4632 u103 103),Z6917⟩,⟨Z1500,Z3319,(R Z4990 u76 76),(R (R Z7199 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7254 u82 82) u98 98) u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u90 Z1545 90),Z3458,(R (R (R Z5030 u76 76) u103 103) u107 107)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z7814 u110 110),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z2145,Z3745,(R (R Z5735 u106 106) u120 120)⟩,⟨(R u79 Z747 79),(R (R Z2645 u99 99) u116 116),(R Z4178 u120 120),(R Z6615 u110 110)⟩,⟨(R u90 Z1326 90),(R u63 Z3126 63),(R (R Z4738 u72 72) u76 76),(R Z6988 u110 110)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7368 u54 54) u99 99),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1655 u80 80) u128 128),Z3528,(R Z5141 u106 106)⟩,⟨Z472,Z2353,Z3842,(R (R (R Z5821 u103 103) u106 106) u124 124)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z2803 u86 86) u102 102) u120 120),(R Z4478 u102 102),(R (R Z6746 u54 54) u68 68)⟩,⟨Z1389,(R Z3201 u54 54),(R (R Z4836 u72 72) u124 124),(R Z7036 u54 54)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z7477 u54 54),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1791,Z3614,(R (R Z5474 u102 102) u106 106)⟩,⟨Z579,(R u49 Z2511 49),Z3878,Z6051⟩,⟨(R Z1071 u86 86),(R u49 Z2932 49),(R (R Z4594 u102 102) u106 106),Z6890⟩,⟨Z1470,(R u127 Z3254 127),(R (R Z4919 u76 76) u124 124),(R Z7150 u54 54)⟩⟩,⟨⟨⟨Z262,(R (R Z7688 u98 98) u99 99),Z262,Z262⟩,(R (R Z1950 u40 40) u54 54),Z3661,Z5658⟩,⟨Z694,(R u113 Z2538 113),(R Z4062 u76 76),(R Z6211 u82 82)⟩,⟨(R u88 Z1162 88),(R Z2991 u26 26),(R Z4656 u106 106),(R Z6936 u98 98)⟩,⟨(R u22 Z1509 22),Z3351,(R Z4997 u76 76),(R Z7227 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7268 u82 82) u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u63 (R u15 Z1572 15) 63),Z3467,(R (R (R Z5039 u76 76) u106 106) u120 120)⟩,⟨(R u1 Z414 1),Z2155,Z3763,(R (R Z5791 u102 102) u103 103)⟩,⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R u113 Z2727 113),Z4322,(R (R Z6695 u54 54) u110 110)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R u127 Z3151 127),(R (R (R Z4743 u72 72) u76 76) u103 103),(R Z6995 u98 98)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7423,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u49 (R u1 Z1679 1) 49),Z3542,(R (R Z5157 u102 102) u103 103)⟩,⟨(R Z484 u26 26),Z2357,Z3854,(R (R (R Z5850 u106 106) u120 120) u124 124)⟩,⟨(R u84 Z948 84),(R u63 Z2808 63),(R Z4518 u102 102),(R (R (R Z6762 u54 54) u68 68) u82 82)⟩,⟨Z1394,Z3212,(R (R (R Z4868 u72 72) u102 102) u103 103),(R (R Z7051 u54 54) u82 82)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7591 u98 98),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1896,Z3618,(R Z5599 u102 102)⟩,⟨(R u15 Z622 15),(R u49 Z2524 49),Z3882,Z6071⟩,⟨(R u22 Z1082 22),(R u113 Z2952 113),(R Z4602 u102 102),(R Z6906 u82 82)⟩,⟨Z1482,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R Z4959 u76 76) u106 106),(R Z7169 u110 110)⟩⟩,⟨⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R Z7730 u54 54) u116 116),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,Z2083,Z3686,(R Z5700 u124 124)⟩,⟨Z705,(R u49 Z2544 49),(R (R Z4089 u76 76) u103 103),(R Z6231 u82 82)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z3018,(R Z4672 u106 106),(R Z6944 u54 54)⟩,⟨Z1516,Z3393,(R (R Z5003 u76 76) u102 102),(R (R Z7234 u82 82) u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7244 u82 82) u110 110),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1530,Z3413,(R (R Z5010 u76 76) u124 124)⟩,⟨⟨(R u15 Z305 15),(R (R Z7765 u98 98) u110 110),(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z2131 u106 106) u107 107),Z3721,(R (R Z5722 u102 102) u120 120)⟩,⟨(R u15 Z726 15),(R u113 Z2572 113),Z4148,(R (R Z6559 u98 98) u116 116)⟩,⟨(R Z1260 u26 26),(R u127 Z3062 127),(R Z4704 u124 124),Z6974⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z7289 u82 82) u110 110),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u127 (R u79 Z1599 79) 127),Z3496,(R (R Z5056 u76 76) u124 124)⟩,⟨(R u65 Z440 65),Z2318,Z3823,(R (R Z5802 u102 102) u107 107)⟩,⟨(R u15 Z764 15),(R u113 Z2739 113),Z4352,(R (R Z6714 u68 68) u82 82)⟩,⟨Z1361,(R u127 Z3164 127),(R (R Z4750 u72 72) u76 76),Z7010⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7433,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1735 u36 36),Z3578,(R Z5164 u102 102)⟩,⟨Z512,Z2368,Z3866,(R (R Z5995 u68 68) u99 99)⟩,⟨Z969,(R u127 Z2847 127),Z4536,(R (R Z6827 u54 54) u68 68)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z3229 u110 110) u128 128),(R (R (R Z4887 u72 72) u106 106) u124 124),(R Z7118 u98 98)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7650 u54 54) u98 98),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1922 u102 102),Z3635,(R Z5620 u102 102)⟩,⟨(R u79 Z648 79),(R u113 Z2529 113),(R Z4008 u72 72),(R Z6135 u99 99)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),Z2961,(R (R Z4616 u102 102) u124 124),(R (R Z6914 u82 82) u116 116)⟩,⟨Z1496,(R u63 Z3271 63),(R (R Z4982 u76 76) u102 102),(R Z7190 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7249 u82 82) u98 98),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u90 Z1538 90),Z3437,(R (R (R Z5027 u76 76) u102 102) u124 124)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z7794 u54 54) u99 99) u116 116),(R u79 Z340 79),(R u79 Z340 79)⟩,Z2142,Z3735,(R (R Z5726 u103 103) u107 107)⟩,⟨(R u15 Z734 15),(R u49 Z2610 49),(R Z4162 u106 106),(R (R Z6591 u99 99) u116 116)⟩,⟨(R u90 Z1315 90),(R Z3096 u44 44),(R Z4732 u124 124),Z6981⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7296,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1630 u24 24),Z3517,(R Z5129 u102 102)⟩,⟨(R u65 Z449 65),(R (R Z2344 u110 110) u111 111),Z3830,(R (R (R Z5817 u103 103) u106 106) u107 107)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z2800 u102 102) u120 120),(R Z4434 u102 102),(R (R Z6721 u68 68) u98 98)⟩,⟨Z1382,(R Z3198 u54 54),(R (R Z4766 u72 72) u124 124),(R (R Z7032 u54 54) u110 110)⟩⟩,⟨⟨⟨Z146,(R (R Z7451 u54 54) u98 98),Z146,Z146⟩,(R Z1787 u36 36),Z3595,(R (R Z5175 u106 106) u120 120)⟩,⟨(R u79 Z555 79),(R u63 (R u15 Z2420 15) 63),Z3875,(R Z6027 u68 68)⟩,⟨(R u22 Z1025 22),(R (R (R Z2883 u24 24) u40 40) u54 54),Z4550,(R (R Z6883 u54 54) u68 68)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R u63 Z3239 63),(R (R Z4913 u76 76) u103 103),(R (R Z7133 u98 98) u110 110)⟩⟩,⟨⟨⟨Z247,Z7677,Z247,Z247⟩,Z1942,Z3642,(R (R Z5636 u106 106) u124 124)⟩,⟨Z671,(R u113 Z2535 113),(R Z4032 u72 72),(R Z6163 u54 54)⟩,⟨(R u88 Z1156 88),Z2986,(R (R Z4638 u103 103) u120 120),Z6921⟩,⟨(R u22 Z1502 22),Z3320,(R Z4991 u76 76),(R (R Z7200 u54 54) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7255 u54 54) u82 82) u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1550 u86 86),Z3460,(R (R (R Z5033 u76 76) u103 103) u120 120)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z7838 u54 54) u110 110),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z2146,Z3746,(R (R Z5736 u106 106) u124 124)⟩,⟨(R u79 Z748 79),(R (R Z2670 u20 20) u36 36),Z4186,(R Z6623 u54 54)⟩,⟨(R u90 Z1327 90),(R u63 Z3127 63),(R (R Z4739 u72 72) u76 76),(R Z6989 u116 116)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7395 u54 54) u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u49 (R u1 Z1669 1) 49),Z3531,Z5143⟩,⟨(R Z480 u26 26),Z2354,Z3843,(R (R Z5827 u103 103) u107 107)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z2804 u86 86) u102 102),(R Z4480 u102 102),(R (R Z6749 u68 68) u82 82)⟩,⟨Z1390,(R Z3202 u54 54),(R (R Z4850 u72 72) u102 102),(R Z7041 u82 82)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z7484 u54 54) u110 110),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,Z1871,Z3615,(R (R Z5481 u103 103) u106 106)⟩,⟨(R Z588 u44 44),(R u49 Z2514 49),Z3879,Z6055⟩,⟨(R Z1072 u86 86),(R u113 Z2940 113),(R (R Z4596 u102 102) u106 106),(R Z6899 u54 54)⟩,⟨Z1471,(R u127 Z3256 127),(R Z4920 u76 76),(R Z7159 u110 110)⟩⟩,⟨⟨⟨(R u22 Z263 22),(R Z7689 u98 98),(R u22 Z263 22),(R u22 Z263 22)⟩,Z1989,Z3675,(R (R Z5673 u102 102) u106 106)⟩,⟨Z695,(R u113 Z2540 113),(R Z4080 u76 76),(R (R Z6219 u82 82) u110 110)⟩,⟨(R u88 Z1165 88),(R u90 Z2998 90),(R (R Z4661 u106 106) u120 120),Z6940⟩,⟨Z1510,Z3352,(R (R Z4999 u76 76) u120 120),(R (R Z7228 u82 82) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7270 u54 54) u82 82),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u63 (R u15 Z1573 15) 63),Z3488,(R (R (R Z5040 u76 76) u106 106) u124 124)⟩,⟨(R u1 Z415 1),Z2156,Z3765,(R (R Z5797 u102 102) u106 106)⟩,⟨(R u15 Z759 15),(R u113 Z2731 113),(R Z4336 u102 102),(R Z6697 u110 110)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R u127 Z3152 127),(R (R (R Z4744 u72 72) u76 76) u106 106),(R (R Z6997 u98 98) u110 110)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7424 u98 98),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u113 (R u65 Z1704 65) 113),Z3543,(R (R Z5158 u102 102) u106 106)⟩,⟨(R Z485 u26 26),Z2358,Z3860,(R (R Z5851 u106 106) u120 120)⟩,⟨(R u84 Z949 84),(R u63 Z2814 63),(R Z4520 u102 102),(R (R Z6777 u54 54) u68 68)⟩,⟨Z1400,Z3221,(R (R (R Z4869 u72 72) u102 102) u106 106),(R Z7066 u54 54)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7640 u116 116),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1897,Z3619,(R Z5600 u103 103)⟩,⟨(R u15 Z634 15),(R u113 Z2525 113),Z3885,Z6079⟩,⟨(R u22 Z1084 22),(R u113 Z2953 113),(R Z4604 u102 102),(R (R Z6907 u82 82) u98 98)⟩,⟨Z1491,(R u63 Z3265 63),(R Z4961 u76 76),(R Z7173 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z7746 u54 54) u98 98),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,Z2084,Z3688,(R (R Z5717 u102 102) u103 103)⟩,⟨Z714,(R u49 Z2545 49),(R (R Z4091 u76 76) u103 103),(R Z6455 u98 98)⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R u63 Z3024 63),(R (R Z4688 u107 107) u124 124),Z6945⟩,⟨(R u22 Z1520 22),Z3394,(R (R Z5004 u76 76) u103 103),(R (R Z7235 u82 82) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7245 u82 82) u116 116),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 Z1532 90),Z3417,(R Z5011 u76 76)⟩,⟨⟨(R u15 Z308 15),(R (R (R Z7766 u54 54) u98 98) u116 116),(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z2133 u106 106) u107 107),Z3722,(R (R Z5723 u102 102) u124 124)⟩,⟨(R u15 Z728 15),(R (R (R Z2593 u82 82) u98 98) u116 116),(R Z4154 u102 102),(R (R Z6563 u54 54) u98 98)⟩,⟨(R u90 Z1262 90),(R (R Z3068 u107 107) u124 124),Z4708,Z6976⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z7290 u54 54) u82 82) u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1606,Z3498,(R Z5093 u102 102)⟩,⟨(R u65 Z441 65),Z2319,Z3826,(R (R Z5809 u102 102) u124 124)⟩,⟨(R u15 Z766 15),(R u113 Z2743 113),(R Z4358 u120 120),(R Z6716 u68 68)⟩,⟨Z1364,(R u127 Z3166 127),(R Z4757 u72 72),(R Z7014 u54 54)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7440 u110 110),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1736 u36 36),Z3582,(R (R Z5165 u103 103) u106 106)⟩,⟨(R u15 Z518 15),(R Z2369 u48 48),Z3868,(R (R Z6015 u68 68) u110 110)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R u127 Z2850 127),(R Z4542 u120 120),(R (R Z6837 u54 54) u68 68)⟩,⟨(R u90 Z1421 90),(R u63 Z3232 63),(R Z4908 u76 76),(R Z7124 u110 110)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7651 u98 98),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1929,Z3637,(R (R Z5623 u102 102) u124 124)⟩,⟨(R u79 Z657 79),(R u113 Z2530 113),(R (R Z4014 u72 72) u102 102),Z6139⟩,⟨Z1129,Z2965,(R Z4620 u102 102),(R (R Z6915 u54 54) u82 82)⟩,⟨Z1497,(R u63 Z3273 63),(R (R Z4983 u76 76) u103 103),(R (R Z7192 u82 82) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7251 u82 82) u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u90 Z1539 90),Z3455,(R (R Z5028 u76 76) u102 102)⟩,⟨⟨(R u79 Z343 79),(R Z7804 u110 110),(R u79 Z343 79),(R u79 Z343 79)⟩,Z2143,Z3739,(R (R Z5730 u103 103) u124 124)⟩,⟨(R u15 Z738 15),(R u113 Z2633 113),(R Z4164 u106 106),(R (R Z6595 u54 54) u99 99)⟩,⟨(R u90 Z1321 90),Z3124,(R (R Z4733 u72 72) u76 76),(R Z6982 u98 98)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7351 u54 54),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1631 u24 24),Z3519,(R Z5139 u102 102)⟩,⟨(R u65 Z450 65),(R (R Z2345 u110 110) u111 111),Z3831,(R (R Z5818 u103 103) u106 106)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z2801 u86 86) u120 120),(R Z4458 u120 120),(R (R Z6729 u54 54) u68 68)⟩,⟨Z1387,(R Z3199 u54 54),(R (R Z4806 u72 72) u106 106),(R Z7033 u110 110)⟩⟩,⟨⟨⟨Z152,(R (R Z7459 u54 54) u99 99),Z152,Z152⟩,(R Z1788 u36 36),Z3598,(R (R Z5176 u106 106) u124 124)⟩,⟨(R (R Z562 u76 76) u107 107),(R u63 (R u15 Z2421 15) 63),Z3876,Z6031⟩,⟨Z1049,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R Z4590 u102 102) u103 103),(R Z6884 u82 82)⟩,⟨Z1447,(R u63 Z3247 63),(R (R Z4914 u76 76) u106 106),(R (R Z7135 u54 54) u98 98)⟩⟩,⟨⟨⟨(R u22 Z250 22),(R (R Z7683 u54 54) u110 110),(R u22 Z250 22),(R u22 Z250 22)⟩,(R (R Z1947 u40 40) u54 54),Z3649,(R Z5652 u124 124)⟩,⟨Z689,(R u113 Z2536 113),(R (R Z4038 u72 72) u120 120),(R (R Z6199 u82 82) u99 99)⟩,⟨(R u88 Z1158 88),(R Z2989 u26 26),(R (R Z4644 u103 103) u124 124),(R Z6930 u54 54)⟩,⟨Z1503,Z3322,(R (R Z4993 u76 76) u102 102),(R Z7201 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7256 u82 82) u98 98),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u63 (R u15 Z1563 15) 63),Z3462,(R (R (R Z5034 u76 76) u103 103) u124 124)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z7839 u110 110),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z2153,Z3749,(R Z5752 u124 124)⟩,⟨(R u79 Z749 79),(R (R Z2671 u20 20) u36 36),Z4188,(R Z6663 u116 116)⟩,⟨(R u90 Z1330 90),(R u63 Z3128 63),(R (R Z4740 u72 72) u76 76),(R Z6990 u54 54)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7397 u54 54),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u49 (R u1 Z1675 1) 49),Z3536,(R Z5145 u120 120)⟩,⟨(R Z482 u26 26),Z2355,Z3847,(R (R (R Z5840 u106 106) u107 107) u120 120)⟩,⟨Z917,(R (R (R Z2805 u86 86) u102 102) u120 120),(R Z4502 u120 120),(R (R Z6752 u68 68) u82 82)⟩,⟨Z1392,(R Z3203 u54 54),(R (R Z4852 u72 72) u106 106),(R Z7042 u82 82)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z7486 u54 54) u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1873,Z3616,(R (R Z5491 u106 106) u120 120)⟩,⟨Z618,(R u49 Z2515 49),Z3880,(R Z6063 u98 98)⟩,⟨(R Z1074 u86 86),(R u113 Z2943 113),(R (R Z4598 u102 102) u107 107),(R Z6901 u82 82)⟩,⟨Z1478,(R u127 Z3257 127),(R (R Z4957 u76 76) u102 102),Z7162⟩⟩,⟨⟨⟨(R u22 Z267 22),(R (R Z7695 u54 54) u98 98),(R u22 Z267 22),(R u22 Z267 22)⟩,(R Z2001 u40 40),Z3677,(R (R Z5678 u102 102) u124 124)⟩,⟨Z702,Z2541,(R (R Z4086 u76 76) u102 102),(R (R Z6223 u82 82) u116 116)⟩,⟨Z1167,(R u90 Z3009 90),(R (R Z4663 u106 106) u120 120),(R Z6942 u110 110)⟩,⟨(R u22 Z1514 22),Z3357,(R (R Z5000 u76 76) u124 124),(R Z7230 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7279 u82 82) u110 110),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u127 (R u79 Z1589 79) 127),Z3489,(R (R Z5048 u76 76) u120 120)⟩,⟨(R u1 Z426 1),(R Z2212 u44 44),Z3767,(R (R (R Z5799 u102 102) u106 106) u120 120)⟩,⟨(R u15 Z760 15),(R u113 Z2732 113),(R Z4338 u103 103),(R (R Z6703 u54 54) u116 116)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R u127 Z3153 127),(R (R (R Z4745 u72 72) u76 76) u107 107),(R (R Z6999 u54 54) u98 98)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7430 u110 110),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u113 (R u65 Z1705 65) 113),Z3555,(R (R Z5159 u102 102) u107 107)⟩,⟨(R u90 Z491 90),Z2365,Z3861,(R Z5955 u68 68)⟩,⟨(R u84 Z950 84),(R u63 Z2815 63),(R Z4522 u103 103),(R Z6781 u68 68)⟩,⟨Z1401,(R (R Z3224 u110 110) u128 128),(R (R (R Z4874 u72 72) u102 102) u124 124),Z7070⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7641 u54 54),(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1918 u102 102) u103 103),Z3620,(R Z5601 u106 106)⟩,⟨(R u79 Z645 79),(R u113 Z2526 113),Z3886,(R Z6087 u110 110)⟩,⟨(R u22 Z1093 22),(R u113 Z2955 113),(R (R Z4610 u102 102) u120 120),(R Z6909 u82 82)⟩,⟨Z1492,(R u63 Z3266 63),(R (R Z4964 u76 76) u124 124),(R Z7177 u82 82)⟩⟩,⟨⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z7755 u98 98) u110 110),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,Z2104,Z3697,(R (R Z5718 u102 102) u106 106)⟩,⟨(R (R Z720 u80 80) u110 110),(R u49 Z2549 49),(R Z4104 u76 76),(R Z6459 u99 99)⟩,⟨Z1235,(R u63 Z3025 63),(R Z4692 u107 107),Z6959⟩,⟨(R Z1523 u26 26),Z3395,(R (R Z5005 u76 76) u106 106),(R (R Z7236 u54 54) u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12310 ok12310)
