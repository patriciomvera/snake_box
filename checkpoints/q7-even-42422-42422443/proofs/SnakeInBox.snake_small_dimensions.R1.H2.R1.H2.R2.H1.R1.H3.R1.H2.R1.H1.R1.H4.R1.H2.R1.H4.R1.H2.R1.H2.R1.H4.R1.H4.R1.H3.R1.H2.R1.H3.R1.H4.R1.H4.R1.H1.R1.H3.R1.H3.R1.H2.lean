import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s34742 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 7231970434992514236436) (lf 57349)) (node (lf 8117414157133615890572) (lf 981884785264377910) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1908935) (lf 918836583665713204) (lf 1908935) (lf 1908935)) (node (lf 16577781927) (lf 891817741928415288) (lf 16577781927) (lf 16577781927))) (node (node (lf 13745036271621) (lf 3408225) (lf 1062952873400696868) (lf 13745036271621)) (node (lf 12416508041) (lf 1008926176385433690) (lf 12416508041) (lf 12416508041)) (node (lf 12322848423038629232654) (lf 1135030259722092640) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657395039200706664) (lf 990902981514461258) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3422724115) (lf 10939170832) (lf 8707773023381373927466) (lf 3422724115)) (node (lf 4094107701) (lf 1008926169741606928) (lf 4094107701) (lf 4094107701)) (node (lf 1117015867454570648) (lf 1004418175020449804) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389615675) (lf 7231952413996934955016) (lf 8389615675) (lf 8389615675))) (node (node (lf 119309428007063) (lf 107212853608476) (lf 8707773033276978577468) (lf 119309428007063)) (node (lf 138001260109979) (lf 1134992876326256668) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 14496292900) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 8560117989505461846028) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1138823) (lf 3178809) (lf 972892978165727252) (lf 1138823)) (node (lf 1269903) (lf 981891933633462330) (lf 1269903) (lf 1269903)) (node (lf 58829979623499) (lf 117655261069364) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040041) (lf 1004411581171810364) (lf 2040041) (lf 2040041))) (node (node (lf 5033271307) (lf 3195245) (lf 1044946171204288548) (lf 5033271307)) (node (lf 1400973) (lf 138551552344176) (lf 1400973) (lf 1400973)) (node (lf 1843405) (lf 1004393985495842824) (lf 1843405) (lf 1843405)) (node (lf 8389599347) (lf 120960775348316) (lf 8389599347) (lf 8389599347))) (node (node (lf 29139004465171) (lf 10939662352) (lf 8560172053591711318066) (lf 29139004465171)) (node (lf 11437512781245968695318) (lf 1008889885857529880) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 138003407855819) (lf 1004400583371014164) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 8707745983091911983112) (lf 2072701) (lf 2072701))) (node (node (lf 1946378259) (lf 117658683621422) (lf 8117477227315245695044) (lf 1946378259)) (node (lf 11658900734477227950108) (lf 8265123215508996046876) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 9445746397716005191840) (lf 882796792805621798) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227907) (lf 8117477196528920117260) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 1062940778772611108) (lf 2483134469)) (node (lf 6509830169) (lf 1008918473160097827) (lf 6509830169) (lf 6509830169)) (node (lf 51132458688581) (lf 9150503894947532996662) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250155) (lf 118760409915460) (lf 16846250155) (lf 16846250155))) (node (node (lf 42332338626571) (lf 3187075) (lf 972878685722312742) (lf 42332338626571)) (node (lf 32439284441139) (lf 837755296490422288) (lf 32439284441139) (lf 32439284441139)) (node (lf 680005) (lf 990896930509520904) (lf 680005) (lf 680005)) (node (lf 8121147447) (lf 6789032397843495747592) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677910035) (lf 963859940656201752) (lf 8707709980683172020280) (lf 1677910035)) (node (lf 31339772813337) (lf 9150404799263056248856) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241869853) (lf 1004418175557320724) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606910140) (lf 6567707499954620760076) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698111115) (lf 102265520603188) (lf 1062968272603676742) (lf 14698111115)) (node (lf 565315) (lf 1008906378532012078) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 891817740988891178) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 882786895388770324) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 1044932977064558628) (lf 4764803079)) (node (lf 1315079680977813508) (lf 1008919579315667022) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 130305886871749) (lf 9298122895628379537484) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 1004418178912763974) (lf 15906676941) (lf 15906676941))) (node (node (lf 5301739535) (lf 112161125400643) (lf 8707854085975643488294) (lf 5301739535)) (node (lf 133603213598867) (lf 123151745187856) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116066455) (lf 860285394758287372) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 846751500763168776) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 819744752848519196) (lf 1062968271664152632) (lf 14429905047)) (node (lf 33539064487979) (lf 85765397004316) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977949) (lf 122607492284452) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 1062926485121433612) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 123158389325876) (lf 1062970472834891868) (lf 121506572230805)) (node (lf 56630687948871) (lf 1117005965339246638) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676933) (lf 1004410480989077554) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 6936741465019331723284) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548869) (lf 3359023) (lf 972880883537641492) (lf 548869)) (node (lf 221207) (lf 107214598438966) (lf 221207) (lf 221207)) (node (lf 1777861) (lf 1135009369000722484) (lf 1777861) (lf 1777861)) (node (lf 66528037642343) (lf 1004418177973239864) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1188963496369373188) (lf 3514795) (lf 118760409694244) (lf 1188963496369373188)) (node (lf 1908873) (lf 1117012567442522202) (lf 1908873) (lf 1908873)) (node (lf 16040714443) (lf 12818571300) (lf 16040714443) (lf 16040714443)) (node (lf 942163) (lf 1062972121162809418) (lf 942163) (lf 942163))) (node (node (lf 5570256915) (lf 102265520603152) (lf 7231952437086679138354) (lf 5570256915)) (node (lf 4094074917) (lf 702645107840745496) (lf 4094074917) (lf 4094074917)) (node (lf 51133398212635) (lf 990868890211549196) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 7231970428395444469768) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094446217) (lf 1135014318951071772) (lf 990910677894529084) (lf 101715094446217)) (node (lf 9224227824150619963546) (lf 8264979100320919928860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 122610311200804) (lf 1827031) (lf 1827031)) (node (lf 1056889) (lf 972880883000770572) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1204363) (lf 3440955) (lf 990910675210174484) (lf 1204363)) (node (lf 1564823) (lf 107214866874426) (lf 1564823) (lf 1564823)) (node (lf 99740291233316286277107722) (lf 1117012562409111604) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742763) (lf 118760075132988) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3285391) (lf 1044950569250865188) (lf 9597722763)) (node (lf 1548429) (lf 83565970915344) (lf 1548429) (lf 1548429)) (node (lf 7718232147) (lf 882810539452432392) (lf 7718232147) (lf 7718232147)) (node (lf 1024121) (lf 127558315868264) (lf 1024121) (lf 1024121))) (node (node (lf 3556974613) (lf 138549404860432) (lf 972888582132416562) (lf 3556974613)) (node (lf 135802102669479) (lf 819738698689445912) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 1004406080929234964) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067517) (lf 972888579313844232) (lf 8658067517) (lf 8658067517))) (node (node (lf 6107127827) (lf 123151745138723) (lf 8117513256112264724548) (lf 6107127827)) (node (lf 16980091037) (lf 1134992876326748188) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 1004413778718703654) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 8117513225325939146764) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 882798990016725028) (lf 4630814725)) (node (lf 10805813401) (lf 112157702848547) (lf 10805813401) (lf 10805813401)) (node (lf 51132458688525) (lf 9298276005921082507318) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930667) (lf 1004423676336767044) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 8707709970787567370278) (lf 9887580933094851559428)) (node (lf 63225475784723) (lf 1134992876326060048) (lf 63225475784723) (lf 63225475784723)) (node (lf 761877) (lf 1062954524547579912) (lf 761877) (lf 761877)) (node (lf 7986798647) (lf 972854494452875272) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691175955) (lf 1008913529116033048) (lf 972885284000137272) (lf 3691175955)) (node (lf 66524279136281) (lf 918817894384107544) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321741) (lf 990873288258060308) (lf 6510321741) (lf 6510321741)) (node (lf 1153060608667254972) (lf 8559955859918876213260) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 33537319477261) (lf 112161125400628) (lf 1044953874362597450) (lf 33537319477261)) (node (lf 1614019) (lf 927843783054671918) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1004418177033715754) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 118757188206612) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 891813885987192868) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 1135020366734786638) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14832738501) (lf 9150593979034708475980) (lf 14832738501) (lf 14832738501)) (node (lf 7584211047) (lf 990900782491205702) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 119857706909763) (lf 972875387455815722) (lf 13892706443)) (node (lf 1089973376418857106) (lf 1116992771199516688) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798002144061472918) (lf 1004403881369075724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775325369) (lf 990866690986508296) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 31337759301641) (lf 918820090991108124) (lf 7453367414664683094076) (lf 31337759301641)) (node (lf 32439015923739) (lf 1008892084880785436) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218701) (lf 103360468844580) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056431) (lf 6789167508031340363788) (lf 2056431) (lf 2056431))) (node (node (lf 103914654638229) (lf 136347495333923) (lf 103914654638229) (lf 103914654638229)) (node (lf 12027736550504384708614) (lf 123152819290158) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 945860937054306354) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 7231925398996240449556) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 7748515297854340235284) (lf 155659)) (node (lf 778263) (lf 1135014320695902262) (lf 778263) (lf 778263)) (node (lf 14564237449) (lf 112157702848564) (lf 14564237449) (lf 14564237449)) (node (lf 1621361844068098150) (lf 990893079467360312) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 10268778629) (lf 3228003) (lf 909835981346619428) (lf 10268778629)) (node (lf 58827831894059) (lf 123158389456992) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714383) (lf 630578720997998600) (lf 16040714383) (lf 16040714383)) (node (lf 8255332403) (lf 1004423677276291154) (lf 8255332403) (lf 8255332403))) (node (node (lf 12013707411) (lf 113260637044752) (lf 7231970451485188653106) (lf 12013707411)) (node (lf 1499191) (lf 7600761203478323494936) (lf 1499191) (lf 1499191)) (node (lf 104575551798932480008470554) (lf 1062926485121916940) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599003) (lf 972880882732335112) (lf 16980599003) (lf 16980599003))) (node (node (lf 119309428072601) (lf 13086654510) (lf 8707854098070271393852) (lf 119309428072601)) (node (lf 4094124061) (lf 7896125283639350624284) (lf 4094124061) (lf 4094124061)) (node (lf 12987084341976450695200) (lf 129757338239012) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 7453367388276404027404) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597587) (lf 3350935) (lf 765703198936973348) (lf 1597587)) (node (lf 8191210140627507527822) (lf 1135009369000796218) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 1135030259721961524) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 891820484734795844) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3482023) (lf 1044956066809085988) (lf 11476787339)) (node (lf 129754989936780) (lf 918817891967762448) (lf 129754989936780) (lf 129754989936780)) (node (lf 133605361344659) (lf 1004411577682149384) (lf 133605361344659) (lf 133605361344659)) (node (lf 991285) (lf 1044956072647655516) (lf 991285) (lf 991285))) (node (node (lf 86321931657349) (lf 107212584632344) (lf 990910677223440434) (lf 86321931657349)) (node (lf 135801968320663) (lf 981868287690702872) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 891817739512496148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 8560235080896750436360) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85232590957988797898440714) (lf 10939662382) (lf 1044953873959944260) (lf 85232590957988797898440714)) (node (lf 4094107681) (lf 113254932578350) (lf 4094107681) (lf 4094107681)) (node (lf 1876163) (lf 122610043371558) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 8560280119092047478796) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 1044928579017981988) (lf 10000375941)) (node (lf 1335331) (lf 1117004868713644108) (lf 1335331) (lf 1335331)) (node (lf 59928551661581) (lf 9150566947541339553850) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 1062957277017636932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10537246853) (lf 3408255) (lf 972886382303821862) (lf 10537246853)) (node (lf 92484965266054652776169490) (lf 136347495284752) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12617996332616565440534) (lf 666609717040283660) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130775) (lf 6567707497755597504520) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893331) (lf 1116999920173121560) (lf 972886383511781432) (lf 10268893331)) (node (lf 8120639513) (lf 8265123213309972791320) (lf 8120639513) (lf 8120639513)) (node (lf 53332555702301) (lf 1062954525352886292) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007735) (lf 846753699786424332) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 113262784528436) (lf 8707908148962381332554) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 1135009369000722478) (lf 1613893) (lf 1613893)) (node (lf 893029) (lf 1062954526829281322) (lf 893029) (lf 893029)) (node (lf 3490073) (lf 6567788569145960087572) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 990893079265738788) (lf 11208351879)) (node (lf 10847144907794593103878) (lf 1008923977362178134) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832738445) (lf 9298276018015710412876) (lf 14832738445) (lf 14832738445)) (node (lf 16040943823) (lf 1044943972181205062) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143082815497) (lf 136350381572163) (lf 8560118005998136262698) (lf 18143082815497)) (node (lf 3825639475) (lf 963882476215304208) (lf 3825639475) (lf 3825639475)) (node (lf 123709622509721) (lf 882810539720867852) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153058410315186360) (lf 6789203534629336137736) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10330428896601853558792) (lf 927831143905607708) (lf 8560172059089269456956) (lf 10330428896601853558792)) (node (lf 11585104750433446281242) (lf 819740897712701468) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1135030266232520908) (lf 122608700391460) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2023647) (lf 972875385442549772) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 138546787147828) (lf 121506572181645) (lf 121506572181645)) (node (lf 13893165191) (lf 138546787516462) (lf 13893165191) (lf 13893165191)) (node (lf 7986798631) (lf 1044940128856637490) (lf 7986798631) (lf 7986798631)) (node (lf 3326245) (lf 8707664924895688933396) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 972886381095862292) (lf 1138821)) (node (lf 1319055) (lf 927848738104918074) (lf 1319055) (lf 1319055)) (node (lf 1044953874094915720) (lf 113257214492724) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1908967) (lf 1062972119954849848) (lf 1908967) (lf 1908967))) (node (node (lf 1138699) (lf 3211625) (lf 1044943972181000228) (lf 1138699)) (node (lf 12550758539) (lf 1135030264486920288) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 1004384089891045384) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 1062964973599031378) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 119857706909712) (lf 8707709977384637136946) (lf 12013756563)) (node (lf 65424767508503) (lf 83566373748760) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003542139091) (lf 1004393986301149204) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 7748515291257270468616) (lf 16846250203) (lf 16846250203))) (node (node (lf 7969822186296669536392) (lf 107214866432046) (lf 8117459212916736180292) (lf 7969822186296669536392)) (node (lf 4094074909) (lf 9150503880653881835548) (lf 4094074909) (lf 4094074909)) (node (lf 17248821469) (lf 1004403883113906214) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 8560172032700990390284) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 891803990382395428) (lf 1409359877)) (node (lf 270365) (lf 927853678659469379) (lf 270365) (lf 270365)) (node (lf 8634004080183119200394) (lf 7527109351664846848054) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 1004413780731969604) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3252619) (lf 6789203551122010554406) (lf 13624500363)) (node (lf 1360147563759878182) (lf 83570400100368) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1089990970752647314) (lf 1004418174752014344) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936103172049240116) (lf 1062977062656868447) (lf 13724936103172049240116) (lf 13724936103172049240116))) (node (node (lf 83572884127876) (lf 837759151089598488) (lf 7231970454783723536440) (lf 83572884127876)) (node (lf 9076653869361651826838) (lf 1134990677303001112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 909808494965243924) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653533) (lf 1062968268442927112) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698127515) (lf 138549404860462) (lf 8707908145663846449220) (lf 14698127515)) (node (lf 1441222253529727008) (lf 7516618798) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1892547) (lf 1004406082405629994) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 765693303332306964) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3293515) (lf 891810587452260388) (lf 1105927)) (node (lf 417827) (lf 963883583041880142) (lf 417827) (lf 417827)) (node (lf 14832738507) (lf 8043708269816829296716) (lf 14832738507) (lf 14832738507)) (node (lf 13429788191944845590604) (lf 909835982755938374) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1171471) (lf 10939293712) (lf 972892979373686822) (lf 1171471)) (node (lf 92487031319406406267060242) (lf 112155286732816) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 135804250415315) (lf 122604942032908) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 972858892499451912) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 107212853067804) (lf 972892980581646392) (lf 12282159251)) (node (lf 136901614297241) (lf 9298167903037351002136) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389369885) (lf 122606686879780) (lf 8389369885) (lf 8389369885)) (node (lf 909407) (lf 945832893064970252) (lf 909407) (lf 909407))) (node (node (lf 85837127663780156267462668) (lf 119859854393396) (lf 8560280157574954451026) (lf 85837127663780156267462668)) (node (lf 13758931077) (lf 1117004865827602478) (lf 13758931077) (lf 13758931077)) (node (lf 827429) (lf 860290894866645042) (lf 827429) (lf 827429)) (node (lf 3473693) (lf 7748380189865518874644) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 909830483788398628) (lf 13356032135)) (node (lf 1035927981061849222) (lf 1117010368419266646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 1008926170815397978) (lf 130305886822541) (lf 130305886822541)) (node (lf 70926084186217) (lf 1004418179181199434) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224996691971784712) (lf 107212584452112) (lf 8560136020396645777450) (lf 1224996691971784712)) (node (lf 29140480991253) (lf 1117004865827602448) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950553) (lf 1004411577950584844) (lf 16711950553) (lf 16711950553)) (node (lf 1153058409375531192) (lf 972875385174114312) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 101715094462613) (lf 981891931620196380) (lf 8117459208518689669180) (lf 101715094462613)) (node (lf 138001394393267) (lf 963856087936040988) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135028616763637916) (lf 122609103093796) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 9445859000902036996286) (lf 7231952416195958210572) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 918834390481076278) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 1008906378532012084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 1004406083345154104) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 7748461254658811691028) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3260715) (lf 7305757411287486660628) (lf 90117)) (node (lf 270363) (lf 981891933365026870) (lf 270363) (lf 270363)) (node (lf 1630345) (lf 1008908577555300404) (lf 1630345) (lf 1630345)) (node (lf 15503777959) (lf 1004411580903374904) (lf 15503777959) (lf 15503777959))) (node (node (lf 9739988966106397196292) (lf 3440993) (lf 891820483057057828) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 119857707090010) (lf 15637733513) (lf 15637733513)) (node (lf 12322920488879339945998) (lf 9298276029010826690656) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 1044946177043005514) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 13086654480) (lf 990910676686569514) (lf 5570207763)) (node (lf 3825639461) (lf 1117015860944044048) (lf 3825639461) (lf 3825639461)) (node (lf 1794139) (lf 118760074739724) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 972878683709046792) (lf 8255332443) (lf 8255332443))) (node (node (lf 88520954912905) (lf 1116982328255512604) (lf 972892980850081852) (lf 88520954912905)) (node (lf 7010609527555859234970) (lf 7527091322972686172188) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 14967046180) (lf 778319) (lf 778319)) (node (lf 1056893) (lf 8707691942095406694412) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1204359) (lf 3277113) (lf 8117513229723985657876) (lf 1204359)) (node (lf 1564827) (lf 1008908582051905594) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385855918146) (lf 1135024762163740724) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925227) (lf 1004413780195098684) (lf 1925227) (lf 1925227))) (node (node (lf 2885902347) (lf 3244397) (lf 1062960569982205988) (lf 2885902347)) (node (lf 1941675) (lf 1135043456478969976) (lf 1941675) (lf 1941675)) (node (lf 15034073292) (lf 860280996443275272) (lf 15034073292) (lf 15034073292)) (node (lf 991347) (lf 122610312216668) (lf 991347) (lf 991347))) (node (node (lf 1946329107) (lf 13087146000) (lf 7453376416366379712562) (lf 1946329107)) (node (lf 11437512781245968597014) (lf 83570400280600) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 120410684874907) (lf 1004403881905946644) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615725) (lf 7453376393276635529224) (lf 8389615725) (lf 8389615725))) (node (node (lf 3959660571) (lf 117660831105070) (lf 8560199085085080240196) (lf 3959660571)) (node (lf 12685107357) (lf 9298140883638609985564) (lf 12685107357) (lf 12685107357)) (node (lf 843877) (lf 1004410480183771174) (lf 843877) (lf 843877)) (node (lf 3252619) (lf 8560199054298754662412) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 801734195516096548) (lf 4630618117)) (node (lf 270353) (lf 1008918477656555596) (lf 270353) (lf 270353)) (node (lf 59928551710789) (lf 9150593966940080570422) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 122610043617348) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559941) (lf 3219847) (lf 7231970444888118886438) (lf 15944059559941)) (node (lf 30240126951443) (lf 918820090991050768) (lf 30240126951443) (lf 30240126951443)) (node (lf 5570600981) (lf 990866691188293640) (lf 5570600981) (lf 5570600981)) (node (lf 7986896983) (lf 6936606350433440595976) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677910023) (lf 963877532842246168) (lf 7305793459875714990136) (lf 1677910023)) (node (lf 66524279136309) (lf 9297996766251510611992) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 118760074805268) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606779068) (lf 6789068428839538032652) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698373275) (lf 102259078152244) (lf 972892981789605962) (lf 14698373275)) (node (lf 581699) (lf 1116992771199516718) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1004411579963850794) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 891794094777729044) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3457359) (lf 1062947375842476068) (lf 4764852231)) (node (lf 1315106070263537698) (lf 113260637323342) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 130306960629963) (lf 8265123241897275113548) (lf 130306960629963) (lf 130306960629963)) (node (lf 16980484301) (lf 118760544919622) (lf 16980484301) (lf 16980484301))) (node (node (lf 3154239499) (lf 113260637044803) (lf 6789203553321033809962) (lf 3154239499)) (node (lf 837769598262853778) (lf 7516618768) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061571270) (lf 801717705861644300) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295481) (lf 882780298319003656) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 7896026202252887867526) (lf 878301993364799516) (lf 8707854095871248138296) (lf 7896026202252887867526)) (node (lf 67624059232307) (lf 837755296490569756) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103053766861) (lf 105015708942372) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105567) (lf 6567788564747913576460) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230797) (lf 10939662388) (lf 1062977069904658536) (lf 121506572230797)) (node (lf 12027736550504854511682) (lf 1135020364117164078) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 129757943210180) (lf 891817741525762098) (lf 129757943210180) (lf 129757943210180)) (node (lf 3490079) (lf 972870987932844052) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 90119) (lf 3457327) (lf 8117414150532183326740) (lf 90119)) (node (lf 221199) (lf 1116992774085738550) (lf 221199) (lf 221199)) (node (lf 1908933) (lf 927853678659469364) (lf 1908933) (lf 1908933)) (node (lf 66528037642341) (lf 118760075100216) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10268778631) (lf 3539297) (lf 990899676335603748) (lf 10268778631)) (node (lf 127555698213000) (lf 1135026963804553306) (lf 127555698213000) (lf 127555698213000)) (node (lf 13893197967) (lf 107764958093380) (lf 13893197967) (lf 13893197967)) (node (lf 942131) (lf 118761350226002) (lf 942131) (lf 942131))) (node (node (lf 5570453523) (lf 107214866432016) (lf 972878686527619122) (lf 5570453523)) (node (lf 4094074901) (lf 702645108243398680) (lf 4094074901) (lf 4094074901)) (node (lf 67626072694859) (lf 1004423672578670604) (lf 67626072694859) (lf 67626072694859)) (node (lf 114248065300118170422165562) (lf 7305757404690416893960) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 119307280490633) (lf 3490037795) (lf 1044953873423073340) (lf 119307280490633)) (node (lf 9224227823600260169882) (lf 837755300114546716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 127556167467044) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 8117414146134136815628) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335435) (lf 3506491) (lf 1044953870738718740) (lf 1335435)) (node (lf 1826967) (lf 1116994973108994106) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 1135026961187029044) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960491) (lf 990895278490615868) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403029131) (lf 3375473) (lf 120960775323684) (lf 10403029131)) (node (lf 1941693) (lf 83566373568528) (lf 1941693) (lf 1941693)) (node (lf 5839151123) (lf 882780300131205128) (lf 5839151123) (lf 5839151123)) (node (lf 8389599285) (lf 129756869156972) (lf 8389599285) (lf 8389599285))) (node (node (lf 3557007381) (lf 138551552344080) (lf 8117477217419641045042) (lf 3557007381)) (node (lf 135802102669463) (lf 837753097467363352) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191345281055680184474) (lf 882810540257738772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389501021) (lf 8560199052099731406856) (lf 8389501021) (lf 8389501021))) (node (node (lf 3959644171) (lf 123156241842222) (lf 8560235113882099269700) (lf 3959644171)) (node (lf 138551150198940) (lf 100059182432302) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892581) (lf 945860936248999974) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 990910674673303564) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 909820588183601188) (lf 9463472261)) (node (lf 15100813469) (lf 112161125695564) (lf 15100813469) (lf 15100813469)) (node (lf 59928551710733) (lf 8043699252721969889338) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722712141) (lf 1044942878508122180) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9887797105876965343236) (lf 3506557) (lf 7748515307749944885286) (lf 9887797105876965343236)) (node (lf 32439284424723) (lf 3490037776) (lf 32439284424723) (lf 32439284424723)) (node (lf 565269) (lf 1062924286098661384) (lf 565269) (lf 565269)) (node (lf 7986667575) (lf 8117197971152999383048) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659603) (lf 89620399128600) (lf 8117450199120411656248) (lf 5838659603)) (node (lf 3825639449) (lf 9150503878454858579992) (lf 3825639449) (lf 3825639449)) (node (lf 8389402717) (lf 1004423673115541524) (lf 8389402717) (lf 8389402717)) (node (lf 1056891) (lf 747674506507878412) (lf 1056891) (lf 1056891))) (node (node (lf 33537050976269) (lf 112155286855732) (lf 1062968272872112202) (lf 33537050976269)) (node (lf 1630403) (lf 1008908577555300398) (lf 1630403) (lf 1630403)) (node (lf 860261) (lf 118760074985514) (lf 860261) (lf 860261)) (node (lf 3522833) (lf 990873288056274964) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 909828284765110308) (lf 10134560903)) (node (lf 1368103) (lf 981902377450422358) (lf 1368103) (lf 1368103)) (node (lf 15906480325) (lf 9298167931624653324364) (lf 15906480325) (lf 15906480325)) (node (lf 7584211023) (lf 990900776048754758) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 123156241842243) (lf 6936804527508742930474) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 1008908577555300368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 860290892316508172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956054201) (lf 1062924286098178056) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 31337759285257) (lf 918823944650850332) (lf 7748515319844572790844) (lf 31337759285257)) (node (lf 67623924949035) (lf 85769423536156) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890863261) (lf 122608163455012) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056415) (lf 6789203536828359393292) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682645) (lf 136347495456820) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768159698950) (lf 1117015860944044078) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 118760075051058) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 7305712375291212873748) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3195187) (lf 972885281584218132) (lf 548883)) (node (lf 10551960966120767406094) (lf 918836589504331834) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1908953) (lf 1117004865827602484) (lf 1908953) (lf 1908953)) (node (lf 1621361844068098148) (lf 1044940129259290680) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 10268778629) (lf 3309923) (lf 945864778902454308) (lf 10268778629)) (node (lf 10994520702000933650442) (lf 1117015863829921888) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405532717255) (lf 1004379691844468744) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 1044950575089516626) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 113262784528400) (lf 972880885550907442) (lf 14161191059)) (node (lf 31339772796967) (lf 8264843990133075312664) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 105013292859412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 8117414143935113560072) (lf 16980598971) (lf 16980598971))) (node (node (lf 6789122479188201341064) (lf 100066497314862) (lf 8707908141265799938108) (lf 6789122479188201341064)) (node (lf 8389107771) (lf 8043699236229295472668) (lf 8389107771) (lf 8389107771)) (node (lf 12987084341976450695200) (lf 860285396503117862) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 7748515293456293724172) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 828753594659684388) (lf 7158066364012550996100)) (node (lf 1318945) (lf 1135014320964337722) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 136347495825460) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 1004411581708681284) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3506545) (lf 1062970465587003428) (lf 13624270987)) (node (lf 25841409253391) (lf 927825091356721168) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970954113218) (lf 909832137216704520) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1024101) (lf 1062970471157170268) (lf 1024101) (lf 1024101))) (node (node (lf 702645114753925252) (lf 89620398637080) (lf 1044953872751984690) (lf 702645114753925252)) (node (lf 7010591510958326464662) (lf 1008889885857579032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 891794096455729172) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 8707809033486695284744) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361555) (lf 13087146030) (lf 1062968272469459012) (lf 10537361555)) (node (lf 8657543225) (lf 117653515960366) (lf 8657543225) (lf 8657543225)) (node (lf 1876131) (lf 1044940128051331110) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 8707854071681992327180) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 828760191729549348) (lf 13221601413)) (node (lf 303139) (lf 1117004870861127756) (lf 303139) (lf 303139)) (node (lf 59929625468941) (lf 9298140900131284402234) (lf 59929625468941) (lf 59929625468941)) (node (lf 110016824881924623630630988) (lf 1062957271447494724) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13758472325) (lf 3473791) (lf 8117459196424061763622) (lf 13758472325)) (node (lf 92487031319406406334308386) (lf 138546786975760) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12618104422856248672278) (lf 1004384090159480844) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 6936642379230459625480) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893319) (lf 1134996726496591896) (lf 972888582535069752) (lf 10268893319)) (node (lf 11511308765289750364184) (lf 9298140881439586730008) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 68725987057693) (lf 1062930883168428052) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 882782497342259212) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 117658683621428) (lf 990910679370924114) (lf 85837127537679366701088780)) (node (lf 6778626117) (lf 927853678659469358) (lf 6778626117) (lf 6778626117)) (node (lf 7315693637) (lf 1062972119015325738) (lf 7315693637) (lf 7315693637)) (node (lf 3244315) (lf 6936723450620822208532) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 1044936275599491108) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 117658683834454) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906480269) (lf 8265123242996786741326) (lf 15906480269) (lf 15906480269)) (node (lf 16040911055) (lf 1062958376529264710) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035172900632860393480) (lf 83565232717840) (lf 8707691958588081111082) (lf 10035172900632860393480)) (node (lf 33538661834789) (lf 981896874993221648) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711885015) (lf 882782499154460684) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315055288) (lf 6936777487219280986120) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10330428900450345598984) (lf 927848736091652124) (lf 8707746011679214305340) (lf 10330428900450345598984)) (node (lf 11585104750433446215706) (lf 837755296490618908) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1008927827197264028) (lf 108864469516324) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2023615) (lf 8117369110137863028748) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730837) (lf 138551552344116) (lf 121508719730837) (lf 121508719730837)) (node (lf 15503909063) (lf 1135043453861691438) (lf 15503909063) (lf 15503909063)) (node (lf 6912794663) (lf 1062954527366152242) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 6936804515414115024916) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 972888580119150612) (lf 1204357)) (node (lf 1564833) (lf 963872585778118714) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 1117005965339246644) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 882810542942093372) (lf 16712016101) (lf 16712016101))) (node (node (lf 1006739467) (lf 3309929) (lf 945866977925742628) (lf 1006739467)) (node (lf 15772115115) (lf 136350381572208) (lf 15772115115) (lf 15772115115)) (node (lf 1695949) (lf 105012487553032) (lf 1695949) (lf 1695949)) (node (lf 16846315699) (lf 1062964968028889170) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 119859854393360) (lf 7305793456577180106802) (lf 14161240211)) (node (lf 30239992635415) (lf 837753097467314200) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439131) (lf 860280997248581652) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 972885280778911752) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969822190145161576584) (lf 112161125400622) (lf 8560181070686570725444) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 9298077833243826683932) (lf 8389107765) (lf 8389107765)) (node (lf 15101304993) (lf 846767995786592294) (lf 15101304993) (lf 15101304993)) (node (lf 3187075) (lf 8707745985290935238668) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 118758396182564) (lf 2483101701)) (node (lf 6509830173) (lf 963882483530252364) (lf 6509830173) (lf 6509830173)) (node (lf 8634058123378647646346) (lf 7600977392753112088630) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943819) (lf 945863686705791044) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 6936777503711955402790) (lf 7453250302387237781643)) (node (lf 1360147563759878158) (lf 1116976278524854288) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 8929206034056095482002) (lf 118760074706952) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 5460866824533992112136) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 918823944382414872) (lf 7748479288848530505784) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 7527091320773662916632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 1004413777510744084) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224522429) (lf 8707854069482969071624) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627475) (lf 138551552344110) (lf 972888583474593862) (lf 12550627475)) (node (lf 175930450870304) (lf 136347495333934) (lf 175930450870304) (lf 175930450870304)) (node (lf 1990891) (lf 882810541734133802) (lf 1990891) (lf 1990891)) (node (lf 3178765) (lf 801722100888141844) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3342667) (lf 909824986230177828) (lf 1006706695)) (node (lf 1368227) (lf 981897979403911246) (lf 1368227) (lf 1368227)) (node (lf 15906480331) (lf 927853680941187148) (lf 15906480331) (lf 15906480331)) (node (lf 16980484331) (lf 1004413780866187334) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973579) (lf 107212852977692) (lf 990910676418134054) (lf 1140973579)) (node (lf 102816619585683) (lf 113254932578320) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 1004393985764278284) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 8707529810309797806088) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 89620667072540) (lf 8117513249515194957880) (lf 14429642899)) (node (lf 16711622809) (lf 1116976278525575192) (lf 16711622809) (lf 16711622809)) (node (lf 68725718491165) (lf 105014769303588) (lf 68725718491165) (lf 68725718491165)) (node (lf 14093889000144529899614) (lf 118756651335692) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 85837127663781805736230924) (lf 123151745187875) (lf 8707854110164899299410) (lf 85837127663781805736230924)) (node (lf 15369543813) (lf 1135019264605519918) (lf 15369543813) (lf 15369543813)) (node (lf 6778560549) (lf 846774592856358962) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 972868788909555732) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 118759872757796) (lf 7305658333200028598407)) (node (lf 1515687) (lf 1135024764781297750) (lf 1515687) (lf 1515687)) (node (lf 8707854107422429315212) (lf 9298167939321234718810) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171752) (lf 118760813355082) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971768328) (lf 89620666875920) (lf 7453367404769078444074) (lf 1224996691971768328)) (node (lf 3557187621) (lf 1135019264605519888) (lf 3557187621) (lf 3557187621)) (node (lf 15101272217) (lf 909832137485139980) (lf 15101272217) (lf 15101272217)) (node (lf 2056315) (lf 8117369107938839773192) (lf 2056315) (lf 2056315))) (node (node (lf 119307280507029) (lf 1008895937198424092) (lf 972888582803505212) (lf 119307280507029)) (node (lf 138001394393259) (lf 1008892084880834588) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232406172) (lf 115461539381284) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2105473) (lf 7453313345080875483148) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939732) (lf 918841538581725238) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630405) (lf 100063074762804) (lf 1630405) (lf 1630405)) (node (lf 16040911047) (lf 882810542673657912) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 972878684514353172) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 7453331363877431509012) (lf 155653)) (node (lf 270359) (lf 1008913531129298998) (lf 270359) (lf 270359)) (node (lf 15638143175) (lf 102262098051124) (lf 15638143175) (lf 15638143175)) (node (lf 9076870068535266164902) (lf 1004413779926663224) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9739988966106397196292) (lf 3473761) (lf 909834881834975268) (lf 9739988966106397196292)) (node (lf 1515657) (lf 119859854573658) (lf 1515657) (lf 1515657)) (node (lf 12322920488879339913230) (lf 1135043453861691504) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 974963) (lf 1062960575552520266) (lf 974963) (lf 974963))) (node (node (lf 3422740499) (lf 100066497314832) (lf 1044953872215113770) (lf 3422740499)) (node (lf 3825639445) (lf 1135030259721961488) (lf 3825639445) (lf 3825639445)) (node (lf 51133398278219) (lf 118756651819020) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 8117396129536604045320) (lf 8255332411) (lf 8255332411))) (node (node (lf 101715631349909) (lf 1116999920441557020) (lf 8117513251714218213436) (lf 101715631349909)) (node (lf 9224227824150620029098) (lf 9297978754052024352796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 120959097602084) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 7231970430594467725324) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335431) (lf 3359035) (lf 8560235087493820203028) (lf 1335431)) (node (lf 1826971) (lf 1008913531397734458) (lf 1826971) (lf 1826971)) (node (lf 99739700883462732043010058) (lf 1008926169741606964) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255283307) (lf 945860937725395004) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033385995) (lf 3309933) (lf 118761349333028) (lf 5033385995)) (node (lf 12684976269) (lf 1135043458626453624) (lf 12684976269) (lf 12684976269)) (node (lf 1728595) (lf 860285394489851912) (lf 1728595) (lf 1728595)) (node (lf 8121114677) (lf 127557845901416) (lf 8121114677) (lf 8121114677))) (node (node (lf 29139004497941) (lf 136350381572112) (lf 972886383109128242) (lf 29139004497941)) (node (lf 101717107957911) (lf 1116976278525034520) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855771) (lf 860290892853379092) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732019261) (lf 972886380290555912) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107144219) (lf 119857706909742) (lf 8707773037675025088580) (lf 6107144219)) (node (lf 16980091067) (lf 9150593952646429409308) (lf 16980091067) (lf 16980091067)) (node (lf 876647) (lf 891817740720455718) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 8707773006888699510796) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 828755793682972708) (lf 2483200005)) (node (lf 6509830161) (lf 1008918473160097859) (lf 6509830161) (lf 6509830161)) (node (lf 42336231399437) (lf 9298167919530025418806) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 990899682979577924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42332338626565) (lf 3244411) (lf 7305757421183091310630) (lf 42332338626565)) (node (lf 63225610018867) (lf 927827290380009488) (lf 63225610018867) (lf 63225610018867)) (node (lf 679957) (lf 1044940126038065160) (lf 679957) (lf 679957)) (node (lf 7986896951) (lf 7231754255613330292744) (lf 7986896951) (lf 7986896951))) (node (node (lf 3691192343) (lf 981874339165716504) (lf 7453367412465659838520) (lf 3691192343)) (node (lf 3825655833) (lf 8043699234030272217112) (lf 3825655833) (lf 3825655833)) (node (lf 51133398229021) (lf 118757188689940) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872513899808129212) (lf 6936642381429482881036) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8043618171440365453450) (lf 107214866432052) (lf 8117513259410799607882) (lf 8043618171440365453450)) (node (lf 614467) (lf 1135007169977434158) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 909832139498405930) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 909808493555646484) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617434119) (lf 3490127) (lf 846777889042399268) (lf 2617434119)) (node (lf 1315106069256880132) (lf 113262784806990) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 121509793849485) (lf 9298140910026889052236) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135037413930598604) (lf 118760544133190) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3154239495) (lf 117660831105059) (lf 6936777505910978658346) (lf 3154239495)) (node (lf 1089973376620322978) (lf 136347495333904) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191327264458147414166) (lf 860288693293219852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121032761) (lf 945830694041714696) (lf 8121032761) (lf 8121032761))) (node (node (lf 1253401) (lf 837759151358033948) (lf 8707908139066776682552) (lf 1253401)) (node (lf 33539064422427) (lf 918820090991198236) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733389981) (lf 122607894986788) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105535) (lf 6936723446222775697420) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730843) (lf 7516741684) (lf 8707908158857985982556) (lf 121508719730843)) (node (lf 12027664488512300269574) (lf 1008923970718318638) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892455) (lf 1004411580500721714) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 6789203541226405904404) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155655) (lf 3506479) (lf 8560136008302017871892) (lf 155655)) (node (lf 778267) (lf 1116999922186387510) (lf 778267) (lf 778267)) (node (lf 1613961) (lf 981896874993221684) (lf 1613961) (lf 1613961)) (node (lf 1621357445551800420) (lf 122610043519032) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10268778631) (lf 3162467) (lf 1044942872669356068) (lf 10268778631)) (node (lf 1400875) (lf 1135026965952036954) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 14497079391) (lf 16040714439) (lf 16040714439)) (node (lf 7986896979) (lf 118761349439570) (lf 7986896979) (lf 7986896979))) (node (node (lf 10134659219) (lf 112161125400592) (lf 8117396152626348228658) (lf 10134659219)) (node (lf 3557072917) (lf 6715317487938654404632) (lf 3557072917) (lf 3557072917)) (node (lf 67626072694811) (lf 1044940126306500620) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599027) (lf 7453331357280361742344) (lf 16980599027) (lf 16980599027))) (node (node (lf 119309428007061) (lf 10939170862) (lf 1062968271932588092) (lf 119309428007061)) (node (lf 1548349) (lf 9297996768450533867548) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 127558314950692) (lf 1843297) (lf 1843297)) (node (lf 1056881) (lf 8560136003903971360780) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1597579) (lf 3244349) (lf 1062968269248233492) (lf 1597579)) (node (lf 1564815) (lf 1116999922454822970) (lf 1564815) (lf 1564815)) (node (lf 120410416455883) (lf 123152819290164) (lf 120410416455883) (lf 120410416455883)) (node (lf 8255266891) (lf 1062954528037240892) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476770955) (lf 3408241) (lf 127557845188644) (lf 11476770955)) (node (lf 1941645) (lf 819738698689216528) (lf 1941645) (lf 1941645)) (node (lf 7718264915) (lf 1004410478170505224) (lf 7718264915) (lf 7718264915)) (node (lf 991333) (lf 129756868477023) (lf 991333) (lf 991333))) (node (node (lf 83417800140907063963435012) (lf 878287699444989976) (lf 8560199075189475590194) (lf 83417800140907063963435012)) (node (lf 100617327796375) (lf 918817891967991832) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 882786897200971796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389500989) (lf 972892977360420872) (lf 8389500989) (lf 8389500989))) (node (node (lf 6107127819) (lf 123151745310766) (lf 8707809066472044118084) (lf 6107127819)) (node (lf 1564859) (lf 102258474123310) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 1004418176765280294) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 1044953870201847820) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 118758664650788) (lf 10000343173)) (node (lf 15100813465) (lf 112157702848579) (lf 15100813465) (lf 15100813465)) (node (lf 59929625468997) (lf 9298077849736501100602) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930661) (lf 1044942872669577284) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887797112474035109892) (lf 3359103) (lf 8560172046994641551398) (lf 9887797112474035109892)) (node (lf 63225878470707) (lf 102258474074128) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 1062972116733624328) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 8707493781512778776584) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838659591) (lf 107212585173016) (lf 8560172056890246201400) (lf 5838659591)) (node (lf 8120639541) (lf 9298077831044803428376) (lf 8120639541) (lf 8120639541)) (node (lf 6510321693) (lf 1044940126843371540) (lf 6510321693) (lf 6510321693)) (node (lf 1056887) (lf 801717702841630732) (lf 1056887) (lf 1056887))) (node (node (lf 51129237020685) (lf 112163272884276) (lf 8560280153176907939914) (lf 51129237020685)) (node (lf 1663171) (lf 102262098051118) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1004423674591936554) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 1044916484390027284) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 945857082320945188) (lf 11208302727)) (node (lf 30239724199943) (lf 981902379597906006) (lf 30239724199943) (lf 30239724199943)) (node (lf 13758931085) (lf 1117004865827897420) (lf 13758931085) (lf 13758931085)) (node (lf 7584210991) (lf 1004423676470984774) (lf 7584210991) (lf 7584210991))) (node (node (lf 113259295359110) (lf 10939662403) (lf 7231952432688632627242) (lf 113259295359110)) (node (lf 33538930286643) (lf 1116994970222805008) (lf 33538930286643) (lf 33538930286643)) (node (lf 15101272279) (lf 846753702135431180) (lf 15101272279) (lf 15101272279)) (node (lf 136904835801273) (lf 6789167505832317108232) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10330320810210796666888) (lf 918820090991370268) (lf 972885284268572732) (lf 10330320810210796666888)) (node (lf 67623924883483) (lf 1116978477548290076) (lf 67623924883483) (lf 67623924883483)) (node (lf 139103322218653) (lf 107764957872164) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056383) (lf 6936777489418304241676) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682637) (lf 138546787024931) (lf 121506840682637) (lf 121506840682637)) (node (lf 14430101703) (lf 1135030259721961518) (lf 14430101703) (lf 14430101703)) (node (lf 7449927719) (lf 122610043469874) (lf 7449927719) (lf 7449927719)) (node (lf 3260709) (lf 972875385979420692) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 8117450179329202356244) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 918841538850160698) (lf 1319067) (lf 1319067)) (node (lf 1777801) (lf 1135019264605519924) (lf 1777801) (lf 1777801)) (node (lf 16712016103) (lf 1062954527768805432) (lf 16712016103) (lf 16712016103))) (node (node (lf 1122437) (lf 3342691) (lf 118760543928356) (lf 1122437)) (node (lf 10994736874783047434250) (lf 1117015865977405536) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 860268901815189512) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 1044950569250971730) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 117658683621392) (lf 8117414167024857743410) (lf 12013723795)) (node (lf 31339772698647) (lf 702645112269930520) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357895706) (lf 122605478903828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 8707709954294892953608) (lf 16846315739) (lf 16846315739))) (node (node (lf 7969714099905612644488) (lf 107214597963822) (lf 7453376426261984362564) (lf 7969714099905612644488)) (node (lf 33539064504349) (lf 8265060165114212745244) (lf 33539064504349) (lf 33539064504349)) (node (lf 1585337444088922144) (lf 1004400584578973734) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018081) (lf 972885281047347212) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3408193) (lf 846767993437601828) (lf 1089541)) (node (lf 2214830105) (lf 927853678659469347) (lf 2214830105) (lf 2214830105)) (node (lf 8634058124478226456770) (lf 138546787516468) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846266603) (lf 909834889686761540) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3539313) (lf 1062977062656868388) (lf 11476885643)) (node (lf 61026049810471) (lf 981868287690473488) (lf 61026049810471) (lf 61026049810471)) (node (lf 981902380672499858) (lf 1004413776705437704) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389435445) (lf 1062970465587028060) (lf 8389435445) (lf 8389435445))) (node (node (lf 702645114753925252) (lf 819744752580083736) (lf 1062968271261499442) (lf 702645114753925252)) (node (lf 9076653869361651925158) (lf 83570400329752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 1004411578487455764) (lf 6510321755) (lf 6510321755)) (node (lf 139105067180253) (lf 990910674404868104) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361547) (lf 136350381572142) (lf 8560280149878373056580) (lf 10537361547)) (node (lf 175925887434784) (lf 119852807651374) (lf 175925887434784) (lf 175925887434784)) (node (lf 1925351) (lf 1062972118746890278) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 8707908114877520871436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 846774590507466788) (lf 13221666949)) (node (lf 319523) (lf 1135019267223158860) (lf 319523) (lf 319523)) (node (lf 12249124504285601153092) (lf 9298167921729048674362) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429788193594314408036) (lf 1062972120760156228) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13758603405) (lf 3506559) (lf 8707755006783841157158) (lf 13758603405)) (node (lf 92487031301390908245950482) (lf 100059182432272) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248573974) (lf 105012755988492) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880279) (lf 7231790284410349322248) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282175639) (lf 1135014318682636312) (lf 8117477220718175928376) (lf 12282175639)) (node (lf 12416639129) (lf 1008889886931681304) (lf 12416639129) (lf 12416639129)) (node (lf 8389369933) (lf 1062972117538930708) (lf 8389369933) (lf 8389369933)) (node (lf 974959) (lf 891789696731217932) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 117660831105076) (lf 1044953874899468370) (lf 85837127663781805736280084)) (node (lf 11953940561512599404548) (lf 1008918473160097838) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693605) (lf 860288695843356722) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 7231871355800711905300) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 1062950674377408548) (lf 11208417415)) (node (lf 12282290311) (lf 117660831318102) (lf 12282290311) (lf 12282290311)) (node (lf 130306960629957) (lf 9298276019115222040654) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877774) (lf 1062958370959122502) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1224988445433233416) (lf 89620398407696) (lf 7231970447087142141994) (lf 1224988445433233416)) (node (lf 33538661834773) (lf 1008918473160097808) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564384921) (lf 1004410478438940684) (lf 14564384921) (lf 14564384921)) (node (lf 1121531562716496056) (lf 7231925392399170682888) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10330428900450345582600) (lf 963877533110681628) (lf 7453376421863937851452) (lf 10330428900450345582600)) (node (lf 103916399648939) (lf 918820090991247388) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520860) (lf 122608834625572) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 8707664920497642422284) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730829) (lf 837769597188259894) (lf 121508719730829) (lf 121508719730829)) (node (lf 14430036103) (lf 837769590141796404) (lf 14430036103) (lf 14430036103)) (node (lf 16040927463) (lf 860290895269298232) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 7231952420594004721684) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 8117477200926966628372) (lf 1335429)) (node (lf 1826977) (lf 963877535123947578) (lf 1826977) (lf 1826977)) (node (lf 50033081294923) (lf 1135020364117164084) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016101) (lf 882808887433527356) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812045835) (lf 3342697) (lf 118760812396580) (lf 1812045835)) (node (lf 1053944578863022218) (lf 136352529055856) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101190349) (lf 122604673597448) (lf 15101190349) (lf 15101190349)) (node (lf 16309182643) (lf 1062972121699680338) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 123156241842192) (lf 972885283597484082) (lf 14161436819)) (node (lf 65424633258023) (lf 918817891967942680) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 1004396185324437524) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 8117450172732132589576) (lf 16846119099) (lf 16846119099))) (node (node (lf 7969822190145161560200) (lf 112163272884270) (lf 7748542345840383574084) (lf 7969822190145161560200)) (node (lf 8389107741) (lf 7896134290838605381660) (lf 8389107741) (lf 8389107741)) (node (lf 17248821465) (lf 1004406082137194534) (lf 17248821465) (lf 17248821465)) (node (lf 3195139) (lf 972886380558991372) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 990883183660941348) (lf 4630585349)) (node (lf 2214797329) (lf 981896879892283468) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 7896125297933001785398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 945863680263340100) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3449251) (lf 8707664934791293583398) (lf 1155085)) (node (lf 1360147563759845390) (lf 1134990677302771728) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 6241804357) (lf 118756383383560) (lf 6241804357) (lf 6241804357)) (node (lf 8121147495) (lf 630578717038575624) (lf 8121147495) (lf 8121147495))) (node (node (lf 85772108734596) (lf 918841536568459288) (lf 972880885953560632) (lf 85772108734596)) (node (lf 1515577) (lf 8264961083723387158552) (lf 1515577) (lf 1515577)) (node (lf 6241869901) (lf 945860935041040404) (lf 6241869901) (lf 6241869901)) (node (lf 139104127525053) (lf 666609713080860684) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698111123) (lf 100066497314868) (lf 972892981521170502) (lf 14698111123)) (node (lf 175930450837536) (lf 138546787024942) (lf 175930450837536) (lf 175930450837536)) (node (lf 1925315) (lf 882798991828877354) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 828743699055018004) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3391821) (lf 118759201587236) (lf 1543577607)) (node (lf 1400995) (lf 981897981551394894) (lf 1400995) (lf 1400995)) (node (lf 13758980237) (lf 9298086866831360507980) (lf 13758980237) (lf 13758980237)) (node (lf 15906726093) (lf 945864786217418822) (lf 15906726093) (lf 15906726093))) (node (node (lf 1140973575) (lf 89620667195420) (lf 1044953871946678310) (lf 1140973575)) (node (lf 133603213631667) (lf 117653515960336) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 860280996711710732) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 801715503818375176) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 85766403686428) (lf 990910677626093624) (lf 12282159239)) (node (lf 136351858475160) (lf 1134990677303492632) (lf 136351858475160) (lf 136351858475160)) (node (lf 123709890977997) (lf 122606955348004) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105595) (lf 990868890009763852) (lf 2105595) (lf 2105595))) (node (node (lf 86322065875085) (lf 123156241842228) (lf 8707908153360427843666) (lf 86322065875085)) (node (lf 1026932878448541828) (lf 963883575726948398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 1004406082942500914) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 8707610881700160389140) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3318163) (lf 990895278289027108) (lf 1122313)) (node (lf 1368201) (lf 1135024766928781398) (lf 1368201) (lf 1368201)) (node (lf 1695823) (lf 9298276025712291807322) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 118760812568650) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1204243) (lf 107212852920336) (lf 972885283060613162) (lf 1204243)) (node (lf 3557187605) (lf 981897974504865808) (lf 3557187605) (lf 3557187605)) (node (lf 136904298930329) (lf 909804096918732812) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389615731) (lf 8707664918298619166728) (lf 8389615731) (lf 8389615731))) (node (node (lf 101715094462601) (lf 1008913529384468508) (lf 8117477222917199183932) (lf 101715094462601)) (node (lf 102816351084699) (lf 85769423585308) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 122609640030244) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 972878683977482252) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615939724) (lf 927848737836482614) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14564253893) (lf 1116992771199516724) (lf 14564253893) (lf 14564253893)) (node (lf 16040911015) (lf 882806688410271800) (lf 16040911015) (lf 16040911015)) (node (lf 3162411) (lf 8117396136133673811988) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 7748479269057321205780) (lf 286725)) (node (lf 270351) (lf 100066497790006) (lf 270351) (lf 270351)) (node (lf 14564253833) (lf 1116994970222805044) (lf 14564253833) (lf 14564253833)) (node (lf 1908841) (lf 945860937456959544) (lf 1908841) (lf 1908841))) (node (node (lf 1188959098322862084) (lf 3490145) (lf 945863679390810148) (lf 1188959098322862084)) (node (lf 1908921) (lf 1117012565295038554) (lf 1908921) (lf 1908921)) (node (lf 13893198023) (lf 105013293342740) (lf 13893198023) (lf 13893198023)) (node (lf 1007731) (lf 1062960569982378058) (lf 1007731) (lf 1007731))) (node (node (lf 3422773267) (lf 107214597963792) (lf 6936804531906789441586) (lf 3422773267)) (node (lf 33538661720085) (lf 1135043453861691408) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626206978123) (lf 122610043158540) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255266875) (lf 8707691939896383438856) (lf 8255266875) (lf 8255266875))) (node (node (lf 119307817394325) (lf 1134996726765027356) (lf 8560235109484052758588) (lf 119307817394325)) (node (lf 9224227824150620029082) (lf 7527109337371195686940) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 120952655151140) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 7453331359479384997900) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597575) (lf 3391803) (lf 8707809040083765051412) (lf 1597575)) (node (lf 1237135) (lf 102265521045562) (lf 1237135) (lf 1237135)) (node (lf 99740291179273090748661770) (lf 119854284357684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 1004418178241675324) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3342701) (lf 990907372917112868) (lf 5033517067)) (node (lf 15906201741) (lf 702645106632753168) (lf 15906201741) (lf 15906201741)) (node (lf 6107619411) (lf 860288693024784392) (lf 6107619411) (lf 6107619411)) (node (lf 1024115) (lf 127557845188703) (lf 1024115) (lf 1024115))) (node (node (lf 1946361877) (lf 136352529055760) (lf 8117459203021131530290) (lf 1946361877)) (node (lf 135802102669491) (lf 1134990677302951960) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407790235) (lf 846758100181942292) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067565) (lf 7748542312855034740744) (lf 8658067565) (lf 8658067565))) (node (node (lf 3959644179) (lf 119859854393390) (lf 972892981386952772) (lf 3959644179)) (node (lf 139100906021021) (lf 9298167905236374257692) (lf 139100906021021) (lf 139100906021021)) (node (lf 942183) (lf 1004411579695415334) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 972892977628856332) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 846770192460890148) (lf 4630683653)) (node (lf 794657) (lf 1008918479804039244) (lf 794657) (lf 794657)) (node (lf 59929625469003) (lf 1116992771199991862) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 990899676537126980) (lf 1941613) (lf 1941613))) (node (node (lf 42333143965709) (lf 3391869) (lf 972880884745601062) (lf 42333143965709)) (node (lf 63225878454323) (lf 1008892084880637968) (lf 63225878454323) (lf 63225878454323)) (node (lf 761925) (lf 1044909887320743944) (lf 761925) (lf 761925)) (node (lf 7986798679) (lf 7748263089678137262088) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838675991) (lf 981891931351760920) (lf 7748515317645549535288) (lf 5838675991)) (node (lf 8120639543) (lf 8265060162915189489688) (lf 8120639543) (lf 8120639543)) (node (lf 68725718605853) (lf 122610043224084) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548160517701820) (lf 972858892767887372) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1286173) (lf 112155286732835) (lf 990910678834053194) (lf 1286173)) (node (lf 680003) (lf 918836583665713198) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1004413778987139114) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 945837291111481364) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 882806686598234148) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 1117005970372755534) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871693) (lf 1008918474234003532) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 122610043633734) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 119859854393379) (lf 7231925411090868355114) (lf 5301985295)) (node (lf 1089971177395601554) (lf 138546787024912) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061571222) (lf 828739303625916428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259417144) (lf 118756382900232) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13745439023113) (lf 878304192388087836) (lf 7305793462074738245692) (lf 13745439023113)) (node (lf 67624059232299) (lf 927827290380156956) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103053766813) (lf 105015977410596) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 972868788372684812) (lf 2056439) (lf 2056439))) (node (node (lf 88521223348365) (lf 13087146036) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736546106338197510) (lf 1135026961187029038) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986815079) (lf 909832140035276850) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 6936777493816350752788) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3522863) (lf 8707709960891962720276) (lf 548871)) (node (lf 188431) (lf 1135007172595253302) (lf 188431) (lf 188431)) (node (lf 15638143173) (lf 1008918473160097844) (lf 15638143173) (lf 15638143173)) (node (lf 1621361843598311524) (lf 990896933730746424) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1122439) (lf 3195235) (lf 1062957271447273508) (lf 1122439)) (node (lf 32438747488267) (lf 123156241973344) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893165199) (lf 860264503768612872) (lf 13893165199) (lf 13893165199)) (node (lf 7986896947) (lf 122610043732050) (lf 7986896947) (lf 7986896947))) (node (node (lf 10403094675) (lf 112163272884240) (lf 8707691962986127622194) (lf 10403094675)) (node (lf 93089501971846011145191444) (lf 7526974227183351070744) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 104576584825608357357961290) (lf 1062954524816015372) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599019) (lf 7748479262460251439112) (lf 16980599019) (lf 16980599019))) (node (node (lf 119307817394313) (lf 4496719918) (lf 8560280145480326545468) (lf 119307817394313)) (node (lf 4094124085) (lf 7600977378459460927516) (lf 4094124085) (lf 4094124085)) (node (lf 1585337444088922204) (lf 129755190755364) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1056865) (lf 8707709956493916209164) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1335443) (lf 3277117) (lf 8707908119275567382548) (lf 1335443)) (node (lf 1826959) (lf 1135009371618508858) (lf 1826959) (lf 1826959)) (node (lf 129207314784459) (lf 1117015860944044084) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255266859) (lf 891820491177246788) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624254603) (lf 3457393) (lf 129756868476964) (lf 13624254603)) (node (lf 15906349197) (lf 837753097467133968) (lf 15906349197) (lf 15906349197)) (node (lf 63227757748243) (lf 891817738707189768) (lf 63227757748243) (lf 63227757748243)) (node (lf 8120999989) (lf 129757339123820) (lf 8120999989) (lf 8120999989))) (node (node (lf 86321931657363) (lf 89620398587928) (lf 972892980178993202) (lf 86321931657363)) (node (lf 135801968418983) (lf 927825091356950552) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 1004410478975811604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389369917) (lf 8117513223126915891208) (lf 8389369917) (lf 8389369917))) (node (node (lf 6107389979) (lf 123158389325870) (lf 990910678431400004) (lf 6107389979)) (node (lf 1564855) (lf 112155286732846) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 118760074952742) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 1062968268711362572) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 990885382684229668) (lf 13221568645)) (node (lf 123156108116120) (lf 112163273179212) (lf 123156108116120) (lf 123156108116120)) (node (lf 51132458639373) (lf 8265123232001670463546) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722662989) (lf 1044957722250641476) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10537246859) (lf 3383707) (lf 8707745999584586399782) (lf 10537246859)) (node (lf 63225878437907) (lf 123151745138704) (lf 63225878437907) (lf 63225878437907)) (node (lf 12618104422856248672326) (lf 860268902083624972) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130791) (lf 666607514057605128) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 1116982327987077144) (lf 8707746009480191049784) (lf 5838921751)) (node (lf 66524279119897) (lf 9150512885654113337368) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057741) (lf 1044957719029415956) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056879) (lf 828739301008506892) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569869) (lf 113260637044788) (lf 8707854105766852788298) (lf 51131384569869)) (node (lf 1728707) (lf 1116994970222805038) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1044940128319766570) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 1062930883167944724) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 118759604289572) (lf 13355786375)) (node (lf 56628540203047) (lf 1008923975214694486) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906611405) (lf 1135019264605814860) (lf 15906611405) (lf 15906611405)) (node (lf 7449731119) (lf 1044943978019749958) (lf 7449731119) (lf 7449731119))) (node (node (lf 9346855575561) (lf 136352529055779) (lf 972878685990748202) (lf 9346855575561)) (node (lf 31339638579237) (lf 927853678659469328) (lf 31339638579237) (lf 31339638579237)) (node (lf 136904298930391) (lf 1004406080392364044) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315186392) (lf 6936741458422261956616) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10330428900450345598996) (lf 918841536836894748) (lf 8117450201319434911804) (lf 10330428900450345598996)) (node (lf 11584825526706189451290) (lf 1134992876326207516) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 139103053652125) (lf 107758515421220) (lf 139103053652125) (lf 139103053652125)) (node (lf 2023663) (lf 7231925394598193938444) (lf 2023663) (lf 2023663))) (node (node (lf 103914386137229) (lf 138549404860468) (lf 103914386137229) (lf 103914386137229)) (node (lf 15503843527) (lf 136347495825454) (lf 15503843527) (lf 15503843527)) (node (lf 7986798663) (lf 990896933328093234) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 8560090972305744085012) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 8560172037099036901396) (lf 1106053)) (node (lf 1319063) (lf 927843788759089210) (lf 1319063) (lf 1319063)) (node (lf 1908873) (lf 981897974504865844) (lf 1908873) (lf 1908873)) (node (lf 16712016103) (lf 1062950674377728056) (lf 16712016103) (lf 16712016103))) (node (node (lf 1253513) (lf 3178857) (lf 990900775847247908) (lf 1253513)) (node (lf 10994736881380117200906) (lf 1135030262339436640) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 666607518017028104) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 1044957723190165586) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 117660831105040) (lf 8560136024794692288562) (lf 14161207443)) (node (lf 65424767508519) (lf 9150287705672744402968) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 860278798225293332) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 7453367386077380771848) (lf 16846315707) (lf 16846315707))) (node (node (lf 7969822190145161576596) (lf 102265520603182) (lf 7748524331441874059332) (lf 7969822190145161576596)) (node (lf 68723570860061) (lf 918820093407363100) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101305049) (lf 860288695038050342) (lf 15101305049) (lf 15101305049)) (node (lf 141304157634784) (lf 8117450174931155845132) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 872488965) (lf 3440961) (lf 882796790993436708) (lf 872488965)) (node (lf 2214830097) (lf 927853684363739212) (lf 2214830097) (lf 2214830097)) (node (lf 8043708269824413548682) (lf 1135043453861691444) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726091) (lf 909834883244310596) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 3277173) (lf 6936741474914936373286) (lf 13624369291)) (node (lf 1360112928808026126) (lf 1008889885857349648) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1089988771729391762) (lf 945830694914506760) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1024053) (lf 1062977068226936936) (lf 1024053) (lf 1024053))) (node (node (lf 85772108734610) (lf 878301993096364056) (lf 8560280139982768406578) (lf 85772108734610)) (node (lf 9076653869361651925142) (lf 1116976278525083672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817037) (lf 909832138022010900) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067049149) (lf 1044953869933412360) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550643867) (lf 136352529055790) (lf 8707854102468317904964) (lf 12550643867)) (node (lf 175930450870328) (lf 123151745187886) (lf 175930450870328) (lf 175930450870328)) (node (lf 1990887) (lf 860285396771553322) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 747678904554389524) (lf 3293449) (lf 3293449)))) (node (node (node (lf 882786900221427845) (lf 3244363) (lf 882803388063301668) (lf 882786900221427845)) (node (lf 352291) (lf 1135019269370642508) (lf 352291) (lf 352291)) (node (lf 13758980293) (lf 1135009369001164858) (lf 13758980293) (lf 13758980293)) (node (lf 13429734148749317144652) (lf 909835989198389318) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 918820095354028164) (lf 3539327) (lf 8117477210822571278374) (lf 918820095354028164)) (node (lf 92487031319405306755432466) (lf 102258474123280) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748167) (lf 76972189581324) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 7748299118475156291592) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429659287) (lf 89620667023388) (lf 8707773031077955321912) (lf 14429659287)) (node (lf 16711622839) (lf 9150593950447406153752) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 105014500835364) (lf 6241755165) (lf 6241755165)) (node (lf 974943) (lf 909804095509135372) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280076) (lf 119857706909748) (lf 1062968273408983122) (lf 85837127663781805736280076)) (node (lf 15369609413) (lf 112157702848558) (lf 15369609413) (lf 15369609413)) (node (lf 827461) (lf 1004403883919212594) (lf 827461) (lf 827461)) (node (lf 3391773) (lf 7305658332095684329492) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3440987) (lf 882808885621522468) (lf 13355901063)) (node (lf 15503646887) (lf 1117010366271782998) (lf 15503646887) (lf 15503646887)) (node (lf 121509793800333) (lf 9298167937122211463254) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946281) (lf 1062972120894373958) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224996691971784716) (lf 83567380201488) (lf 7453331375972059414570) (lf 1224996691971784716)) (node (lf 4094074931) (lf 112157702848528) (lf 4094074931) (lf 4094074931)) (node (lf 136903762043033) (lf 891817738975625228) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445854497302006923448) (lf 7453286321284087955464) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 84122774184073) (lf 981874339434151964) (lf 972886383780216892) (lf 84122774184073)) (node (lf 103916399648923) (lf 927827290380206108) (lf 103916399648923) (lf 103916399648923)) (node (lf 9298167940976811278492) (lf 111063492804644) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1958079) (lf 6936804511016068513804) (lf 1958079) (lf 1958079))) (node (node (lf 6936696433977169445004) (lf 878304194132918326) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127008023109831) (lf 918834384642424884) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 846777891391242296) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 7453313349478921994260) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 8560199058696801173524) (lf 1597573)) (node (lf 1269911) (lf 981886984287633466) (lf 1269911) (lf 1269911)) (node (lf 58829174317131) (lf 1008923970718318644) (lf 58829174317131) (lf 58829174317131)) (node (lf 1908965) (lf 891817742196850748) (lf 1908965) (lf 1908965))) (node (node (lf 2885787659) (lf 3178861) (lf 990902974870536228) (lf 2885787659)) (node (lf 1548459) (lf 138549404860528) (lf 1548459) (lf 1548459)) (node (lf 1843407) (lf 860278797419986952) (lf 1843407) (lf 1843407)) (node (lf 1126035163082014898) (lf 120960776134748) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1220629) (lf 123158389325840) (lf 8117450195821876772914) (lf 1220629)) (node (lf 65424633159703) (lf 927825091356901400) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733373595) (lf 860285395295158292) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 8560172030501967134728) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 113262784528430) (lf 972888583340376132) (lf 1269787)) (node (lf 68723570810909) (lf 9150512887853136592924) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101272225) (lf 882810541465698342) (lf 15101272225) (lf 15101272225)) (node (lf 3219847) (lf 972888579582279692) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1044926379994693668) (lf 1409392645)) (node (lf 270361) (lf 981896882039767116) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 918834387058524214) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 1004418178778546244) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559947) (lf 3539321) (lf 6936804525309719674918) (lf 15944059559947)) (node (lf 1466419) (lf 85765396856848) (lf 1466419) (lf 1466419)) (node (lf 761939) (lf 122610043125768) (lf 761939) (lf 761939)) (node (lf 8121147479) (lf 6567671468958578475016) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 927848735823216664) (lf 8117414170323392626744) (lf 1237015)) (node (lf 3825655861) (lf 819738702581776408) (lf 3825655861) (lf 3825655861)) (node (lf 8389369947) (lf 945837291984273428) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606910172) (lf 6124985642184786214924) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550627467) (lf 100060054863924) (lf 1044953874094161990) (lf 12550627467)) (node (lf 1597507) (lf 963870381587218478) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 1004410480452206634) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 846758097832935444) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3359055) (lf 990889780730806308) (lf 2617319431)) (node (lf 1466531) (lf 1008919577168183374) (lf 1466531) (lf 1466531)) (node (lf 121509793849541) (lf 8265105227498765598796) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484325) (lf 945864779774967878) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154255887) (lf 13086654499) (lf 1062968270456193062) (lf 3154255887)) (node (lf 133602945163411) (lf 119852807651344) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211661586583) (lf 765688908842614796) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 828737101985251336) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 107212853116956) (lf 1044953873154637880) (lf 14429642887)) (node (lf 1531963) (lf 9298275989428408090648) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 105015306240036) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 1044912086343516172) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186389) (lf 123151745310772) (lf 1044956074325377116) (lf 103914386186389)) (node (lf 1630279) (lf 1008919572671741998) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 882810542271004722) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 6567806583544469602324) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271623) (lf 3375457) (lf 1044938474622779428) (lf 13745036271623)) (node (lf 1908903) (lf 1008926174237950042) (lf 1908903) (lf 1908903)) (node (lf 43435743043599) (lf 1117015860944175200) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723048) (lf 122610043666506) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1543675923) (lf 13086605328) (lf 8117450191423830261802) (lf 1543675923)) (node (lf 33538930286629) (lf 1117010363385823248) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711884953) (lf 945832893937762316) (lf 16711884953) (lf 16711884953)) (node (lf 8389615707) (lf 6936804508817045258248) (lf 8389615707) (lf 8389615707))) (node (node (lf 119307280507017) (lf 89620667564060) (lf 8560199080687033729084) (lf 119307280507017)) (node (lf 138001260109995) (lf 1116978477548339228) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 14497079332) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 8117396131735627300876) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414155484147122316) (lf 963877534855512118) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1777863) (lf 1135007169977434164) (lf 1777863) (lf 1777863)) (node (lf 16577781959) (lf 1004410481391730744) (lf 16577781959) (lf 16577781959)) (node (lf 3195179) (lf 8707691946493453205524) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p34742 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17a41fd9150a48b16c42d79244a4f31cac2298658a4eb10348a4526f889e1104937406fa4ea458403782ad1ef901be93c927522c217848a4806f005211142279153250f4574924c5b10b5e13049245279a4ea45842e3806f0bc2452481f88470f4e1fbc837927923f540fe1e083d500863df4055903ea4c31cb432c47f3913e2304446406f8b8e16cc2d885ad00de41bc129928722921784027916100664a247fd8045251e09f486085eb0fe61f9c3cd888d0992457493083c50c4e16a2930d15308be4982947c6890d16456408e910aa4c3498421d528980de16cc2d8906f25124a1c8a4804f006603f412985c70b5a0444885868b04c61f9c3cd881105ae0d7c947829d21dd4a3e837825300de16cc2d89289250e452402780330222442c34585c70bc2458413187e70f36044c8ac888d078e18a42d485eb251b09f4860426384a6098a134c253008209a2945c4690af14a262d985b1061a0bec7fd910b009a04440195287a50e0134920528780de16cc2d8928100654a161299283861209a2940c4cb1ff649fe260811322b149f63148656a4f709240cb52798bc241bc024914880df01bc83780492292178493a9160a4ef0f5432c884504cb22e4451406f80de41bc03690c104aa171c13247f384aa171c132906e80df008c02c806f22a249e48a485e122c21f9c3cd888d0fe601b486082550bd20f0c2e385b30b5e09cc188927721de18a42d4868b05ce442a93cc7e70f36212c2f483c30b6216bc1f484cd098212dc8ac527780de45442f487e70f3601643f787a7108e212c1e185c724ea45842f082a70cc245247be83e707aa11f422287ff22a549d63038647081a178a92cc04924b149ce42387a724e31fbc8fd526fa2a602bc7be526d83e249ae02880d6a4d311f424391510bd201841f35261899213148ae851722b149662e391faa4ab41bc02082530b8e16cc2d7845124b2495442c826922163fec184811105d244f41af837521de027c31482970ffa1e6c44f86b70cb1496622883c10b6216bc3f3879b10aa132c26384c11ff645748ac81130972140c28b91530142189c214525584b2171c83782fb04d1494636e8161066d49361298268a4934564922c517097149062658ffaa3e321544608840a133215446087e6a0a3010c12b85db04c940fe1e084cb1ff600a400c8e0b1c1a0f542638043007a45747be8f0303e202a409a9037830605dc11850318b8216bc1eec47707b9363634d871d05d121662ec830d04d1213636e816109cd04f6388852c826f04f400d81368fff0f343ff48138c4e111c32c47ff8c8602e421c47fb8e360e123cfc10f021a08c2000c001249a1e7c01d840924ad1e7e926803d007649423a4c60f001349643f9400181be038406c803b00724934004874900020a8492a400180121d2401d846d10260f2420483fb054200d484a9245000221343fd879f0ffe49246ae8d5b0f55204e01a80d7015a10241fd9095248a21343cf87ff249241323fdd0312072492493092448e9300f401d905124921ffc3cf884d248a420c1ff9088801300ec01c80090e92102c7e6474980120f2401a846d0e920f741e4803b006a177c4098d8d1b1640fc42c87ab83ba079c0678231021a1eaa3a4c03b0002102c84c47478e8e1d743a44009807600f484687fb00111eae12d80d7006607743d547fb807a00ec00092408f57079c8f8400984fe40da003c7ab0ff500060048007000217cc13883e724cf1fe4428c87d10a1499646788aaa4c7230442a5261a4861ffa92fc3c907b949763cd884aa4b7212c92cc8c1112d495e15690aea4ab3ee492487ff0f3e213492283fb1f85494e46087fca4a30ab4847524f805204ea926c037007600f47a9924b88123d6a924c007000618a414a524782ae08c2922c009000248ee2f483e6a14311d41ee48998f3e226242cd23b007600d400480070006177c2f090b50c5211b414a80d7100a02bc3d390a110b2109c21584470a0642c42b985972159490e3cf884ca0a30a848244813854241423fac7f51186204a920c401210542661fd9098a47f109c91ed231100948ee01e803b006e3d4c2058f5ea473196491bc8551182227a91ac8c30fe948ce088813aa4631e9c42c522f91821fca410c7f31182208240ac815245b22e4400522b822604ea914c0fb244f2214912c8b10f8d057e0ad815f0065488e0ae8159006548860a981510065487e38881b90a591ebe06f80f88f5b19b43c5857f01be09142c9887f110a1ebc3d688730f8e22bc28a80f7089619f290ec0b10539486e08882e696830d3419f834b1681486624d83f8a42f085c10f81fca42b06dc16e8382a427484c8a5844522a9484e224844f2289484612481550335483e907915708a24512907c44b088a453a906c45122d1482e3b28763241307840f58230a40f086411081fca40b0c248385203a4063e3c2279190a40711442268f8aa3f7094c13251f984b616dc16e8278a3ef47e48fd91f6a4033db417d8f50a3ff1d943ae8299071147e618091f8a3fb129c51d51fb85e20c0c82a51f7a3ee47e617b830920a547de83282fb220d47d61a5834d12a147ce03891f180ea08c28f7c35502aa06628f6c051027547ae8f591ed006e00ec79e51eda3d63b3c0208ebaa3d700e401f80451d7947a68f48faf089e47828f4c451089a3eaa8f3c2470771) (ReplayFast.packedGroup 6 0x13922d0c5850b4114c62c385308a5b161c296452b8b0e14aa297c5870a5d4c3e1e5930ea5db13d497652d1879e4b42426c5891099080612f8200a4a30ebc928531f83e604da98ec16f2637220c3e7c8bd0f9d4c662a592fa90df2224437481f917a207a98bc1b703ed17e630085f90de142862f090a0a62b093427d819aa627070409e531180da01e420c530f80f2180c1fc530d8afa1e3c2c851ff837e47fa985c78f0a9a049c979929726054c261c89304a60f4c1c26284c120254c1e81084cb234d432e38885670e8512de1e784b69fb34c1c7ec84cb21954c1e26284c11fa94c162a692faa5db055c976530384720e44980c1a303a94bfe26584c523554bf63c3858125f2129c4398875119e232443f886b0b22081426947dd8f0e1534979823b1116075441f87dca5f7091c97352f9835e1c242538512a5ef1c4c1c245958afa16527b3cfdb218e072c7b352f5875e055419948bb917a22ea979c57d047615342c852f18ebe1d9c39f44b78d3a12da977c1b5019e07da976c5890db20fcc27444b7823a12da975c54d0aae31a2974c419090e0fe2973c57d0f1e164446183baa5cb06942538510a5c70f3432185c4a5c3161427d824d0f2616821eec05307b90e1e1d68386a5bf085410f8192a5bb13ec12685a0900f20c440352db843a08ac0c952d9a59a092410f81faa5af044c25c52d5a14a12f484452d38b12161428052d18b0e162425952cf8c0217f43bc42d584b20b52966c24903254b2e1e78113096d4b263898386a58f0f3c25b489b8bd20184307808911361ede43e87b6a4131dcc3b89208a4cb19fc404d26510114b1606f82bc800f17c4347831d0b5209cc003889487130eb41c452c3875a1c4c1c452c1836e07f295fc5cd0c1d0a4e12b809f05253ece12b809f052d3e9620c848d07f13e8690c84189f373e847cd8f9708863eca7cdcfa11f4a11047cd4fa5888e3e867d28fa1089a3e425a0d2530f752ca65a08b29068a0d445fe4b2996822cdc1a38b28a57b1d9c3ae86f6a577055c273523f878a18c491f92b4a573112422291b6a56f085410f8194a56b095c0538296908f21f442352b3842a087c0cd47cd90fa1f32797cf2f09823c72766c44d089e3b3238fc5b50b6e1c7a400c12b03a91f1e122878b0afa19b406f835f10fe221446788b10fbe202446687c7115e4ac415e80f701f219f433f828d0bd6017c04f80370c52172414b8805100221f445c87a511221fdc00a85a904e6052436282130eb6067c37d8388a56319b406f82ba915b1dfc37f86510a861ccc33e88c7119222b22c9c57d0f16164a3d5c0d5019e1eac0388032a55f174401d9284a4c3174493052ad8baa18a412b809f04d20a5492987e6a5574a443c88778a5530f2c2c5858907f14a9e053829490232304408419d8bb2174484741998332085c0ce52a5823a12ea951c79b10854a8601e83d485bf00cc91182df066d4a7e0578436a53b20cc94dc8cf10114a662be859303a64a5e44087d791921f5a94ac15703354a4e932885ea5231c3c38685c4a51f18ec33a5289815e10e2943c20b01ed4a0638885670e8949fe0d28514a4d319b433f5259815e10ea92ac567248b0ea43a3503f8afa091c4518593118720ec443c889110d228e12383bc90ab1c240d7837084031a7408e82e683ff07fc10a82008fe716a43f9865884cf173c133484b8be6019c1f447b3a3f61e9e04387a38fd21e6e46187b280df1e9c037915f0bbe45242ee9161109601bc8af87a3227a1f9c3cd88550bbe45242ee916124aa3df41e085b10b5e4a04260924522b2454c25c86270a0610a405382a521dd1e8e3f587a3114601bc8af85df229217748b085c70e5a40fc32c92450c4e454a81fc06f22be177c8a485dd22c2212e221915300de457c2ef924522911ff602881ef02751e9e037915f0bbe452492c906e80df01bc781906f04a640fc42591530b8e16cc2d787a70bc2458431391fb0fce1fac3cd87a30ffa228c93486591026112c8ae8f7d05420aa4877913d014e0a5c1b0835f221649fc0f88ffb098a0ba408e9158a4ff01bc781903f1096454c3d385e122c2171c83791fb0fd61e8c451862724d219642258f7d054243bc12987e70f361ff40538297055244f41b0910b06be014c21f85b30b5e035c01482e8a4df0594044526980de3c0c837903f0b8e1e9c2f0916123f61fac3d187bd0fce1e6c42a884b22a61cb489e926905523df2934c72b22ba1c8431383c50142112c21480cd0a06071c94547a780de3c0c837903f0b8e47ec937806f1e06452430385e3207e212c8a983c50b8e1fbc3d3884707aa10fc2228441099613049348f7d22ba3fec8ac805103e249fc26f81350336093432f857aa4df45242d885af099613047fd915924fe12da37cc2530fce225c37c526980de181c20c46f98c1e1ac413346f58df21d7c37a503f807641ba425d03f0b6216b442583c1078645248a88457090e10e2425d03f00de3c0c2e385b10b5a49148a4906f08ae10e48fd87e70f36212c934524984ca1faa922c4cb098e13047fd915d22b2044c924503f8b8e00a49229149251240fc9379286a51301bc78180af1efa00dc2e388470f4e1fbc8fd906ea48b01bc78180af1efa00dc05c90ef04ae00a42e385e120de458431491fb0fce1fac3cd87a3111a228c93c915d248a45641e386890b52)) (q (ReplayFast.packedGroup 6 0x4a6c3eb883925620a343c693a927560ef46038647067a1c4c9618745033e085410f859703a6047c0938197166d4ec63cc93af8fce49329d6cc3315ca2dfc60980c7046e1dfc3288bbb2757037c33687caa753068c1c881d6a6bb0e749ae53a7a5fa03da9d2cae516fe4e746098c2f1866154406382372646221491280f701be2eea9d1c0df01ed4e769ce8b7ea7431e04993539d89422b946178237269a27ac4f48c3326ea30dc9ce83912742301a9bac39d26e94e865dd80df0f8e4c8c0e7853b01ee30a43e181c325364b0c9cfc28d25614e765728c2f273708dc2a692e6a7331c041b952478b12491a9cbc783272b0eec9c9c733116e20d29c8c85f0906106c20e8c290e224d6a9c7c131025e00ca9c2c86511214d369a68ae4a6ab13c494a534da70a0ea49a68c1318660e3461b877f0ca2090c9aa534d89424d341d49384a71b1c449c5c1b926a54e26123838d25cd4cd699a867ca69b30dc617838d15ca09149a6538598664e1457253878cda4d9a9c2cb7f046e0e349a4883b0f921f6c9c28c13018e155c9435385a70a1284617538598662dfc3c5823b071a4d249c1c83b110e16529b3c78d26cd4e061059368a6ff1fc4424537d844e064a9bdc709083a14529bcc24d0b414dde0738484a6eb08e42a992e6a6e71c742985371834207529b7c6cb029e13525fec33917f94db60aa8336a67b19ac99e536b81be4da61dd934501ed4d9e9a49365a66e19f2465c6510efe156c0d286ff083a1ccc4658514a6c706bc28a53618432089c0ca535f82aa0ce2943d28703ad4d763c183baa6b706e429753598cd6120a9abc1a50a8e1bfc28a5355877620d441c88b7115e19f43a985550e65232e41888caa6a710b429753518baa4d3e9909249a49219629a6c54b25cd4d2e94d82ba8d03070c38e852e8cf71a043a7867aa69308e49a3c78d07754d163e4883aa6871e3c1dd5341910e203299fc8c3264d4cf60708482a67722bc33f533983ae4a5e94b9326a66f20f445a5335a65616523e8c7d110754cce06c80f8a663069437f932f894e144a996d3272657221c45952fd90be1f0a97cc66f05794ba637f8512a5cb089c0cd52b9916e2202953d3232543489c07c4807900e1f8a94cc14702dd4a163d4887e80d701a40358230a4ff1e943f05229a4524c8a93cc21311211f2e07b867d0f9622d293bc3ed09d148fe07080f8a477047434e82e8a433065490ac017004604ea46bc5d10e651f1e1d687c68f5701443d546f98bae1be246ac3cd25d10b7e1d782de91a70f0493b47ad8a6e1eb2468c6bf25f9001e12a8006919f08ec94c47b380761eca466c57f25c916463c385909193174493c48c78afe4be2462c44b25712306053923e917b0f0495048b98c624a9a458c57f24fd22261e1923a90b3011442c487d8bb24a12133c25304cd0b4612c82d084c3094c130429784ae0a5a14ac257052910ae1e2842a8f5f090c3d74879875e48521f1c3c307c50fa61e183e884e70954139427184aa09c2213c3c5084d0b6612c82d885af096416b42d384b20b4a41fc3cb24310f561e083d487cb0f0c1f243e787860f9a1f5c3c307d514462bf85108a2b15fc28a44838b06120a287c57f0a1d1f4e41f87d2907b20fc41e480f907e203a3e5c83f0f95084e44482128fb722243ed486591122192418c88910f11f2644487c88fa322243e84015906200523f8c8310fe11f0641887c08f7320c43dc48179062205a3d2c87d0f491efe43e87be915f22c445748639162218a405c8b11015206e45e881a90db22f443648b79192231a43ac8c910e92176464885c904f2324413488f919e223a3d4c8cf0f5121ce467887290d3233c434485f919e217a412c8cf10492076467881c915322a445b482f915220ba411c8a910451c2e45c870a836322e40d848579172215a416c8b910591ef645c87bc8fcb23043f2479991821e623adc8d30eb5225646b875a912723443ad489191aa1d6a447c8cd0eb51c2e462870a8b5322442d4488d911e16a23f2c88d0b511f8e44a85a88fc3224c2d442138fc6084a3efc7e104251f4e3f282128f531f7c10941b18fa606c200ac7a900291e963d280148f431e8400a479d8f3a00523ccc79900294a0e12985d125054ca602a925e8a2715fc28944cf8b02133a269c58109a513462c084d089ab160426a44818b061202242c583090910961e2842488530f142144423878a108a993c57d0b21163e2be858ea1430f2485053138b0e4c4a992c24726194bde1d692f6827b161c09e52dd8b0a4b721eec3c907b94aee2c492baa5c7097497152c9875a4b2296bc3cf25ad4c8e122859291471e3c45152b58c624ad294fc3cd253d4a9634e92a4a4b30f3492c53218baa09a26c6c25f1b194a261e6928890970f0c425503180a640c23fdc3ad0ff5487e2b3921e8933162c24c45298b0e14a221ec3cd087910de1e68436886b0f3421a521b84be486a19ac3af06690ce61d7833886770ebc19d44b3879e12ca1c5c3ad07150e161d6838487070eb41c1427984b609e290ec25d24390b8e12f82e285cf097c17344bb879e12ea25ac3cf096913ae2c484ea89d3162427444e78b12139a199c3af06650cde1d7833685d7097c17542e584be0b92174c25f05d10a7612e829c87f30f2c1fc4439879a10e221dc3cd087512e61e784b889c7162427144e58b12) (q (ReplayFast.packedGroup 6 0x8a427492c7075a0ebc1758e63078652846a68c951a26346c68f8d3d0b9e0184129809f0216527c8fd54a19b960f0c04f8cbb294252962048d7ea94301841d683af05d6094ca50925d0f320fa40818101294713349638de8a9431f9ca2991fb05f2173c6f8549f8f4a1fbaa4ec3af2937180c03c8278a933382c3728ea4a92f0ebc21a84370b6a008413c54958c6e4962a0ec0a1283a0332a49c02101ad52463f88262a91f306c0ea548d8bbe4ca2a45c0a10fde52263df80cc87c717a41f154878a2e4962a42c0a70c6210a2a41c0a10199520600d802901ad51fe2cb857aa8fb11441ea547b875a18e48508019053951e63f688a90d7151de23c925ea8eb0eb41d79473823a1a7417554718c6e1992a31cd17019536ce0018005052e205416b4daf872230226d5c09f0199364e1b08d578c523eca64fcd571b56364c17d8c9e9a2f1ef43f54c9f9a2e0a1c64f4d9f832a0d7264fcd171b66518c6cf804904ce1fbc3f487b71132327a6d2c1f123d9327e6cf83af28e20d740b28097193e02240308da507fe36baa38cdb30dc251a46d283ff28df1d943b986eea8c7345ca318db30b9e345c1d7803b04ce1fbc3f487b7113251bc370835d02ca51c2a37c60f0bd251baa38c08900c251be1fd8da4a8db07dc0e5946b96e60e4c5c054658dc20d72a31c285193d365e2f4806107d1345e6cb94651a2e367ca3181d328d61b946d9546b8452086c04b840f0335502e3b287730de1345ea0584cb1a2d51a62f492bea81751946d7818b193e502c0b28d97288e01842028da4a8cf044c09c54659b2e0ebc59494638eca1dcca30c6210de136ae1d683af04024fac6d584c51a2d517e336867ca8bb1c04447545b8f1a4da61219368a8b320f444a5457894e107429e91c4a76b1a6c9da54558e021ccaa29c04504c15146063823703ad513e12681570b421d7c274544d8c0e4f7c20c53b981ce4ee2a25c451202551260ab819490c7091407088630b29511e01d85d90606511604487a32499510e120816f0f9e220c2ca544183861c74296543f8f2a1bcaa1ec795286d4d169a283bca877068c3808370a8730e94961543784961682a1ac245182550ce1228594a8631b2c0a78322a85f154c0eb542d828e1afc2694827904e224aa15c7f10fc550a6335867c8fb322bc3ec54278d820c8aa12c16109d5508e0d981f6a39f3e6c46291a108a2473aa10c11b022e08c28e5d1cb1f5e11148d9541f8a9e154429b8ba2a3d347a48d74c3d828a051c61e541d8a8e10a2a0dc23f07361e0c1a583b8a8330eb40db8230a82f06dc1c447cba3f21f2a9f1c14f27c550569f591f6a827015409c53cda79a0f525fec3a717f94d0e1239342a8231c249b1538d8ac64e32a07c1b72591503619f8ae8a81706340c5828aa81315b4a03c24b2581501612192b10f1a4a6c41983bca80706942a08800a80308dc3bf80c717754c6e447931aa50f08dc3e487db250d4ffe91380f68f8b1f1407b52858afa051c9428594a7fb017c13953fb824a08d40ea53f98dfe1cca415c82b03a936361748d8d0d3a14b29fbc7671b1a0cda0acc1590665218e241886311094fd606a93f387464b029f8c3330dae0ba242ac2c110a94fbe1608370a7db22cc33e53eb82220b8a9f4c16109d14f9e0ab84e8a7cb0f3c1e6852aa7c71b2c19053e1804604ca9efc07d01f120ae3ed882aa7bb19b413592c4a7b7063409b53d980be17ac93f53d782ae49da9eac89911194e9624284830bd24e9421453d3834e0dc29e8c29700be4f3e3d28804a6e304849b853cd8c1e4f2e44c8842a78f1c6c14d8388a76f0eb49db53a7809a01ac0195399a012132c8b652b9a5724c9a9c8c7cf106e0ef29a9c71126a54d360dc856103f940fe9d38482986f09240fe4c3390ea2202614c3bb03ae306e3ed883a9827038407b4c07918214525ddc651275521a6434887f0b291f7e0d187de95cb06cc0da80328fbf0e5c9cc41d395ca090c619878d03a62eea3e5c32d05cd074e9e381d28f8b48943ef41d38f8a2b940e9824b186640fc6098c1b0cda037c3e580bd180e114c224867d2526120a3e5c7cb01ee19443e19391186d301e9a692c103fa301c0cf81b918524eec9bd886190ea21829e3cc3315ca037c81f8c130f8a074c9e38c1b893e306a9e3c66d0ac215b46148c372776194442f931b915619f281fc4a10f8930be331874697fb06dc96149eb8b2a4c6c0ba49e987be12123e2c7c5186e30bc6198ae5048a074c5dd80df278e304c4f480bd01ee48944428549264527a69e5934d242e1524336878b048a15f49a689eb13d24c8c81f92e710fe1f1c19e929b180e4ac4962836704d6223c35d831717f94f2e9a689eb13d214cc2b3932318521f1c60387ad835e1c243d653c78f1609140e3843f278e16529e4c75f0ece1d129e3c66d10fe221494d9225115e4ac49d187af0cfa19fc04f8629006e172406693c58cb24f0e3e088a6a7830a7415847c5985e30cc5728bbb0a9609149a689eb13d24c8c97387c70f894efe3c1839326d14ef636a8778a77710749dcc66f09054ede38b8387276b1a5c3bc53b38cde0aea9d6c60f275322643f453a5a4621f829cec04301992dfe320829c966f1c6c1c447c58726301a0e9cb7f273a304c2ab93a5273a4eb461b879318662b945bf8c13018e08dc9a68bbb01be03dc3e187c5244a) (ReplayFast.packedGroup 6 0x326c01b8cd49af70d846d94d139a2612bc0368e5d1af512be2578e6f00da35ee2368d6c99bb3374a518cfa9ae717a430644af9d2633546c7806d1cde35b4a588d8b193e52746b98d851ab618a422b82230eda11a4297809f04ae17242f4827d04f6326c6b18061095e1ec444b8cc906a2183a257c3c324ba1f943cc83e90d0612bc07e84cd097635ea6c2d4b11b1617247378d6d00da10fca518d77014211a46c2829f1ace073c39880cd2786204a74ccca900c238ba749ce6f00da11ac6b64e73900a1efc6d54e6fa962362c2e6806d087e327ca4e827d07aa210c44c88490f72210492e8d73193601842f4946919920fa43708165099a35fc25085009cc70d846dd406d993e09fc0364e5d809200f464d4e158b760a72709c1f101ad383e04f80a11b76528c71a4e01860649326f8c8510fc1201e3188807256937562638eb299471edc664406d994601b46e0cdc10b9e17346b64dc19c96176c6c5406d994601b464f4d4d8b6a1992698d4911139344e13e8c9e994f0eb41d7811105d51be6a2f880925890a06372946880db01b412c82810df235b2444c47d09451be66c583af1112074c3728d7f1ac60d740c684cb1a250a060368259293a1d941d78773050239bc71780490df21b8437786f1249a1fa444c92bf0982132c2f28e5d1a6209e4089818d002e04e237cd49d075e074c3728e631c020d740c684cb1a610a0637c82811112329c024924d0fde1edc0b284cb1a9a3a940c58cc91989329e1d78b2906ba384a444c7650ee609ec3784281994e0a046e086e1009222249264dc180920ebc1ae8165249a1fbc3db8cc9099632ec0c68c94999301840444ca78bd201243b283af0ee61bc40e9949904fa329c030924d0fce1fbc92e87b707d202242668165165214042cb84c71c1d329e3728ca68df31d943b98e4b0df232a41408dfb0de230e637281d28df317a41d7803b00c249343f787e90f6e2264044860f02ca1b84594835d1bf50966a61825929860b446af82fd05ee344c6b38c390e7a1be2657c16528c930e61d683ab03e61be62638d848d23005c011813880db01b4a6182590d22362c17d8df08d23530ca4e82d11ae6363c6af868b0d210b46a6182fb060609ec6ea42599ada0bec6ef406da93a01b47178e4b1ada17a413e8ca9007649343f488990c1e1b9413d8dfa80db5274749868b251209646b98e7300da0b44a5b8e570fde110c42388bc80db52747398c3900da32bc31494a31b81096694486f91b1e012412c8cc90502385492686e511131fa444c946884b301242f4868b04b20f0403094a5296a49743f283d507ce131c260847d083e3acc74c8e850a2e525a37cd2890d161be4348c27d193632242f4825907821a446bb94a31ab618a444487e0a513362c75b827d198a4a24686845126424dfc45e4e93a99237c4a3a84c11d255326a4e94c91bc651d42608e5ca993531ca3a94c909823a62a64d4750df213046bd46f98092094c2f483c1249a1be43f787e9108e22641ea94690c1a1a8c32587e4a98f52746ef8de31abe37cc0248267207e329613e8ca4a98b40fc8fd54c3875a0ebca60c2e505c616dc0118278a51301249448e83088622f442487f104f649341778e12815b02b414e5289a93a39bc0308049075e53048fd80170fce09e492e9288a98302bca4e8e6f00c2012413d91fb1c261fbc3db8847011222f40b5844d01ae35340f88eb0a51316d42f2928908fa0f9aa5fc09f019552f613e8ca8995f09f4659406d80920f040368259195d30e602483c100da09642218627297a30e4657d4a70fc501b6a4e83af0bca17a413c806d195d52f62218049249a52ee3f7884707a930e61d683af058e0b1461c4e1fa4e60f52168c049293a528c6e0862923f61f9c3f7925310221edc42388bd08a233dc13d82a91c02387c1778361052e002c0088089068a0b42348c03d0bd201841e182590886189c1ea88411092210c92e87e50f721a42a5cc5b504f12226a518d5b0c5200f42f480610786096442887b7108e22241f48089117a11f42668165089a525c6bf8d850a2e165c6bd85010d261b843f2889728d140fe01e87ef108e22f42288443207d52d601d9272a94f1fc48fd503f8bd201843f387ef0fd249743db889911120224043860d047a038433b903ea94b00ec2f48061075e1ec43f388970112099c3078165069e1b841ae8e14a9470eb4a50c64301720a726e8c5e900c2096431491fb0fce1fbc3f4925d0fca1edc348c89911120fa434986910d1e0224306860f0cd650b43c28dc590de2242651cc9f293a0eb41d794a10b56171c2d685af0bbe178413c80590042008c036829d05d6328c1d683af05d60a746e28de31abe37c46db8df3078617a4129803b0c5247ec3f3925d0fca0fa434494a29b8b529c6e284091d4937161e1868b04b20eb414e85e9294a49743f294b51112374423e862708723712a52c7e7294a52de01d82fb04cd52d62f483c324ba1f9444486310c5211f421c8e84994733246578cc51936328c6528629078617a4129868b05f61f943f38262a7ab4f5430754b38c521f92a58c27f193d52be00d925ea943528464f54ad8b9e4eb413347a38f460222a55c7a323f552a62c180e70425529e2048e62a94352741d683af24be005c00c801b006a0154027805304f216d42db85e50c320a742048d030ee6)))) (q (q (ReplayFast.packedGroup 6 0x16242c39464a98b044409c53b38a7e2d6274bc0e72765393e3b58763265207cc2f087409a9f393c6a7949509823a5aa61c23b297b52949934d4f8996353aa5dc7bd0f6952de3c6866b048652d699d83bca9631e2c99194a5a65619faa4ec0cb0f7a1e82413c709104e2152a4bc78d076d4cee99d8838a90f521ca4a84c11a0152562c485872923044c25a54878996334aa32c3cf254933e60f9857499b733e49878cdaa8a7161c2c594258c6e10d2a0ec5850b0e1cf42b853818f2615b4a1b4c298ab6031c11b877f073a4e0461454098e3a070c1c453958f061bfc9ca53ed86aa0ce29dfd3cb0c194a268fc82e684e3019c1384ed19da20bec17e8ece9da33b441868edca4e30d7c6ab52398f7e49c2828c7110a513ace3f38eb18b9e47ea74cc63708713a4e321843a813b0f1c084809d0f3139be0c88181046139762b881b90af5395e2b8857b1c8b06e42984e2f8f1249e2213c0a10c4e109a6f9c1c70af137be2f48de780c20f9a6f1c5eb27f937462f4860e884f112c2134db78ece1d7c3a04d638dba50926afc0a10c4e112c91c8426905b20b43f54d5b874e50226a8c04100763b120dfc299037e0e0a695c10b05e60b5c695924c9a7b48d43f44d258a2e4b5a644c5db00924932056c0ad1912349269bc5d90d16493416a8d2b90221f9a692c2a919e1322605682a91911347e2218d0e9a374d7466ac7a91065333e11c8c289967176c02491fa815b02b470d84cb1a4902b60568cf11913132c6674c878886189c32c42d180da09541d6826f04da1f8c3cc862301320a72056c2ed08f202b469584791bbe040402282f3191601b412a83ad075e0a846dd836113862eb45fa82b3063609b4a2987e70f322b5c0518cb2815b02b42658d1e815b0bcc64384cb0bb6012468d94a305a202b469b8d510c46110c92687eb04ca4982643c2f30bb6012403683ad075e0d849268bad17ea1f9c159831b24a6132c64382ad15ae35441218629052e028c3e242ed88f234f46b38d5f05ee11e46af868b1a7a359c23c8d5f1ada33541768d630542356c1b082871b820f0403683ad175a0ebc5fa831b04de0acc66a8c8904aa0ab46c78ad70c52090c3e28107102d36ce2329486902f0b5c40b87e2917f22fc41e83bc9b0b1e241de4d3d85523352176ccd51abe0aa46b382ed00da0c4c1d683af17ea0d841508d5a9a270eb41d78cf797ea0e445b84cb384861f12652c243277d327e1568740991f48bc13844799192323c265947508f1326e21f80d6991f23246959475098a38ea464c3ad075e4faa056c3ad0159204e036865784d60a2a257c05f011111e62608d3c88cf119ca4a42d1875a18e405640a5898a34aa036cc9f2986195c40980a5095e11e42e7806d193e338423982d1298d195e4098657014a12bc23c85cf00da327ca4e8c8f1936528c22d88c91bc637cc6ef8db7207e414264dc0a5193e530c6f34c8f902612bc32b803b014a11e42e78c9f293a323c4648de31be653146ef4c8f81420f1440984af0cae00ec03e80a508f2173c1298c9f293a191c12c82670fce1fbc3f4925d0f6e211c44c8c9b1bbe38bc6458e9928ea17a41f483e719921e64043860d0c1e38ec0a5866b08fe08f4084878504264fb2409c4af0cae00ec05284790b9e01b421f846b08da115c23488c91be633846f38def0c4e02848fd87e70fde1fac93187bf04ca204a464d4c3193d21c631488c88caf327ca6180a5194a327a052c06d014a11b432b4731a94e229a32bc871014a195c25784790b9e01b421f8c9f293a115c23491fb0e621f9c3f787eb19ee395c73492630f7e09946894813885203342a388128e63327c13e88710cae12bc23c85cf23f61cc464787eb04ca1fbc3df87e724c601b4052846908ae195c25784790b9e10fc6608cb31a27204c313941c8e6312bc32b84790b9e47ec3f582650fce49742f483c300da0294234845710e201841f485811ba2344c74f8e7b1b96204c14f87311c51344e20480a490e321c405284091d5521c6052846b00d902960528657095e11e42e78253193e5274689807d23f61f9c3f787e924ba1edc42388991936322c7178cf11d320f0c2f48cc91c1e0fa4043860f047a051c3cc80ef020e042c3e988712859344e32b84af08f2173c8fd8657095e11e42e7806d087e1fbc42383d5297a327a052c657193e344ca5e8479193e527471785e9191602f425785cf00da10fc03091fb0fce1fbc92e92630f6e0fa41f38cc9010e08f40a380e108e611742388e511c6a39143e286270a1202942144d138cae12bc23c85cf23f612bc23c85cf00da331621f94ba8caf327c13e84af00760104024806d195211b46474479993e09f4a588cc50cae11e46c28e4b193621243f88d13095d361632b846d00d911e625794b100da37042ea84791d6d195ea5886571d6e3614a58806d08d637026c2d4b10cae3adc2578cc5007647eca58806d0fde211c64d846b1c95326e257803b00da10fc1ea4657a96234342578cc5007601b421f85d51936195c74180a11b0a1f9c3f787eb24c61efc42382650852033432c85471d6211a41ea8e4a9b0b12bc2ea8d13807647ea32bd4b1193612bc68685d5198a00ec036843f2946373c8fd809f0fce1fbc3f592530f7e099414a80cb0cae1964336877f24ca4b1264dc6290c4e373ca518e82895f327c13e8d13095e) (ReplayFast.packedGroup 6 0x531c2f484071cc236a42628d189b53062c6c84d9d9b3a36a46c84dc984fa369a6d4c09725b536761158771066e17ac2f485a30bca342c6c881650316328401d924d0fde1edc6588da70112016413c4cb1a55201640444ca18b12162c658930f194136662d1924d0fde211c6cc84090a1136662d185870b160f5421f8443253e36a26c8c6070ec616142c487711aeb1bc428047fd8b12162c98787fd1b39205e2c4858b1c064c3c6cc400584a6205c3f28005275d336e2c4858b19b5357601d805f1aab52ac0444d3ba45e1ec268ec11100a204e2685c5890b1635d2669c41f04d235746854c178f72214a210c03b00be511220fc26919a637246aa8d4f08e6374c6978d15009236442c384671a760f142e782531a3216246e683d5088213046a58d41283a0f3c95284b51a52348407e8309083e205c1b08d1c883f161c2c58421083e305a6e6c58708ce34ec1e285cf04a6346442087e50c6234761538d1c9b9309a46698dc91a2a094c6e68d911a9e34642e783c50fc2211c6e98d2f0092110c1ea4dd384d2334c2c2858b08da128a6e6c6270c5234eca698d1c9b93535c69d4d918b12161c344868b1a8251946904d89848a48a26aed48729ca33d2666c2570b9252ca311c16f08bf1f441dc426984d2514c1348d4f1b22188c6ae94d31a3a172422f8d2f008611446664d5d8c4609a46a584c729a234ba311cd910c4609a46a78d5d1b123724a688d709b93525425e8d7c9abb534c6ae845f1ae2114402185c9199b0f54314809f08a2010c6664dc7a7964afa6dcc037113536463118d908e63071c09d462384d2353c70287311aaa36d431194951d3936d62c4858b0bd617a46da46238b0e162c12985cf1b8e36e43118435087e01048fd87ef108e0f5422b8e549b8f01047594dc3805204ca6dcc3c71b991ece02f87b28e631cc4a78487190921f04a5f473184d236e421f80411a9e173c22c84570e62371c3f7884707aa21c472447318082173c3984db984d2534c7028d1d29a6374c6a785cf04a6161c2c58db929b610dc21a8dc90042188c2da83c72552370c2f48dc70fce373634487e49b73534c6e98d4f1b72386422b8dcd1b7e12f4a4a8dc89c3311642c285870ae536e602085cf29a6161c2c581c71b7207cc6e6845323f61fbc3df8847019a026421b845707aa36fa6dcc1c70082534c05e821d044a07f46dc8e190fde4a0a70cc7bf08b2534c2c3858b086e10d404c85ad019a4ca42288dbe9b8f01046e34e05a8a609a26bcc111026533362c2858724dd09a673385871cfe16141348ccd1af2112c70c80a10c4e353c2e48e790e42196445287bf019a071c2b98e231c0a39da73cce671cfe09a46668d4f0b9238646bc80a10c4e112c7118e050b0a161c2b88e7788d235c473b8c9d082a360a711c5850b0e1fbc3f587bf1d1138166a78ccd1c32371e2e491fa9af338646668d791a9e38146e38e229c0b525473c86890b921cb494183090fda22a435c86e10dca38126e3d4951cf21a2412983c71a9e36a42e4829f23f6371ca5987e6a4df212442287c11d1309940668659038e533a73bcd4f1cce39fc1348ccd0896189c0508e190b9216142c388bd11a6212439087c129bd38660208037008635c42068c9c999b33340208d90999b353c66688490fe253fa666ce19199a3a246a795011b2239dc05083c504a6173c3cc91fb01fa1fbc3db926f00aa53ec72a55018fce53fa937ce7724de04e2a7fceb11b2153f60c481389c330a1470c8d909cef16242c5806100be36d673b930f1b69386670c8d4f0ec61dc437886e50606074aa53c6c1111d09a67338e7f04d25394a4a94fc84d3525413452738b9e529a134c0411a9e173c13492732a0109a66a785cf04a653fca728e391c7e14246f083c50d260bec13487e70fca18c41518dbea9ff53946a794c7054653f412985cf008253fc3f387ef108e540471c8e3f0a1236fc1e286890c621f92a80d4fb098239e2a7fc0411d6153f66b884c11af935d62f585e91ab335649878d74a9f711141ea54f9848e1e3c1de88c3264939fe7338d3b1cfe34bc0218d4f0b9a11141ea94f108de3554050884504ca16142c394f9038e15d43908c86a9f334bc0218d4f0b9a3aa675483d4a9bb161410e82250b0e53729c2d3850909399e7338d4b1d4739fc2638d2e9a3316242c585eb0bd234649878d349cff10246a34e679d46399c2049495097e3a3a702ce051cfe396e0c692d29b5316242c585eb0bd236a49878e5a9ccf3a8c2638e66a9ef21942414e67a92a12fc71f45098b12162c2f585e91b464c3c71945078a12141c93c4db18b12162c6d8930f1ccd53d608882e89d473a8ca4a8e910812130472454f388123a8aa78c5850b16128aa77d32b0cf953b602091fa84d3173c13454d78b0e162ca6b54eb80ce17cc1f3547780a61784a3b54cd80a64284a6654e98b12161c25a92d1004616dc95454e78f42215c2134ea990921f040664d4f9d52353aa66c76b0ec616142c384770ae253342b94ea988123aa2a72c47529c7178499454e18e42537e2ba81c7019953762b9941d03ed536e2c485870b1610dc21a802929b316ec25d54d788ba4a7aa6ac1f30ae5534e2c3858b299702e4321843ca8a7116ca29445f88be532aa68c4572995533e3908574a99b07d43a054cb8b0e162c21b8435003253262d6925ea98f)) (q (ReplayFast.packedGroup 6 0x4c7410481270fb955ee03084d4aabf1534aaf55798732500aabbd3bb2aeb219441d557384720e641dc5571a81215caa87c34d2a1d55be2db85bb0ce955762c1937b0e125572a81c235077220dc41d87cf0fb6540aab6c34b03a555ae0ea81d108924ee2ab2c7690ede0b74ab2833aaad30ffc27555678d7e5172ab2c21f0715558e1f684e2aac3096c12f8334aabf08d4993888311021f3c3eb9503aa0605ba998c58126621bfcaaec875112520ae9f48397034620aaaadc03b0f4e342a338c6730ce1555e0b095571ac53e3e8c08f8f22e5188e1a58622aab345848a484511ef9188e11f8622aaaf1a7419d5517867e545a311c1250732188aaaac0510269554e1e783cb09c5554612f83cf0d3a1712a29c34728a5553e17e905ca63b0904093931d25e555362ea91faaa97057c2744fc59f823f142218fcea89740b4a258f46aa93005c13c5547837212e2aa2c0ed0461550e1d38740aa83114c7ca553f98e21ac460a553da6f621849dd553b8252049c5b055398d521adc0e952b9a5725152a9bc81f064154d62cb86eea67f1e3c11f854f267e506aa99c12703b154c62b3935a904f15fc413552f8f0e1652a96c029004603b2a95c161067554a60a784d2a0c3049c0948b7c9c474184711408780c2365c60b8086a0c30bf41869060aa4f152c9935525894e134aa91c553073a4c92a90c4ed1fdd399e01481b51ccd547e10f833a8f3b1e6c3ce551d8a5e14a40de92c6aa371f4470155198f1616527e1c78b0b1d388e7118fcc9cc339847e1551787321c2aa8ac5e92959544e1be823088bf0fb433a4171847e04941cc845f02e154469078f831ef2110c7bd550f87324c92343c6870fc90fae2f983eaaa1b070c0dd84b8aa1700ec68580610f4d54260b08338991f323c3f34e1f8092387aa83c409270103ce91380f284e317cc1385505a3c63eb422891b0a97f21d441a523988ae11a42975099808248e4a5f41dba13210a20ecc1d90406076a0bac7690ec21d020b8c175040a05c2a81c20903a93dd617d8f74aa0354040e98bfb06922cd2a80d501069e0d0c59f5501988e0d045ad505985fa3ee27e1cfc305fa4162851d08f1ec2111485154ff8ac61cfaa7dd25b1bdd537e0e1838a8c1b11347a9400980121832a6bc4f909f60d72a68c70b185906c60d887a0a96709042ca48518dfe223a425c7f910a2212aa57c44b090552ae01c8ee28e17091c38554878e0610a2992d3251186479a385c78f2706479a2d4c70b0b51514e36086e6a5474a8c45e4f879f0e110c7c2544fa89e42142258f52a89f11442218f569f1f11147c74d3b9a76021a9dfd3bf07a9511631388d2a85f040468c47ab84b61eaa70cc03b1c3134ae3498d2a900f0f1440349eb848227aa942c24125090b7e2e082de91a7174c4694e6d848639b26ccc5351b3134de17d8d36a07f174c81f46f98cda1be23e5c0750f954dae11d942e9cff090c9b545f58bea39fa4a1c23b128536c61228db09c9f15bc7274c878ba6321a9ddc0e727754dee0d7937aa877090c9d152e7848a4b9a998c541266116462be8590a797176c9e54e7782ba39da9f6c15527d935460248d50a83b13c4a2753e9872e50ea9aec23926b94d36125934ca6a7158c9a95355849a4d529c5c565271522e612b88b890b3094c42c51e78f1e479a90fc587243d4f2e02483d4a75f06dc1c552d18b9a22f2954c09f0c520a52952c79f027549be29a9324a45301340c581389fdf1b749f44feb8bea17dc3bc4eb388e200a400d81ed01ad3a760dc852c9d13087c10b81f89cff18cc2ee85c49cf301cc1184e7784ea0ce2240c0e109010bd617a8fed05e63f2217ac30705ea4172736c3b5253a4b12733c13903f1398617d830d1fd5388e17d830d1fdd388617d911a9c3352ac0414e05a76a0ba2701c23f02dd250e29d9326928325044a185c49bcb08e4121823f154d374e6e9844d088645f26e9d16f088e45a26e6c129162d37261c7839116f536d632180b90ade159c21d46718ce217126d8c0df27fe4c8a6d6c0e10cd612126d4c4591b4f02dc28f843a9b471d843b4873e9b3b1e443774d99918e30cc9864d75896a35662d794ae9a331a2c16a48698f0e0904434942c99b70c3417e8d609943132c6b847fd8ec616142c4877125b635d2284c5090b12162c6ac45098a12181c1348cdb083e5254658858b0b121ff498784bf098239b4a668e328ffb181c20f94951962369c2608db107fa368a284c7fd194200ec28484c51961142628485890b0e0f3c95284b525a2346401185b705f634dc954831104f2369a284c10302021424658869d1a31342e01d8eb0902f49cc44e47fd88063722284c5890b0e03f408184bb1961101e20385e90bd6181c6d888170a1209a420f8cdb1a16063402882fb06123464088813303de1ff471045098bd217ac6d884090996142268cc5890b16346240bc5e90bd6205c20383031a15101e2f485eb1b62366428483fd1b4e09ec2034d99899617a42f58607083e52542608cb08ca721141328652880f17a42f584071b6136560f885729b23025c0cd4d199bca4c3c6ca4cb18b12162c6d6930f1cc1101e2f585e9080e32846ce94c70b4617943038d1904d2336c6858d91007605949268d990fde36d43db9477196214242608e609a331d8c3b886070de2101c2c28589023e4b6c28044079b3a) (q (ReplayFast.packedGroup 6 0x1304262914926523feab48c5e128e14ea62e78d0b27523742647cc8f23f5230eb2588c32bb95a3e0dc824b0ac207eab41c53f118d3476a0781b7258234740fd486b90ea21aa0e0c1c12d0559de0259676ad1b02cc21c568b82ae5a261248194ad0f070c38e8386ad0b20f41dd52778da213cc93b5683837a00ca9c9d39307715a063888530a6e7070c9b947198e2a1c642e24dc38032370a001c5830afe000a750c4c71d4159d63c98742a3e3010cb3a91f107a959fe2c1857f014e18c4215567d8da21bbab3dd25d07c63992924c7f12c3d109631492488007213c92e88571082109400183d4aceb160c2bf9674acf31a2c17d82d2acef02bc01944238b0615fc313842287c7160c2c083e2aceb0284212567380c20f92b38d25301460a5c0d38798810758cc1dd823f010559be34982d4985f15bc617566d804609d4171566b8c4e10a2b34c7e71a15599e42987f11a15599627b9640acc70ebc36987789d2702e474951f3a3e609e27f4d663061a0bec7f44f739eba0bec7b956639f820bf482b5661a76a0b92b2fd539154a1ac44f9565d8d321a543bc565b897e421ab2cc4c1214d595e26384cb1f954be622792d0846b08d411b8ab09c1b039c97c4e0b9c1a382c11853838f1e4e0ab2ac6cf0d9a1712adec65b2b794d161219344aca74564260914886b31b4c1ac943eaca30d649af5345a68a03e2b27c2c306411f460a38789077a20dc3e7886d1c061314a16461b8fa2577230ac6150c3559363b384f31b39592e3c59432ac930a2437a461b8c364a42b23c7910e7d59163aa867ea0b33cf417e8f4ca08741648215499a932074ab21d10b05f641bab20c6d109d112c6258853082e30d2c0b8563f8bfe1de2b1ed2b703f158ee3ca84fd0b4158e6387873eac6f090cb04563586aa4842b19c2430775345e68b8daa901319b433e8809057958c69a280f6ac5f05540c9562d8cd65822b15c0e128b530be1d48c2eac5318fc21a562784f60cea9c1c24727054d963c69365076d527e129805f293e0982a61c78b2985589624487feac4717842358664ac43178423a86648f9704543e548d18a6a2342affc5db2bfd555e36e9556a6ef19bc9bb42678076099ab0fc5d529d954c63889530aa131b74a84540f874e503a283c57f0a0d3e8699c8fa09f4b4ce47d255e9abd254629bfd37f264158768d78fab088a471a438c87107a9586e28d81c4ac3329d42538a84ac2f45b4b00907aac2b0fb47f75607809e4282219c4330ae553beb038f509f8f13042658fc69f871e2ca778fc2a65b1e2c996867ca66f4cdcaee56139ac61402b08c1272a05583e01b960d88a2234ab05c5fb091a19d2b04d347266f4cdcacf5607a0ee111483c4d3b80be34eab02c06724fd580e02f806120713fe67fa84c11ff15806644937f279557fe2e985cd216957f62e785d50bb646e2afdc4cb098a451aafcd5f91daa130476b55f98996131478c55f7a10e13147e055f580be3862af1c3912bc552f63c594bcabe700bc12f92f703891e9e02f87a6abe317542e490ac82d73f240b5906e8f4f00ec3d3924c8927124c94755efa442066aaddd1b30982475a86ac06100be435234ec69d2b7557b60228ed4a78b18a404f93c5019557ae1c88a24abd31e2ca52533b8f1a4cec9a455e788260a2aaf2c4f52529578e0d18cceabc308fc1a895dc92a3508425a4937926e2542aefd02309824052aeec78d0779387e2ed8e1e926f0d4449b55db9f864cae995867a82db08fc0b65383a706228a99ac78b2669576612395d78f1e16544619342abab1d843b786f0aba717aca5655ada66e4d1aacfc78d0cf94ce61e583c908312c4e123823f04722c4a4a8d5ad12a1117e2fd845ea39f39142b851a5843e089c05d92208eeb18ec24484348c7b1ddc3ba863d053a567c05882309f37091499c48c59f36473c4628453089e4692ae8d4bf26f553dea7b883aa673031c2a89338ab9f48ec6b155cd80ce09ca7c5c0c70a8a3e2aa2ac65128a9572e10b85a095830e641c78ac0ab9315849ad55c789e2065aae2c6330cc9570e1238594ab831534a8755bf836e0e8c1c355bd8cbe17129ebc4f527ad56ee08e84b8ab73157c39f55b7ab6e0d2c1a68abaab6f074c1a88aaaab6b0d341a38baa97870cfc5e1540da81a0d341a38ad4a81b50340e943eb80ce0faa564cac907360e7455f4ac995920e6457355b3803a00ac06b55b187e201eaa49c017292556be31488d2926f0d1c49b55ad868a283295cc5532571567e05a959eab57051450355a9822604d2ad3cf8922f611148b655a58bf60fe2831cfcf05fa418a6e6c12b1b993fc617d8ff0ab4700ec3d38260a1a3018402f90d0aacf1604ab355a185f64472acfc63d0539565e2d59596ab3b3fcc17e9106ab3739dc16f554baaa6552a5c6c38f07320e6c5c655998bd643427d2cfa50bf61062acbc5ad0ce9565661a839d16f931460d281a318a155ce2ad854718c5306e11c83992ae6306c0e8559396c20e745de4b8b97162df41c88c0497170e641c78b8aab230e641cd8b6e97530e641cd8ba8ab0f1ddc3b487750ec2561aac7c63b087102ae05580a90461563600b801901d9562e08c837705c5562616093e2ab0f4b3c13c558585f644d2ac1cb1302562ccaac0c13f067555fe0d28212aafb153c29c8c0ca6d70f3ca208a8ca52f154c94b936a8fbb) (ReplayFast.packedGroup 6 0xeac39e8eab0ba20b4c6bf83dd1a060a7c6e586290e424d3c063800f001a01b4206808287bb0eb41d7948885a700141548e2885a32e34a354005800a350c1d683af061635fc02285d907ba49343f387f105a63aac39684c5181227c45ff8bbd1d1651d46f581010d160d8416842d3800a350c18583dd05a6119a1eec38d001e00343b687650e861d042f083dd0eda0e343b287410e8600146a1830b001e00341d6821b0446340c0fb81cb16e6131474594751bd651ec1b08dca88cf00146a1838d075a086c111946d1a0500160028d7e854b03540fe4005875a0ebc9f58deb05e6003c0068055071a1db43b2821b04460014745811302760a942d08e9f0e8607f43978c310a92035460a42a5801e00340028e8b022617641d683af27d637ac34582f3071a1db43b294e51b4a3aac3a08d030e5a3024020887d054a27c45ff8bbd05961f9c3f882d185a2372a002c3ad075e4fac6f582f3071a003c00682290eda1d943b984a509ce12fc74f94e51d561d043968c0918460e442538005170230aca508e4485a7003ca3b800c800b38a46e58361001e00341e4806d0eda0eb43b294e51d560ac41ee90310baa18a42d585b30bbe5a5c752868b0e5a17ac5188004852711dc99441c98142073c22480cc81071e9c65d400f9afe17b46f580490bb6003c7558c8d00da0bec34584671b2638a443e87e70fda494c40888a9105e020c39086b91be61a2c1b082d31f660a4c16b83a106360c74315862f0566041c0e48e2e8107003c75580831be70a8c6e54083809221f43f784c71d3e1fb441787bf0fce204492985ed1bd61a2c17d800f1d563234036809f06c20b4c7d98293256a0b5c18d831d0c5618bc1598e7b020e020c23194551be5364e0078d1985563aaa393c5dd0cc9119e6bf800f1d56340c23382af1c51119e0078eab054e372c2f68deb009221f41b087e724a64ad473d945508cd1c8e1558e288bdb51d42608e8a854b364c17992530fce4c82007c5d3078201b412a8c8d075a130474594751bd61a2ca528d7f00924a0c714800f1b9652841528e7b1a06189c22180a126424d3c3f387ef0e461c9c93187e50f7e109c2f985f10bda032c0709384801f35fc02484cb1a86131c74f84c11d16044ca3a8deb294a1a2c2e983c100da09546468629249a1f9c3f787eb24a620443f287bf04ca17b4a9f8d192cf2041c1b595fb1a0611446d5800f0cb157ee0898da4aa7f01b413792a91b4a340a941cd7f0092130474594751bd6529434585d30c8e0f0403682550eda0eb43b2838d0e5a4a0c3a087e70fd620441328c871cf6528c6e5862906c20b4c3f2826f17a151163969444a94b0bec6bf4e1380a202bc7095489861a0bec6a193eb1bd5515626084c71d16145c74f53bd8582441a9c8c58927794d2e9da82ea89c316bc332420783460dba07dc4e107f103d607a820701f54cae3c28837107222ec45796450dcd4ab60a287d2a5271e0c0d28547199d30ce9938c330a293fe63a883709cc70ffc24c4e518efe5152725d32b264538ee23786649c6b081c9a588aa9c374a4c9dd4e0f8372159c94082ad03f90b4e345836105a537ee36986f69bbf19b46ddc78b294a592a6b6c519096533c6afd8ff8995354e4a9f493d8d3a358a49dc93d127600ca5a5cca92ada2d2a654c34d06a22cb2645c4a728592fd611f939093cb10fc1e4868f00c9270e085966e937f565cae2461d8c6e10ea30bc6170c3a1712405c25d05611f8e8a4915909863fea394c5b508691a3e2de85b10cc9169e369833686c72b940fb42d589f6029604b819880cb165c462400f808209843f3925325520acc31485d50fd60994408922f0fe2095484c927d046e1dfc0528273001e0194b4d87e2814b169c2f882d511220414109408387420324394824324f100366b6806d04aa322c1d683af014a00340418e1b05e62eb45fa89c306260c7418d826d1bf60a1c1428dc119522b5c60282630076090c06f95dd0cda50143c687e7107620cc109888f0c5e59c2041c00d1ada0a7c15482ab1b7633c472880139aae494c3f3961e801b02946b6801319e2010417d800c80270a841548e62801b02946b683ad001a0d846dd94a105460a8471a8e5119e2189c22585d52642383c9a787ef072e5222006c013075e01b46458d6d014a00346fd82551c360a7c15482ab1b7633c4728836b1c1e4c8495687e70fde0ad43db8363063a09b43cc8287050a392c65489e50cf2516404143639ada0aa46788e0f00da0ebc4df969c80270ebc0368c8b1ada02940068dfb04aa004c16582cf17560d8c70d829f05520aac6dd8cf11ca20a442ea93210fce1f942f582871c950d8e05283af05961db43b2838d06c20e4c6dd8bff05461d02006c31304c22eac3f3922f10222b545fd824301be19b43c6868f05aa00340d3810504e6084c3e985f1107622541b196328d1f037c12185a70e0a1a3c139875b111e2254032883310161f4cb198365057502961d683af1bbe51cc9f580a51c755a76a4f828519515a6e34792789cc7398c70d403f807e072c06651d7a05a46cc26191d6ad3308fc1218ab6ad2f56f43a054f38c521962724c5eb0626183c44b922f102209cc00682d49a9753cc6a58e48ad2b095c04f8798ac0b0954b024e918bb601248fd87ef108e0f5421f94f09a97132c2608d4b292a3a42b49c06f22b2))))) (q (q (q (ReplayFast.packedGroup 6 0x10a428290ab0bae0f540218e291b4a3d6a9d5c4c121494a8e22192a29f3f11042278f9ea54711447cf52578bd233528face29218300c400f8d9e9e3719b44ce4a0d8cda26da45fc4c1238522ce95180888f671d9c3ae86f28cf70f2c1e484190cf6128445f87b3067a4c540aa81650c4209fc78d8a0d13f60d344594f1b87960d1c19f8a531e36323c868803b0f46098245fc3cb07921064310867b094200c4013802d003e1ecc8fa8937062222cc49d835114a522ce1e583c908321ecc303827f117e19ec24f8f1b21a2323c45995a2991f0f241e69089213a111422192571eb522ce3c6803b04c21f9c3f7922f0f6e02241a889b714ce19b433f88b31156219494d8dad2b9a38323d9c3cb0792106413f8287117e1e341e68f03218245248a9915120de434401e85f31c3e176c2228443191e1ecc12193aa917f0f2c1e48419079e22fc4a68621050e2a741a89652917f0f2c1e484190cf6248c30382430c42195454e8a090f120d1c45f94529e370f241e68f1b1e52110c2228f39055a3b2233dc3cb0792106433d8a910f1e570c445883d1146188454e834d13cd19ee1e583c9083219ec31094748cf70f2c1e484190c0e19ec48f82430c422a544d7866d0cfe22d441e9667abba59461a689e08cf71e2cae1878b07960f2420c8607110a4894457867f0cf6199c336866b2ca20f241e583cd094612644ce88ff01b2193c328824501ee357c228919eaca31e2c1e583c90832181c44288af0cfe5916335866d0936267aae6c5f32b9958ee1e483cf260d57fe5088d6314f9573e2b19050aaff1da43a15553879a0f3cb40553f848a03daa97c0bd01ed4ffe12293ff264d54ae2af9050aa27189cb0254a587920f2c4be898509f2106299cc621267152665028d6314e152266b189fa922f241c6b18916a8f71e1c2c75475a8ea2a543c58a9ca8eb1e143c38a9092c7258c6b18974a8db417c1789070a0a30f341e79050916315642a5897c90c34d6443088b0a8d7055c272518789e61b44aa944bda30e463c25e9170a8ab1584892544f87960f3c0ab84f509c94f96126963a9b13031c6c453858aca449298bc21f042e07ea941c3c9079e499280ad1a9098a4052932d1d3098246ba924c4c3205148de06a847aa25b0d443e8512583724f92891c5550a7a2a3288dc30920b943a634c84b2a14719449965061849250626d7d44f21450b461ce82d0971b0b445c68daea0b715645ca4fed803600640f281c49f230c2418582f71f753d5e39c87350ef13aae2438e989d4b0e8c98b4e9f891e5632745ceb708a23432742c451088a3a1273dce7b1eae010c8424e7b808201247c84641816e10f21bdc64106f60a72319c6330c6a1de2739cfc905f63fb2724c6610cba1712717c32d2a252c568308b1502562cd26e5c6d30f221bda59fcb3f068a372a714d089214a130c7e44df3abfa57fc84785c9211937ae37290ac9b970cfc59a4b3f97f60d2c59f4dc789823e9a6cfc1f30275364e2ff86d107f136460678dc29aff118ca384d43a476494268cc2452a5d340e34582f11c911b7636e952a99ab371c9684cbb8a2e1a72651ce731aad135e65d84d708a2328c77a8453223e10fc4298cd508260ffc2cb9121223622246f74cd589ae114488e4cbb88a2135c3f8961f20ad328e22884d71975229ea10851712a2229c26d85bb194512ae03085e9078e00dc2e48257013e18a444687e124861e942558d969977105488e4ca39b5208c228ec63f0a3a10ea646d4a1053e0e1a60bd65d09712dce059848b086d257660b8cc890fb1474b1445df8a3e07842b944d788961024894840909ae3fb42048453226210fc204840b265216b42d78d2522661024206840b0bbe0f0c22585e9225e417477c895d0d1202e4b348ccd21d1177e1fd84092249135e21f84d70036497c2ef85ad005221f4225895d88122dcc89944d792ba21f4225845309ae1024262912e89af4b1c65184d7191a32ec453840f225932ee2079136994744a44539130991b4b1c2668c8d114e328c82f4c8da0b632348914ca3a24e3236b338d969813328c3f7495d90fa10fc2dd85af24be0064225895d16e710fc1fd8409224a417489484391463599c23e8dee92bb102c204913290fb103443e48a78a2e12e243ec4091df11e9e17d8309061a3f9a397c4cb22dd1c8e27f80a48bdb038411c85832bba52dc41d957f0bd91956126815506aa3642315c6d32ca117b641c88af107621943e4878d048650a433580e10b92120c07b8627017e196491b966a89cf1534a7c4477846e031c9d543dd8cda499495842d387224d22064c345266d020eae79250801f025c5554005800a38a423b800f001a102c2738eab0bda372c04f8d7f0106010431587ef0f7e03342298e9f000a38a411483ad0eca086c1d7877301920eac0f986ef07ba52641428d9e81933a942f68dcb013e35fc02084e71d56020c31587ef0f7e03240028e2905a617543f5826500da1f9c92992a90566095464683af0ee61c841d48d9d0caa19e41ee8b7112ba074c13683470f3259c41db824302923352315cd7f09ce587c75545ed800a0a7c71444e7800a1c8a041c0051c5234640028e29010611de1548d02810735fc2ea8083075a001471481c707560b4c74f872108a6119e32c9249114d0b4e1d686290c4e372ca508e7a81070eb40028e29038e) (ReplayFast.packedGroup 6 0x44b2102c47f07960f3c3ad820515222a14468853514ea358c5048347264a0e446178980840b1d6c21f94750e4211fc1df820511ce2a044c2857d134e246c33682452c96377c43f93350c12182c44787050e0e1fca102d47508fe0f2c1e7857f0e1206bc35e94992796223c448883310de22245028d6314e2129c26982052ccd22262bf9475279611fca4c889110de22543d68a71123e59e4a278949047a4ab23d6c4a72a511af6a3a86bd0e1215fc23f88d10a6a245c36087ad111e21fca3d47ad8cda23fa35ec1af0e1209146cc847f2c9621fc43982450afe10fc39085351866144c25687ad11ca1af4360888f0cda268a35ed64b110a22bc43f83bf10ea223c33e94b10d7a189c30587f28f5b592c445887f048a0f2c1e787ad10ea223c35d84eb027e1f4c06f966890eb19b4b3447adac9621fc3609645111d1d6ea3a847f07960f3c3ad8a47149e3c6c51f890f11a215f429a87092646249c51d475b88fe0f2c1e7875b15222a144d9892311a215f40d780df048a29d468c8d6311162824956944f12991d6e44488ef28ea11fc4cf857f0e121eb4a4c89af2796247c3ad88930a7a037c91288af10ea19f49b188c7089629c415780f709ea08f44a447ad835e1c242bf947508fe0f2c1e685370b1e222c44387ad1122199c336849911fe5a5c06c88d1048a19ecb3489a3255a13d449847ad8d7e1b04b3487ad122d267e23f83c907960f341e78a81134e261448d85490afa163c06f8ddf0cda09146d8887f110a4cb494d888f244a112c22882bb0e0a03e48ca84ab233926161e583cf0d7e1b04b0e49279ac621fca5389fa91df51d423f8a6114ca29742be88d10a6a1c244fe858f0d82221c448866d133d1f7e7cb84c11f5111fe4db89270fbe29e454a847f14a61524122930d110a22bc3c7945f15391f7e4938a9d14f22a54506847f14a615244db86b3a962193c3c58245261a221491283c907960f346d880df08a2112c07c8863232a37bc353d25b1ba111fe53c8a950afa23bc1df8a9d28ea2834353887f110a4a6c42f9225115e11fc44789b7124e0914958945f01be377c31480f90b92179c24d860f14ce225c9bb925d0fca1b0c6cb447f88fe2a243848a2d0d4e29e454a8535153a23bc4db92fb071a249c1df87c68d4f29e454a847f151214d4a3a858e88ff11fc9c2898488ff29e454a95cf154a152c1e783cd26e628b42818a9d141a51d421f88ef077e0f241e5823b25e60e5c0d1887f11024ae494b882510be1f5c35986a70c921f7c98082af013e1314265849b082646ac8ce919714ce11fc9d24a79893e12845338a532d2e19ec2cb84ed14f2515c5449051236d515e1e683cf28ad46de5298a9d07920f3c552868f0aaa19448ed84c1236d5a6e2cb82aead2f1054157495981be2562affc3cb079e1afcaff4fdf9f720bec7ef5681828e380a950c245254152661e583cf0d7e1b04a4c51cb8b0215fc53649e587920f344f291caacf3037c4d7566f80ca4302980c397260127f61e583cf13fa358c52c491787960f3c48b55ff8d8257fab34c3cb079e26546b189a2ac3b29b46b18a02aa6f54dc41455eb8f1e1e0c54c54fd873a4a4aa47d5eb12f90b5e34982d68e470d6c391542b8f1a19fa9e5c66d135d267606f899ca673025c99c53b18cc61d02999d48f2c6545660638db09f2b08e40d281d499a712842bc4c8f844a1de25c6cdc71f292056369833485af042c1b082d7102a4ad24f9c1b70705005600a885b08551cc6129804101424ec2282c2530baa189ca15924c855f19ec01883c9003e0f34398850522b22e3466989f3266646bc8e3844323c20abc8c482ff060e323c09c9028a66715248929123224a4e0429e8a8093e744944ec92830a8614dc4f9938113c1334e5c6915903e258ea079c24501e64c325c6c505171a0f241e685052182456421f87310b6216f433283c9079a43047cf8309270214cc33d807d0062007c00289e1082e58ec123930d023e04e40f0888519a640dc912933312052e3621f83c9079a3e7c8608b8d0e7a1a3a96ac43f254700b400f80d6971b0f241e695a685a30b445c651cb8d1e43068e592a3233e112c7ca4f9fac3a3e7c8cf84491f29141639885052182273433d8031003e4b54a7e963aa18314143989159075200c400f90c1027258ea860c4a1279627cc4f0963b0a96430494153cb8cf64b540c4963aa5ab0c0c2e0803107920f34ad1914905d24f2c1af83751082494c96a55a385f6442a96ad153256a43ba282c505079245b41e791f58982460a282c50522b300c400f813b2c7538a633d83cf22b206248104c8fa2ba062481445058e6219ec01883c9003e0f346478505233e4f2c42487f119120bfc183915329fa406a647c67b00620f2400f83cf234e4f2c42487f119120bfc183915929fa4082282c7310062007c2828309139a15944ec84a72c762754a2781388a0b0f241e69125191e141451f80d508f612843318a810a962a32647c3c91c3e46ba398cc8f1c5241348fa92d520f60f3484e83c9211200c400f95a31eb60284b34803f019a1cc47e456698f8221242eb83d4ab4738a4150904ca5ab0f24844804305423d6a8face29053e4132714cc8f079e0f3484e83c90b8200c47148805256a0d7c174905d06c241ec96a91f5215538a61e6909d0c62029c1e790a50792422401888472462)) (q (ReplayFast.packedGroup 6 0x217c39083bf09362a1452e866b26b20f84447862d0d461ab42d443d388fe220c43686bf09a6082443f8873054e597c3908065079e1444289862d07a612b4372850b082610548ec8f3108de00f446991dc8a170f3c33d841723a912b626580310792007c1e784ad260e38a409a44ad854e597c3908065079e105425690231dae11bc01e88d3204d12b6018801f027512ae01e88b287a70f3c1e491a908fe1ab435882a72cbe1c84032846f08e246b47c9934f210d0a9e032847f0d622732062c56f11fd00b648b802d094201948fe80c4805b597c3c980650182128450a8713005a25bc1d3856d1ab62ff41538744805b5a6c03280c50a82071cb2f8031004e00b400f83cf25c224ec09a81272045031603280c1079a0f3c50a9373147d0196032847f0d62279a032c43f01820f241e683cf018a142c34790c100ca0f4c2b9937312ce28944cc847f0f0a4bcc44292250476030448580c727450f4e34783cd0792142c860806507a6031429980c1005a16f41e583cf2a621af4327829d144a28844cc890b1b62377c20a844b08a2467487d8f17232a12b4255464f87a6030435e864f038e1a3c1e683c90a1643040328721018a14cc23f8bfd051a36bc41689af123e5944a02482da9f24bec1a683a1105a098a35ec3d30d1e142c0628533079a0f24860806508fe1e1406086bd1f8619f451289af11562ff494d828d2562247a35ec3cd07924304032847f2796576c37294f88d1f0f4c0628533087e030432382a3055e165c347857317fa28947e1866d13311a3e1e583cd079e4dccaa98a2504423f0c333866b09322862285c3d3018a10fc06080bd0a6600b400f82a101ae15b45fe8a25121636c44cc43d388fe1aa4062843f01820f341e78a3326e615c44878578818b10fc23f83c9079a031434788c50d520a8415483cb079e0f4c28580c114664dac2538a7d1ac6170401886bd036e0b9c1c146bd879a0f2496a88c487a710fc35e855511de2622062c8d1055a222429e80c507a52226828888908fd21d69098f7e818b031438988d105560a8c5fe864708fe14f4253967507960f3c43a93cb14e225f46b18239140a0d1c99b4875a9f23f0c1a3887491a3031421f83c9079a2314016801f05422ff406b40c5a0a203041e483cd1442031446282a90e8d142e1e483cd079e47148d4844323b5031629e80c10b8200c41e583cf0c8e0aac15683d3094e031450e8d6305d50f4e1e483cd079e47148d484451f51031629e847f0f0a03041e483cd094e21ec36080c5225646848be909f1cf60f4c69540c58afe142c062899891131ac44ec487b87960f3c50e8d6313ed21de8b784c12309052e3b38742818b19b498d40c190f60314060847f07960f3c4c488db1ac629f40a58a5709422a6446893851519052e06083cb079e236c6b18a7d018a262423f843f11de222454688d1118e129c54c887710da50b44aa814b121f27940f885972c7523be299912522451d6e3c2875a91b7236c444c0c1018a2624892847f28aa2a643c3857d0a662224aff89bb0b1e21fc487888e91b7030450880c5131211fc46d8a99151a23bc4dd890f0afe2224aff889110de1eb453e891789da0aba46dc0c1151a15fc0628989111211fcaff87870a6a51ec48b887e91130f341e786fb0e12391454640c588fe0304062887b11b62a6411d878711124c9c43f888b107a248c37d83cd079e1c24546853111021f5c1c8930b23ce4c0c4aa833d023e025c96f49238f0e15f4aff8917911e26ec487c66d154123be3c28aa091b7128406248898a9a128454c487b8d5211fa0a5c4fb25050316062814a8d7b155c2ac8a56818b030423f80c50d7a03044f246bd838e4a8a102cdd3230245cc2209190829703040e385b1005a16f400f80d70cca03040e3857b08fe0f241e688c5018b1aa452b40c1840a41442999553033e0f3c90f952b08fe1af44be88fd0f0e0914993888b12b203042be83cb079e4a14956896281831af41e78205243e23f44ac952b12fa091423f878720a214cc9938885244a21fcae7896f0afa236caa9819f077e24b4a2789750f5203e407b805d018203140a5879d8f3a022235ec2052b9e54ac35e9309148d1af6102952b28ea0e441029553033e54ac23f86b113c23e6c4814205840a1af443d88ef094206bc384857f08fe0f2c1e7890f0a8208dc4ce8a4f111220c410988c7027e28ec27684e491df21ec35e8709040a128447748ff87920f34331923691df1e4c23f896f0ada4e042bf8031004e00b400f8a4f11124b74276886f1276322c51d487b8d7a081443d88ef093e23fa489c78508ed23fe016843f003e071c06b8545079e244cb4b80c70cf6165c49184a71f5123be35e887b0a8a081420e81c70062007cb4b867b0b2e13ec09a88ee90f71af429e86bd035e1c2410288ff0ada4e0443d883d25c211fc2e085b10b7a16e448b487b840a4e0435e887b26f6231c491c49f09da296248bc49f09da245c25396192bc2250248dc23f2bb9245e1e683cf0a26471443b841d10da2964a16893e91ff1af410288ff09f60aba47fc031003e04d4b4d88ef083a127c4b948ef87920f341e791a1238a130c80e48e58f120d44b0848938f12231cb42887a91131e141e583cf1e36224435f86c1291228ea3adc66b2ab91af61028793055e165c23f92dd09da251c536891b047a) (q (ReplayFast.packedGroup 6 0x16fc01584390ea22484531897f01c2090c06380f726d21f0c3a7878310be2a7c24186ad083a2a0a3a8c25d05620e342df802b08721acc35686bd122224a447d866b0ca24d9a35ec6bd12e2261c3288745848658b235ec0c72c5630a453446b3871a1af41d287450d66031cb158a692526296a3a2c9111252246446588fa8d7b1af4488891911f624242a282392ba24d1a35ec6b3018e58ac52d8a170a8a1e34af146b392e225dc33580e1083a090ca7b93468d5b16cc00e855f24be2312347c3932c6519ee43588c68ca711c4ad9464fa58e3a72311c701272d0dbe32786a3132e0dbc4ab83a90c46263433d838f0ca615b499289aa8ca7097c317d07d05f64452311c64f06de255c1d48c2f1336152429e89ab134a1e4c865436f931a04ac4c68399047226c43c68653077220e44578833104a20ec3ed88371036193c351899703461c84981862318360dc4187836f0df61d4c31785d9013e1a3c14a89ab24a6154444f94f32b3d1a8e12f825d074a4bda311c98d073208e44d8878d0ca60ee441d87db04be096c98182c113261a8c4d5868f0ece0cec09f81550c4624ba351c25f04b61b744d08533073208e44d8878d0ca60ee441b87cf0c9e1544b40899b125e198c0aa92f106751a3e4c68399047226c43c68653077220ec3ed93030d1e14cc327879305561cfa347c5330c9e1d1c331899b0b8215144d589a50f261c443a1467b931a194e12d834b069a0cfc49789b50c56264a327c9b90d6e2632316c25f04ba0e8c4f9461b86b6188414545c18aa24bea2dec66301aa202a2dcc25f1fca0bec7de45b19ff20c821e7c1c3079d16a63c493448b4b049c0948b748a2719ac0134511815e49aa287c5a50ca5142e2f585cf0c1d13ae3b787610ddd133e3678604895b0e6c5cd447f853e0e2a1f0c5f32c090f4e2a085590a9a31ea1e7c25f04ba1c741c542af8a6214ac388857a82df37941da40278f1a52d200fc3cf055e007c27c802713c1031611f816e805b13f49c04027855e007c27c82af079e0314013801f005a13fc5388949028e04a448f823d02df186c0b743cf804e4e0a1e6c54929f1031601380c527062a421acc4fd06b10f2e36587ac877f19b470d959e804f007c01384ff2671009e01388f9004e03144a4894d2c962214457922510fe4a6c3c582452bae0e34498945f256250ec3238349851a00c605e82b0804f5a5c013402da30e007a013c33d003e009c2dc8621005a09e4145402d803e1b4c00f867b0c4213e4279802d067a1b8411f834900620efc48f94a5291e083c0d181272bd62a644589332877f08fc00f95d726160e4c10789888693242c512878f0b2a21fc94d899914524f7414540c18cda0302018c23f003e00c4538820f2bae0e4c53e4031847e007c1e683cf0b02051c018891f2cf2083caf58a99072658cc41d883104265a0c0cf8a810a620a9e3ae86f080631e3caeb8d9907260a9c54680310a664492153c01f041f1e443784031803e1b844958a8d224a159414589bb1542295c13586f90cda1aca016c345006200b44838995018a28141e783cd26e6280c1af801f24de14d4441887f110a21b494d8873244a083c27989ff028e129c26984d10ea21d5428792c5057657343fb922d2569083e33d807d0f5d0316062801e805b0d2c016890283530e349a1402d805a00c41a5833d035106b636983c883532644153801f079e0f349b983cb1ac6472c4ea814713b21b4c1a481a9035a083c74b880d110e50cc1e989e0841f0d7c00f83bf110a083a1dfc66f11be0efc91283d313c2218c95a87af100a01fc04087a487a7007c1e4c4f9287d0d2611f801f0f5221fc107d43313c2031627c82ae818309ac15e402d80620d2c19e83cf079a4dcc1e58d63239608fc4c889d513a2051c153802d033e1ea443f80c0805b0a9c00f820f044e00b413580c4854f1e344f340c5854e031440642a7857a19b44f3420f87960f3424c89e70cce1da43c6820f101a20ec15d9633051a0e341c4420f93ce1e34062c8870183570c24f89e080cb069468d40318696240c06f8990805b1b4c19c401f841e11fc00f86b112bd007e032965f281e03140b2802d0b8200c400f83cb079e04e417396132c75019606283d3048211fcb2f80650182285415395cf144214d42c888830f9e0d240b781291389052e3af814a869303141a8847e841f11fc1e98787018a597c03280c1041e285497995cf1106288443682a7263a0d24645887a854f03140608145028e21ea107c031018a059400f81c7026a0f4c01683c9079a0f3c9b9820f0ae6049c2a695de841f597c38983cf08fe0f4c3c380c502ca00b41e583510fba4c7409f82af0a020e34275875f2762597a062d65f054e0314b2f82a72b9e00b410783e10a6a15344bc43e192fa1504540420f88fe083c1e987870b224bcc12288fc841f0f84107965f054e573c253897908fe00b4b2f82a72b9e2a04a8789d887c312b401683e10b8200c42d885bd0b72007c1e583cf0a1512b6a2784ad08fd083e01685c1006216c42de85b9003e0f2c1e7820f07c2133c285c941026a358c47c82450a160cf4461894c8a170f241e7893719e1133e23f820f289e12b635889d487c32524a278a70841f083c1e9c02d08fe1ac44f0420f88fe1e1c1e980c12cbe0a9cae7888310da11fc35f84d311ce083c267858110fe) (ReplayFast.packedGroup 6 0x1b142ea87f28faf4d0c41d825f20aa0dbc13682470afa041c1288213028a052418a91070fc2191c33182ad1eda0a1c1428041222e3bcc2e78d0b1c321f9c3eb88e10f311f8612f90552232175412e82b1017a1e3c1428ef326d2386235ac36f05660ad42be83690f1e21aa191c97b06460dbc48e8a8f01be516a191c10704ba02f415886631486031c48e41d78d6a247435a897b03ae290c12f825d020e4bdc51181cf06de096c06395b31eca0ad4547887b05a5075e12f825b0dba29bc2c0823904ba041c97b8a2303460dbc33182b1017a247406f81d7107658cc1da8789067a205454941d7820e097c12d87db0426075c09f83228d6b097c12e810725ee1ad40cf87a10cc60ac405e934310761f243f0896511f606bca1a897726a625c23f0c19f04be097408392f7034606944848a1f286a4d4c50b47a184be097408392f70f42284c0d1896a8f431e3c10587a126d24bec06384530e0d1f5e3c79369018e1c1a3d0c7a1034623ea3d0c25f04ba041c97b85c112c91e1e12d903504be42ec083872104a2097421f86630562432405e86290baa074446c86590202011413287a08d6b1ad497d4707848e1e1c1b746b5820e1ad4331864706de091c383878786e625fa383c36f0aa24e1c52546b5820e097415880bd0d6a14cc3a346b58d6a4b9c47d46b58476075c3eb883526850dce336960886470cec29993c886370dbc06f825f04b63d947b6831b0f89073e0e7832312f60dbc48e8a8f25624a741694323839e0dbc12e8247064623ec4bf80df0cda4ac4406929b0f9222ac07b88c72b3d0c8e083836f04be096c12e8391034642dc872934310664a6c41283730ea61c2438387050576037c07280e311b2246419185c121d6243418986630ac624149e48334839f097c12e810725ee0dbc4b28a230476242406f8a270cda4ac4406887b110e1f249a19323039e03da191c25d208e097c872825b216e0944143828521f23bbc2f585cf00761f8444687a5246a0b2c9fe431d8646154c18e432392ee14e44bd431d8a8e29fa101c83b0769041e1b78203067a041c54f89290cda1e3412186b4820f080c0838243047e23d41ad8786820f1e0c101833d04be09741de81070df61d4c3808385144e21ec48441078f06080c19e83bd020e0d6c18e83230f0f24043558924863b0dbc336831c864721ec18e41ab8cda21ea083c78304060cf41de883306de041c0d583230cda0cf435ac87b07790c8e35a8a0683570dbc12f825b1242241433686dd1196237c48a89092ace2492083c78304060cf41de8107107606ac19188f511b220cc412883b0fb6080c14382850f0e240447e8909079e18b448c88fb0eb3151c9fd4323877a21ec1b780df077a20ec4a58145042652a42be8a63093e2a3a0d5c36f0eb219b4490894b01be051410941079066209441b881f04060a1c142833d06de097c12e8209033e0e0c08387550cda289c4768393034e06ac35a8a07064623f415a904711f23bba35ac8df063b2a6c35589e2820f097c12e819f07060834105883325361e0c1018287050a0dbc15e82bb111e17c418e88e70d961afc3618787020e0b641b48ef327fa34f435a42d993ea237c515410784be3b8482a93fd0fea0da408382d88d6b00ec13086b523f5239e48a887b14e50c76419929b04160dbc15d80a3057a097c12e819f0706209412d86dd063a236448489050726069c1b488fd20aa23e4779431d84be096c36e88332536082c1b782bd0f06083444785f104ba067c1c1882510f6281c51388ed0d820c741c990551de6445c47e88b1807652b243dc839115e20ec3e4836f04ba567c463943a8407243c101836f04be096c12e87830f0e239c48089d313c6090cb1985810cda20ec419929b1162067c48f8383066a21ec4e048b186de240406f825f04b6242c45882128407097c12d825d0dba245c483819f0706080c4f78a0f145e0e3c477420384be096c36e8917120e080c3c18787077620cc8fb891fa536097c12e819f07060dbc48089bd13c62704958866d0e020da444792c5062e441a48bc25f04b6243c3c38ddb1b3637dc6b4831305de26f2487c25f23ee27ba483c25f04b61b741b7825d120e27bc54f8929141e19b43c68243067e577441d88331206243c447838f0df60e14517490784be096c36e8787120e08e49ae883b10664a6c8fb890a921f0dbc12f825b04ba0cfc88390bf21d60c6c159821292170dbc12f8901137a278c06f866d04260af418d8315220d241e3c3878304be096c36e836f23ee24044de89e312b658cc336862d1066240ca2e89c08f0f0e6c3c3490390664a6c41d80df04864b1418f821291ff1e0cb19935d11f5001e1b8800706e523f61b7825f04a2096c12e82c121ca415485d911706e23bcc148826d1a1600ecb3887e691f300eca4f48ef867e4ef2473c25f23ed1e1e3c3862d07360e744ad48df84be096c1ab881491b720ec43293b891a3010c6d546938d2635ec69548cb84be096c12e838507061d9ca8f48c78c8e00c2003c291000d22c609f83329113055cb32487b8d76517230dc25b0c3521ae1b5831b063a49e2416c0e12689202e484839111f51fde12f825d275d1f763ee8a7f0a8225ea3eec54d0a6a25da3d6c2432bb91e1e4f7839313811d46ae485610eba231420494368d5b1c042a1841d26c5120e12e82b1071a)))) (q (q (ReplayFast.packedGroup 6 0x20ec41987db0f92219494d93710f5e4ac415e805f1f6620143d283c31b5a238a241c3cf0d462a2a015c02b090625fc54785f1153e00941c693188be30ea4012448380562a3c012838d260900ae0158a630906278c54f892112fe08dc1b7866f0b0623b4012838d07560f3c3c188ff150639fc41d8833106a1bfc2a380bf01861f6c4188865253622dc447873326e2235c9ab93771c1a17c434295128907298c015897f004a0e9451389e303461ab43a8873d0ad2194c2418a4a8ea34f943588a9a8d5b24844bf823706de19bc012838d12960d2c0b78e6d10762194a5493770b7f051c0a286108b670dbc337858312b608dc4f78025071a0eac1af83cf0f064d744eb883b10661bfc2a393951062219494d888f0ba24d5c9bb8e970bde1a14147402b8b7e00ac01283a9094210e41d1836f0b6624845318a4b144e199454f80df0d1e329441d80bd10621d443568a82926f1fd40ca493380ee39e2498c0c7250d24be0e1871d288212dc1c3492d84924b7c0fb492b85fa4152493c0eb0065248e06880cf02bd1b5612292a689c7138c7f786d505cd247e6f883e6922f1c443a0490f8efe19449fc490b82520d2c0a38907aa360ed247ec0f901ee018401b80a1011252ec06648f98a9e428a425c3a903fd184e02a94668c23212cae645a38c26168c30848ef8bf658fa33dc67b0795007e00f8e4891cf007cade4617803e185a46ec01f2ced1c6600f87188383007c0e04363803e0d8a465c01f15c9185600f8614918f007cb2a48c3803e57ba449c01f234919c600f86708beb007c2fa487b803e4e3a40ec01f274d1eae00f87aa9033007c955480b803e4a42403c01f24451fd600f922082bf007c0af4033803e00ca2e2c01f0b8916c641b8833103e16c23f0c1a305820c3c40c881d0b6320942d8446388c650923ebc0250d460ea44b247a1827a0eaa3c3c13b03311c261118c8e8e0f1dfc5dd46cd84860ef2347c7830d1d1b26336942a8d6b11148f84655848e230a0a4c1492c9d0b2e2e182ca835f170c0d745bd8f1e570a07dc5ff01f512c634c8d6c88c313ec32a431b848e5a6216fc4612d210b4e0de84b0859b1b346ce42cb8dae566a147c257100d06be36b82de835703acad84107847255e2016c78928a50096147831b005a2434012836b123900961b7802d124219b41478025020e15b40d588f5047e582432387468357041c1918024805b0c6c166828f004a041c12181ab149616f412587931c1e2a0c2bf81af05960b4c0168a73153614f444942cb804a041c0d5831b149616f42b6824306de037c4a5861b03fe02f415682cb2b561f1230dc02f003a04e22dec28f151e0dae2a492fa8357090c14781aa864713ec9c0431b804a16f408342efa5364b12169c4f127010b2e1b780df004a041c12f825b0ada4f24ac087c4851f041c12f825d25ee0dbc165828f06de097c12d838f1202278c121866d10f6577419e82d3137a237c97a81d32bc224ca169c025020e0d141a38933005a074a147c2cd071e2774480828f13c50b3612f825d020e4bdc1b782cb9212289c4e082430cda21ecaee834d067e0b6215ac0970c350a3e122836f0cda037c12e964b266a221432392252a5e0ac20ebc3512705073e2099380804b009447d81cf06de25fc33682430595073e12f825d020e4bdc0eb8025804a097c12e810725ee242449082d310660dbc3c6880b0cda073c0d188d9120204ac159828f1fce3efc14282ef2b390ace017801d02750a3e412836f04be096c12e8fe11a4e3f9c7e98fbf201a3b4c1b585cf00be001c44741cf85660dbc01289210cda181c99d40258566041c0e78793004a0ad418d402584be096c14786dd075e0dbc159823701be041c0e7858504ba4bdc012802b0a0615fc0d295f3059a19b43c69347107620cc109813f06761aec44787091436051c49c824d093e5512166c36f01be097c12d82cd2c660ed43c4833d102a2a6a166c25f04b61b74539857f1076084c09f814706660d544a542cb90f64d1a147c2b3020e073c3c9828f0c8e0b2c166831b95061c442af8742859b4e1c1b742cb851e191c1b782b3270e0ab41598a070596041c7c5866314950b2e0d2857f056608dc0e781070ad256cc52580c706350a3e0e7810704ba1d1c2b4828e856b08dc0d5d34703560dba159c25f04ba041c97b82b2851f56cc15841cf84be097408392f7039e0a3c159c39107322702147c1cf04be097408392f703af25941c7895a839f075c19181cf12c21e3c083836f04ba17044fc8663056202f473f8904839f0c8c12381cf04be097408392f7051e259415a836f05960acc3c7825f04ba041c97b85c11426198c15880bd26d22422165c25f04ba041c97b836f2686170435a883b1426082c06f80e501c61f6c3c342b584be097408392f706de19b4513428f86de097c12d82b521760b04147866d13c50a3e12f825b056a42ec16582cd039e0dac1b4836f051e0a44191857d0056097400e878f26861ad441d883301be03943ed888f0d921c1c15890c91936096c81a85d50646091c0e781070e4209443f988dd0f0e2382383c25b206a041c12886470cc60ab43838f6500821704470949c8d6b4d0c94e82bc856b073c1b7828f05220c8c123857d020e1c8412f8251056a0acc13786b520aa1e3c9a188330fae1e840d1836d087e198c46e888f2232) (ReplayFast.packedGroup 6 0x84631683cf034e0ad40b8836f0cda00941c6949704221d5c4814211804a0e34a4b8837103e0dbc3368e6d04de20cc41d94050efe037c1288291042215fc190897711d239fcb1b933b268a1934161429184861dfc1b7866d01be084c4478145029e1bfc535894512ee1b4427b835b26ea50fc53f41a7858a0ad43588171004a0e341b78a9b141619b40d3829114560f3c543857f0d461e34a4b8aa31066240c4284291834e0b143588a0b15360ad40b8800705820dbc3368025071a1e34a4b8e6d106616c4108831f28ba2a8c1d48983041a126c528420d8f1a00941c6836f018e39fa0d3c36f0d622a6c33682c514160ad40b88007004a0e34104820d033e069c3c69497106e20cc40f82c914ee0a4451582c106421aec9eb42d98f7636aa164c25f04ba1b2c44795890df60e2c51541a786de19b450588f1004a0e34154835d292e5014736883704de09b440f81a714560a461e7862d150e06944c141a7814608241b7825f04a20b040d382910642414c7b586c50bb2010493f42c5856a1ac41b7817101be001c23e8025071a097c12d86dd11be0b1454d8a770cda1604121878d292e501441d88330592084c1b6888f0d764fb4485894e8593096c12f86dd11be29dc09f814706660d544a742c5862200941c6836f11be0b6454d83cf0c5a1a8ca4b9405150e260c551883b0a8e0694a0086ff1062301a15ac6b104be096c19e82b5102a4bd41a5894e856b0d2c15a833f12690ad635882b5067e282a161c05f006e027c31482c91bc60b0c162927e85931fe491a87a505922232212cd0b00761f9c3f785ef0fd10d0e17d910f1ed6135c212961e8683097c12e90e305f641120b8c25f04b617c40b889250682241497a85c286830d0448c892102e224943c2836f0cda00941c686c1104e242435184ba868305c449285f104be096c1e789090682193c0b292f5120a0d0c16090b920a61abc18695f50b72062c778464f8be205c449285c391ea0d3c3468025075212ee35589288683097c1a088f5069e590a1a0c25f04b64bd448283430582442a0b8c5f1005e007446f890502e20f3c484834109761ecc37a8289033204ec0cc80250b8600bc12481f3252a193a1a0c2c1004a097c47a83410d1a414c18685b905560ea40f9910f12521cac88644bb804a0e3433741718be200941c6891902e2194c25d866f89fa576448e44bb8be224640b8865311be24142e1802f04b6007447a83410c4213cc14584bb02721044678465391be2414012838d04be1ecc37a87f7051224241608855105221b432988f50682442a329c249252a0f2c48a41719232237c48285f1124205c430382890cde1a3432987b30d091a3647d802f003a23d409981250b711a1612f825b04ba0594959838b12120b0477890b920a61764afa466f91be2414017801d068223d43c3865391f60dbc33684fd123a1f74a61417191f6237c48285f11242096c14586f500fa00941c6833f0f1a525c0b8883b11ea221c27e8943123917c64908025071a0cf4a4b883b0fb61ac449288df06b6241447a85f112120f3c35183a3123224a447d81a50eb117c647a8145004a0e3416085b1034623ec1d486b7125116fe36e835c863b0dbc3368025071a19bc54b42b381be1b52147c55122b1001e003802500570e34aec400786de00ac3368025071a094414782b301be17c40038a5f11d62a5c2c1878d2c6e516c12196330ca2192441d88330f92219494d87af267a36b495882bd11fa00dc02f80a10b7e03343298212800f17c4159802b051e00941c680070d7a0c72003c5f100560acc147802507461284003836f01be19b4012838d14d229543c6963728b658cc22588da800f1dfc1b780df0cda00941c682512c6e516cb1986510c9a192441d8833142628dc47087c910ca4a6c41287010b061ebc99e92b1057a223c01b805f0142001a337c6512c6d001e06680070ca759c43dd45f1851e009432985f1075225c2329c025075225ea2f8c36f0566037c015828f0cda00941c685f10f1a58dca2d96331076219499e844b063b12844b542b3851e00ac01288fb123a0acc1d4892885671dfc1b7866d12020acc41c88af2b3e1944250890c856700941c6825f04b60edca0d833d067e23d497a8904851f0dbc015866d051e0c744888909056624a43bf81a306de039c2c18025071a097c12d8239077620ec41994a92536517409f82bd0d760c7c19d89048567068c46c81c706de19b4012838d04be0944390823912020acc99d878d270e0eec09585c9107620cc3ed886525360744ab593b926ee3a5c31885e9278a1fcc02082c71f750c761b780df005619b4012838d04b60c74390933b0f1a58dca2d96330c0e172406380c3107620cc3e4929b0f5e4ac415e807d00be53cc2f5828b113e229445085efa45e1edc2d9c89904e60c443078caf01110c761478025038e0eaa147c1c7005600941c6828f0b661a8c18e84830f1a58cc41d87db020d16ce01283a512510a3e1478901051e1c840e3831d8b66273a147c02b0efe0f3c1af81c706de19b4012838d04721acc18e89111232160c07381a50dfe151c9ca83bb10c2193441d88331062219494d888f25d24ddc74b85ef051d0c761e781c70ca60c742a384a11479194e1af8652851f1a34147465386de037c3bf866d004a0e34128963728b658cc32480bf0186)) (q (ReplayFast.packedGroup 6 0x170c08f822b0be200441528d4b08de5372008c2a51a960874008846919e900461528d4b002211a472a4011887e00ec14985850b124c843f787cd0f7e1a140e380cd002204b40b285010dc21bb46a7840729591a161528d4b08d210fc1528d4b0b0a161ca67822585264c843f582650baa53cc9a88dbf0c4e534c71c421d823e0a946a58585043a08942c385710ae60ea40fb45f18b8617c42048cac8be3132c01c8c930b8608ac64c8269031a17c201cc0390cdf0a946a594cd195a11c432782c38996326201cc5c30826353c20382a51a96533414985850b1211c4161864f0072107c65085010ca71b84a56464f854a352c316c5850b0e3652161cd4f0586170c115829302ca063401c841f19421e8c13345f18dda4b4a2e1ccbf0b17360c01d8293054a352c2c2858b0b86176c251843f08e211bc1ea8d0726fe3aba2e1c2a51a9616142c58e4308d2128a284c7e9113235ca117cd7d292a3452115c21d0456142411782251c1610242658dfe8a1308bc115821d044a348c70585c30a1237fa2e1c2a51a96103ca66826919d11426a4a84c11c110dc630c85c4863b32e42608cac85931a24666429386e20a4c1528d4b05920c74271c1f327b50c7618e8293061a0a1c20f431d863a131468a42c986e20b241528d4b0b0a161c6f68d830a12351c0f981110ae604ec21f805509c514261868d828977114470f437186e212ec1438292895f00ec25744bb859237746b5830d1a5204441528d4b04d23694677437186e20c242a98309061634541528d4b299a33642e1826886e30dc46be83091c4d0dc6252949506390a4e28482931bf20c246b242938a1208ac1498225045e087470542938a120b246eb82930b0e1624a328e09081e0dc2149c5090b0e16241648dd728ca38241498371898237fa149c50906e20a4c1868d6485270a946a58d2304d20a4c67443718a120b246eb82a51a960dc439e8d650bc60c341ed8d230222367a1b8c509054a352c2c285871aca0c3467c8d2285930bdc1b8811f057e0b221b8c2bf09760b241528d4b05f607cc1b845ef802e4f822e1c2a51a9611a4a4643718a120dc409b44bb897635aa2d1c33f155914261528d4b0b4652542848111060635f41808d6b03e604ec02a85528b73013404b8d788a130bc428445a386060c1468a4553898235c201cc039008e00f464c40399a5e00e465645398626270a284c3031ac111fe23f83aa89cb0d84349443da9b210f2271ce1f1c8512ee17d83091bb90c762c385890592519418e8d40854b1d8c3b58533054a12ec39f42a5854a16142c383d309c614d429f8ba689c7161c2c283d31746152c5d044bb897e12eca4a84c91d4512eea7884c708d638fa241c05d0f390a9615294f10a66087411280d503f10a9615283a9292a0a940f7811f09c614fc25d85850b12120c6188d0104d213947048e8f031a1bb428044e58b0a08ac3b8833d067e311413f833889c712ec15285850b0e0ea461286b718f512ee01582a5a9e214cc10e82250549120e2c285890b0e31dc2538c7a86e3360c1b88d14879f047c1344371831a35921b7c36f18c614fc635436f8a9614d46324343828e510a1a0c321173614e45c943218a76154c632431f805e305218ec30d1af90b2666d8d1505f63482162c54d0a6a2e4a161c05f00c2142215ac6890d1638fca638de0852312e4386874284bf03540ff420d8ede1d8437941a78d9654a20b8d063061a3fc20adc6a71b2d053e271815b09c900beabe8c0f0a863092003c02f120200bc0a78007004a0e344f783a912b6278c10689c9093a57644ee414f8e4200bc003849b093e053c4e48171063a2a3a0b8c36f0f0209142a79327110a22bc12889e2829f2404017c171029e0a444bf8237058a281c0d382b50d62001c23e8025071a097c15582a9076a20ec4198831104a00bc1a082c305824fa482985d906850b0e51383cf0d462a0c54f94fd26ae031c460402f92fe00941c6825f005e097400e8285050e0d6c4a58133028a04947688e231fbe168c44b889d24a61fc4685906320b21f846ab4291829e00941d486b7153d08461868fe4829f1e340a7802506de0aac0d382c5056a001c1c69497106620e441288af04220a441618a0f04a2126c4fc42c3804a053c0b882b5058a069c155838d292e20cc4128211052220e4457800705820b0c24d86b714a90b0e012838d06de097ca2f84d71cfd0a46012838d07521e444b0885512ee1c44148873f12d6157c1e6897a84230ad4012838d292e20cc412883b0fb605c4121835f05560b140e3820d07561e4410889f90522500c5004211834600941c682c106e21bec39f85331001053e01282ab034e0ad40b8838d029e0e943eb8791041a525c5098211143e0a4638894fe842320ec3ed8237004a0e34a01414f86de19b40d382c5056a05c406f8025071a097c12e8211141e28bc121878d292e18b4241883b1066261c2bf81a51206084c4478145029e1bec4a98a7b07160d6c27b9649256508461b782b502e200941c6877f04220eaca4b81c7107222bc14882518efe1944a2f4211858a0ad40b8800708fa0f3c316825104220b0c4bb820d26ea28f424e8a7e85871dfc1b7866d004a0e340d288ad05230dbca02866d01be00941c68e7f2c6e4d1401b8ca284a300941c6836f14022584a4b9405041a20ec460883126ad) (q (ReplayFast.packedGroup 6 0x1de03b80fa85a71c541694991812a023c4c6c00700650a9613582a4802b0f1400a4989846e4cca398c3c50e6101962bf8064819319b4064498784ae59c21d3c3a71a39193e1d7864e930b0924b1e42e18aaa2e9a0ddc1bb05c1260e8d784c9202525ee4bd839b073a2dea4c0c30905ee417a4bfc3372ac2201a4bec02510f622a2495c92b04b60cca4bdcba7073230c24bbc97512ee25e63d38bf692ef0d346209517173125d6634834d181d25ce4b98b33067e2cf24b9c34506962fe24b8c44322a90b8601282e107111dc63b8822a92df0464115496b9e021144783496792ce37241cc8c0292cf37245c4496583760e0a17cc23f07361e0c9c942f585ea402483d82f92225258e7ad844b21390b8614d82e1070d257e4af8f1292c302d414e4901920240524acc54912b1257e8c7907d275245e24adc31d0d0925662a5854d173523fe47f822e92af02dc21b495584720ef24a9c0190c39254626584c522d50a9603682a48a0b0f14282494f843e02ec403494d896e4c1a4a5c38903761e1c1c2477183821dc24a4c2c518c615045ca42c58a920b1236cc6d90c09251e1d6822a928b014427749438a6a2e8a4a0c07702ae0fe2004c5eb0012378a195c32b02c524fea7c8c0e87c30f0c1f0493b92763e1a48ec3ad06fa247249dc44b241924e62b989170af524d68a08f7708a244e22fbc5f70dbd24ce368816292571b6c19b49298db64db2492c8c5195123ee26e822e8e2f54ec584812b16310e2e1c5871711f51c6e38b871b0c2d248638b838a8c8b1d9c32248c7918e1bba2fcc5f90de21b4c13c46458c8a1b6a48ec22b123304543c3471d8e3a537a48ac587258d24461ff930f121b350c426490b805203b2349c693118923b639b88ec90d321a457049098db608ba482c76706f20cda17ed05305fa3ef2481c4f52d15053e100814e8aef4dcc2bb490189961a9a47fd3910db217120c1ce730306553a47ecaab068a2b5226fc4df0455056e372815a91f71c6c2e248f59d262312478c58711df0c7496348ed8e7608ba475c24903f123a626484cb2295238e2638ffc91c3132c26491ae8db71b6c36b85c48a5f1c640e0852e8c7f18fc11748dfa7224b8a46dcb35184221a461648d99cc23fa492b8ed091af1ba4375822e918302c407648ada27a1b948c548a9849207da453c8c70de122960bd81870455228637285cb1a052276302880a90c3209c3b3820e90a31b4c3784829855e15ca413c7910e812076403822a9033088410c81fa854f1d9c153480583da078c11548018bd643123fec30d1fe50b8617085c48fef36d42cb87e18932128a3eec5cd277d17d6ab785f4831f1c5c1c3417f82fe063c11547d7854a09e23e6c8cb04551eee3dd8aab02562a9a3ddc12702522afa3d9c80b0e7d1eae3fa927a8f4f0d1c0e947a3817600ca294c7190a51076e31381da8f3f0ddc1be82b08f0f0f3c17345258a4a1c223bcc7190a5d1c0691d868128c9060e1868e7282ef01440bb818301561c0406b81dd00d51dc605b843a8ed717746bf476384324df23acc3af02aa08aa3abd4090d391d463d3892b1f7d1cce094834b0f1e0e64aaf4701800e02ac028887b01ad1bce3c9855f0b411b5612681572b8d1b16243930e8a730bc429c46bd80ea01c411546b985fa50ba359c02902711abe27781dd04551ab617d8dd88d4f577c25f84c720211a8e05a822a8d2710e421b863f0a5913a6201841509d105ae0b58ee680230044499468d802223ba344c0112cc118ce00886328d0b004460b466f80224182329c0111ead193e0088e2e8c5b004473745f180224d2a2e1c011114d162e00889508b13004470240ab802202aa2c3c0112cb9161600891f28aa70044b3144ef80224a9220fc011206d101e0088fea879f00449da43418022506218ec01128410b0e008881c856b00449db406b802201aa152c011259d0a4e00887aa84d3004440c423180221e7a117c0110ef108ae0088230844b0ea40dc8567186d0876a0f8340825b1e54277967c80230874008812d082e089474784c3054a352c6a382691a0e11c43164225825a0874a4a84cb1a8d087610e840d00210876721812d882a004201cc5f30fc900460968cbf025a08740968011195a00e41499601087e111418e94db19690046112812d00220cf41528d4b299a4b4c649840f079e4b6a112c12d00220cf43b187710de2103c6568225292a0b0a112c12d063908763378c92825b162c008833d054a352c2c28587025a15c42b9821d081e393c3fe421d843a004401c858b067a1d8c3b884c1099608940b2946125a508961498c890fde1edc2ed803b08423324658949529d234d210ec5870b0a04b41528d4b0ae21c842c58011007200ec1498589056a176492687ef0fda1edc45486b90dc21b942808d4f02ca10146648e32825b00e4149843f2c0200ec1528d4b0b0a161c09685d9249a1fbc3df847108de116467a8e551c72089405094e0825b0a942348d4a8073360c01c8409194100e668a822f0072353c20785528073327400884070c0e0a946a5811f04d23364a66864f1ae210fc3728cd48023170c0088039081235c201cc039002233642e1822b025a1bb42658268825b00442e1822b1cb6132c68a40119d2217c401d85c304560a4c008812d1a9e107c203818d0ca64b4a096c6ed081e396c69740118072) (ReplayFast.packedGroup 6 0xcf43538c6508be1d4465a852109f631cc3978cb9a706259a65ac9ab09e6253e38890e88a43117c012835d075e1b6c19d86dd042e089c4a785010b161484b3a4cb1a656246a656c4bf1f2505be3e7883702dd31169c18c44994b1e4c3a187670ed2202c1ff8604994312f43174c8f991e131cb2d4385870a0e0c3ae82150b413276171868905ca0454248956e9937161c96548ef89da128424f84e1258e54b44774c93898e324a16bd11f21fe46a416b91a099332a449324c93897e46aa5d1c5550aae14f45d14c8facb2422a645d1b50982476260bc4c7097e3c62548c4c715212a5e1558c7705460ab454b8c7313e609240fe81b9181a198c62a85358a6a152c6154c0d982e303429a8c0e98a70e3c6294c5593f60e6c1c78c5498f30aac09b875118e531de263916c96572cac1c98b388523432c1484c65a8121a746324c7398e615242a6854b16ea198c5c04c7396f615642ab8c310cc6303a632c38507061a64a86472f8e5e402a626c66d266d25264a4853d0aae2e82621c02f18612c0629f8c43160231cc3a28c78988b4cdc6404c43872614fc6274c41974e14fc5d04c378e261a225ddcbbb083130ce3b3876f11fd305e2a4853d1849301e0fe81b510f52eee1f784a282a3486c173815103292a3654694f51529117e22f869c973707fc96094f49303138496b490fa436243c0ca445fa81248ea1f9c65d07e6117c1e7801e8c5f260431744bd897a0c245cd44bd897a480454d87bf0fde3ac426390768eaf1d5c353813725824faa5cdc4c7139d2e4e17b8edc9713031c07a4b3d9e8a11148024b2f896655bc51b4ae5954a1cd4556caad05ca55bc3444aad8712252c110956f14452a96270857928120b92551d0a5209a427416b905c954312d448a855f137d2a4e2708a930af12a7e93395cc953b18dc6d44a9b9b56033405090f6953336ac06680a120952a5654a8a9785ee446a54ad11305f641ea3b9c7670ede1dcc47f4947928e0b9a549d40905d12a4625f91a68eaf1d5ca3948e991d21114265901a8ee318dc2458770951f080401285730e6a50240e08689091214c2546c94d0ea12a2e27587870ea12a269a08e0c950f111422891d0950b153c29b835118f92a0e43d92cc9503074c1a88b2e94ff3b3479084531d892996532892c94fb4bfc81284c1202d29ee38c8530916700f402f88b294f3256482d8c6a94ef10c436d4a6b94d6074c1a38bf894eb0c141788fe6856b0ad45158a0e94e702c44524a71886215ca537c80b0e8129b6008822b016200ca535c33f069a310a534c7f500f5299e36d935e94cb034406787f525991a8e05886a2941f0ad45074a6382221622530c3770665168e2d188fc94bf008c076811494bb122c11548018bd22002288c45d0a21296e9c18c6a94b343045a54a5788a23c72474c4cb1e8d238e47488e31fe925ae4b58ec094ab089c4a74a3f9ffa0c348384971947e0d2c4b84a3b94762954227845122c529567c1844d1efd294ea0b94092c5129469018f8522e6114c8b744d989b2473a527c2f706163f9251fc1d306a22cca4b8c34d16ad11062208a3f089a25c23eec7670c0911068a791630882455a287c3d50a1e1f7246fd4a311bd292e8a5960120e1291e83296012271290ea409554947f452c2239144947b02ac06b4a3ba29e452c2298f78946f161c2594a3385e2415a517d1f522d928b688482fb20cd28ae14d85c4945315cc48a82ae944f452470f906e944b03b41184a23822a0b9a510c05509dd287e5028a02943b250420c4a1b80aa230a114c21b0452066a50cc21925c9285e85584bf2149179e2f384d4942b41bcb00914894271b6c19c4a118886471a507cb370b89283601080232c360042505c5cd0ba64592504d30f0831281e3369334940b0c0c180907a8ffb1ff48324a03a0de0c2489e4a01822a0ba24ffd5dd077a27f63c48c7e92870f4c2a5894293f7300c1c98c3093f30e3c1cd8c4c82070404081912e93ef3f7c186904293eb0eac4f3857493df385415849e78e3a0a7cb4349e5871e0e6ca7c8c5493c73f1cafb49e18c661c9a4eecda311392766a7c8c3093af3dd47b049d5a14a13147e449d389e65902095c12b02522c3a256c4ad16ea0e7460a49d1864a0ddc11549cf85ee415a4e6c2f71e991d467c88750895b0e6425649c9a23a469c8cf82d721f92716ad396169233087c48c49c3838214c2322c76f0c8924f649e850092df0ba4ab78588822b04544b74901846204e2353c90109921a9a4e0c7951bf507961bb81e5075526ce74c8875a42621d44d984411ef526f62e793ad23f51496292895a928f046408a894705c926ee31d843a8c7f1e34416463b8c7618fa40bc5170969142e40b850a93730d44ab649b7875e1b4c31949b58b5635324d9d2131ef1229e32f88a693633d8c26b90bc8ea71d4c9cb49af8f2a54d24d5c7910e8524261d78908859b0b3447349a78f2a128a1bec56703fd0bae1be8e1505d526968d884cb2055268e3b3875d0ddd268674996872941267e3b787690d3e19c24cec46f28fd266e4c196012cad26663c888c6932f2e5c633952318dd13862dd84e0932b40242649188917322e491e948493270c24b004919842e07da032c23900c9032611f80c886c700941b147d1847e1f42487c22912310c862a883208e2b150c48744658c2a593207dc4651c25)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106411680230446086ca3781f706ba2324098812f0a5e128c2b0938108c6138496b81c0804708b41428287002a10640e4846f09be0a8c15582ad059a166424f859b0ac24e0423189b509c226fc1f889a3135e0d6c55686d11b2628dc00b8023117e04e454543f186ba250448781950a320702166c22d050a0a1c00a8419039211bc26f853305460aac1568647067a2eec25183f1091e121c1f6848d059a15c42708e5d28120b9405d897d06ba268c72292cb0c590b3614384df03920aac01282a3055a1ce42b38bfd0ca60b3451b868906ba273c45f422d850a0a1c00a84190392137c15182ab055a08b42cc849f0b3600140e4846f050e09ec26f82850556009415182ad0a3a1a64377835b141a364a34cc46f137e13844da8ae506ba25040ca92150a320fe40e0846f1389147632f865b11fe26641ae422d883211bc0128bbb094615ec2b9848707da123439c88e728120b4c17181c1000a24520e0ca95117d00560e4846f050e09ec26f8533050a0a8c15582ad0c8e0cf42cb83ff094600541ae84f303821474111821b045a1ddc0fb849911921acc31b843b0ace1f7c34c86ad1acd1a661d689e48a3b0aac15182850392137c0e085970a3a07ac2998647067a06443a8845f1949147626f835d0dd21bac37081c908de165c251828505460aac1568647067a336c2b884e11cba502417281f70d664b2c677851d0fbe227435b8a5a83830d74375846f0b2e128c19e93db0ae6093ca0481c10a66191c64e862d8ea20646a7c8698802b11bc2cb84a307fe06340c8818109ea015c8f581ab06c615cc00a81c1845a1ddc24c851719490056012859708de06440c683630ae60704a0485030af61ce40c084a308fa14cc19e8771151e18b415787510922245449f80fd197253bc59e825322ce45a47c290c321ea019c050863100292cf62658b3c938b18dc6d38eab0166491a47fc65f0cb61cd4b0589c50d1a23fc03b921907f133d60bc822a939f1d440bc9208913b273c900889d29de11148ba917f27523c324e7c309139e0fd626083f499df235c2448e4499b70aac01282a30cbe1cd42b3865317fa12443388c9d0b161a7a63bc1eb03c208aa4e2c7350ca61a3433a44df98ee0ebc0e4828505460aac156846f19b613844da82870832271413d8599093e166c1aa8ce907f2008c039801709be04e46524a0d8af204dca048a0d194933a636e8a8d88be21324e2c571281214cc20c833d09460fb42438a8d127e27141e68c5499b70ebc14282ab004a197c32d87350e721b6c117960b050e106263bc35718ed32d68488f55088a420a63bc1c905460aac13d835518ed308e61187d116711ace00c86b2994b3f6453e95f913c631e62f5805f084b17642124c778b2e329254bc6dd08be358a47dcfc30f0a2edc37c8ae08a334b5c28c88fb19350fd61fa84451eb129ee4da947114f5266e2ec9479249922fe45f89c9138922fe6e389c51546580422288be8f47128c297c3f1091e121c3d143f58982426a1f9c79707e50726155852f03920a1c151833d1932148463283f5287a268c4d5938318a9260627084a324ee4b2a1fac2ad055609ec29781c919320a8c22f898103fe044c143828506ba04c41fa4981a42e1b7419d875f052114be0e4828705460aac297835b134626ac474c13719324e6463282d08a5f260414381c9050a106413d82a305560ab419e8c992732260c2978c6508be3e441ae899b087e2a5c474849f075e1b7431b8eab284a582c0148cb50f26245254bcc790a4926060e4833d026e14be15182ab19321484632845f0a5e4b84168452f8556148454b8525a9f2259a1fac1ff07ea4d34250938113010fd620c9207242e07fc01285250f2e0a441fa83ed0066232c251845b0175149620c865f0cc6128c5dd81ab07da121c29794908a4331dc8c444df89be1dbc26e891489bf18ccb0589150a4a137a16bc663177632820e4c2ab055a14840ff818d038e0a1c13d828505460cf416b86e106ae1bac37484f909e60a4466c81c89943009432f880b0e8507261ff84bd0391227683b82fb222107266478d510bb247ec3f78847113a10fc22d8ca1039133669f5921b195b1a6ca0b489d991e191c270921b0fbe18bc1848c17192648049d492f91c411f7e9c1869997f22edc59980c9185912f6012865f11390a460ff802502260a44a4892cb037216dc2d784e10d3207f43bc938b04364a3c64d42d783fe06349039217038e0d741d78ca509da092c9a6858b03fa4b0411881b5027200d41d783110942127c2ce861d12de0cec3b38743191e17648fd87e7245e0b5c31784bd0aaa14f43588c7c85af072416b85550a7a30aa16bcf2f10ee322c3ef8de305ae111486b4ca58a021b7422f8ce88393323c6a885d9249a1fbc3df8847194a305c64992d1195a2a6c6d581c921f53296797887719164b4416b4757804a3292290d3db0a4233641ab835b09f2093c15182ab055a1a9c3ab8c7918ca336a1c0c22b07022802674c3ff1ac5336629093db05460aac3538c6508be1d4466c84fb18e6336e168872e99b30aac15193db0d4e117c290827b06ba1b742808cd9096612d434a81170675336615582a30d4e117c2508cb4997f201c19d4cb58dba1a9c27092c70052045c19d87672a3a127c74c489d8e861da444e45218cb6197c156828527b6015c13d82a30556) (ReplayFast.packedGroup 6 0x74c25e878509b211dc28cc351163113661a88b0a897b0d4459a44af89f62ca409b804f09da1e4c204859719421d0c2db8711096633c2194d49b051509c608a82e28447349c184830b1f91040eab989e0809f00542358023009e092c15582ad269a0a8c00a85e104461b843ca84f9287a4e04994960708160fecb1182df2b8a2324752942328de26dc4ad82e31516266428c85d9098a040c8de8f2d1f4e13648e142238046013c12582ab055a005419e94e303fe232448c8ea503ee15b411184e12c0e12bc1ae8a0104f61d4436e8b4281932cb45fb8baf01923042027c01508d60054204827100460ca412684e1002a178433282a30556001c994925f0036013c95b9449166e4b1c1688a7b0af22652194c27109c226d400a85e10cca571401182a3055612f43708795136e127c19482d105ca0a1413d82870dde1b44994925f0ea2005c1fc91771e2241ec8c590c70be622c225ec01504e2008c15182ab055a0cf41ae827b0bc2199431a84e105be191c994925f19d2006c96384bd15265474224c49f0de6349c22489e48de72e8c25644bd8ea22d0a138c02305460aac00a85e1067a4ca492f801b006a013c25e8165049a4b8424f9361256e1bcca2483fb0a663454a128759258612d4171827b0ea2074c3ad899904e233e406f8ca50b5112f600a85e10046196c00384bd050e272225ec0150bc2497c027803500364ca432d802305460aac1568007067a0d7413d828706220ebc36d8ce907f61e4c32d8913097a127c55086750bca11d44ea830904c2074c3f38b79245e3d9cae693fd1e4914667e4902b1db24ea480c44d980c21cc223ad009098a460a011c023002a146416f82a305561784235840907f6588c26c95c509c212641108b3706ae0b9415582ad0bc24ca44648a8f05a211d226cc46b0945008e00a846b004511d615582ad03fe0aac54a8c73231108b60da80ba8047005420482ab055a008c69081ff0a320a8c3cb80150bc25714332832905a20b7c323833d081a32749b0822c865318d41d687fb118e252a116c4490459008e28c8797002a0b7c15582ad08ea5394b108635065215ec72e802303ee140410d84d90c652a3e464857a8653146400a84752c4213843cb82df0c6a539423a82a305560ab4850857b1cba15c400d81f71152391410d835d258e18cc1948ce8918f0ebc19386328a330aac00380150bc2196c13d82871a02052c28c8791118e0ff425e4519802a10241558d01050a198c15182ad002a0cf4691851906aa4adc96181ff0bc2191c92f801b05c61d4416b8c7329f1146615582ad1a02348c0ff828704f6005419e835d0bc2196c28c814b000e0fec30285c5151e32e44ca4d018cb6005439c8d07002a10246804d29a82e55c2680c7350e720054a7282850cb6198c15182ab055a1784323833d1a520d5495b92c311523402695c93110753406a7285330c8e428400d82e30ea23402694c4a304f6001c19e835d0db633bc48486712aca14cc69489190ace0ceca3293831a5634be693830913a934ae0e98b330fa2307a694ccb91a02349e804830d20f5348e3318d21a9c6005268ecebd061a3aea2bbc5770755346e15295489a0f001c2f084091a0d34562f08409000e196c3c88d078816231a681cb8b265a259a680d4f905ad11267c4917b08924622257c24d09f60652138c9d504c21f9c3f7922f0f6e33e413884af1e4933e67ed84c521b12e8e5d18cda96f32de43e88b0a99df0fec2048fee99b740a426291d28db3001c1fd86d9094528a6a4881b9122901ee514920700f532962ec8420993b0fec3f04c6b8b3a1e5a626c5d90bae172c8464c33864e0de41174c23861a4002603c3ad05c52ece5d98b7c97771d7c61985ff107d2376003948111b92ece5b08b0b01922dc25a1c1d32a72308a59ec2fb1de92786635854518f517de27085f713c10e26171869b071101ce03980ec96032ecca2f8c20954724f42df4a8f8db60b74a8f92c894d329a40194a5d907a1eb23adcad515b62b5c5718ad90eb62b7a434cadd10d22aaa52dc06121a528a60128c071309282650482d6941b51c447f4a099822281c5d749138ca612f216bc1d3176e2dec6168c0f12262b82169c4a30cb600941ff960b07da121c1f782d711ce28a4169857292174854277890b027527fe27d841893cb302c608874515b1273e125856b27e927263ca88c6938b092c4b0c1fd258225824dfc5990c6638ea4cccaa320f5265e3c9859707fe12f24bec03d008e3b3a4a9ce5d12fa15ea4a4c0cf01a200ca4a0c0cf01a2092443d89368e5f31cc39742c5858a2522493c54b1601245696594910b6e1de2487c18d2989202e1688c650d4d1a7e473880b0d3d16fe2df850091ff398c25148c9844208640fb448f891e106245fc6b30272201c088833a8a5f14bc20c4381864a0c9c1c08709045522761d682d08eb71b043ad4781893e28223bbc38f07362d0a36cc5f109311ab63368890845b265c11693830cda2f52116c22d132d1a666228bed0cda3202316c7890f021e2c64245f181d2249a297c6332c1608ba28ec2dd25ed14663b0957e89bf04542f8446392a61dc21fbd383185a31345db43f1a44a20e44ff42cdac2e2a8cb0089c8845b379499b41c987ee1b620e0cda714b9008e2bd8e5d031a22a200ac28709be072414282ab004a0a8c156846f002a)) (q (ReplayFast.packedGroup 6 0x481489f4329991e0bfc43b42af8ae6194c24b82ae829b00b404b91ef00c606ec01191f705460ebc0a685ad0b5e187c2f0865f29ea10643cb94090946582c1f68c9b0ae632620a6c02d012e47bc03181bb004647dc37792b3000e0b5c04b86ef23ee196caa8884d000e299c15192b3258659b40a642d789c21e5cae282b529e9053604b91ef29c60ebc32d86db14ce09fc7d286531931018e0dd864705ae018c194938280c70a8c32381bb004600b416b81d3012e0534b178233141210cc03193828867178432f857b10161cba031c647000e008c04b819909ea1e24b1782330b2a22144578b01244a220c43692df0dde11dc145826b04ea102415682a303321d8c14084a300ae0664639876302ca191c00387210cb6239c4948683035e554403182d388661a9a0a6c09702ca0ab432381bb05ae074c3c482d309ea31cc2c78883110a21b44578b010d7e11140a69382888b538c2d7865f259615ec224414d8c8e06ec011802d03a61e2416982d718e6163c44288af0a4213d45809225110621b404b86ef055a0a8c209828b04d61114110814d05035714506414d84421afca7181650c8e001c390865b11ce24a4341955100c6177c2244063894611f41ff86bf11fe0a04333814d11f61354571806100c6091407c444585a6061c0168759000e06ec011864705ae538c0e9878918e6163c44288af0826148427a8b010d7e220c43680970dde0ab415184a307fe1244245847d088a1e5c50784ae8a432ebca2f8c10895f538c270857b05a24b2c43b444582ca0ebc390865b11ce24a436d86832aa2194c14084451e5d0b4e0168155012e06ec011819b04664acc37782ad0c8e0b5c1d78a09095e187c2f0828b2622106425183ed05a512be04b8023000e0ab495986ef075e11dc145827509465854169d4e311aa3e7c20c857b0e720b4a23bc2a304fe299c32d8b3705a25762194cb4b08ee56da016c1bb0046191c0168b29026e0a8c19487fd197250242b982c5147d0ca65948b1307ed00b60dd8023012e00b419484af0ea214842f0840f24be0a2c00b801b25125302290c751040233c43a882010606278a257c64718e60b5ca7c82d703a60fd6a068245068e2eac5038bfa805b485419484f5012e05940dd8023005a47dca0a921b23f2579a016c3f529c64854011864703a631cc16b8789005a51ec3038883110a0a2c43688af04d609e4ac38b0100da16dc4da86010d7e4b2c32984499e5e0984222c05d2af50ca619481370376191c1118b2927060b5a194c1bb0046025c0cc92b329c60ca4270921b0af60a8c1c182d10a4100b60e9802d05ad0ca60dd8023012e0664a7192b30c8e0a8ca1c941503a60b5c639802d0c0e0ca420c402da8f6220c45d95db005a2fea1fad48123d90e164ac92fa84c3323c6a882610fde1edc04482df982e3cba140cc4d05be0a041fa908d2092421465a82570c620f142f4891e8503354413087ef0fd21edc44c808905023c7c372899a8503111479582811e450b7e16f944707ea3d4a16fcec509823b1a118c0070f4610620e5d139098244ea0ddc1bb0462013c0e582ad05be10241d78137133a167c47786a685bf26d416f84110bc2103c92f954905150b7e59489b51952104c20a828b04f2267424f802113650b5653a959c837708c40e582d5054606ec20688e88377072c25782d5009e18cc32381bb055a0e1415189b5051609d431c85e105be1cc400387010a521122257c1bb05aa013c319827f095e0cd4199875f2b9512bea84840b129906ee16a804f0462072c2708b2903760a8c1c282e705ca046459b806f0cc90b560278633039612bc31a875b04fa542416a840d12990b5616a815913211d6e0e5804f0c6618d425782a3136a0a2c13a875b0ea249440e986f3115a58843fd82d08eb712bc31a804f051609d40e582a3075e0cbc3ad85e1137d1d6e4da86398e621bca31ac28903961c9c31c876b095e013c3198007055a09fc31a833314aa102c02b46358e4e18e430f863505b62a4a31ac00709c20ba491d811914f615e2257c04f0c6608c40e58b29095e0a241518aa50ea20b540e98991115a259416844af809e26d40dd828b293609e420c8017214106ee02784e1136a187c39386350c7206ec3fd82d1227906ee17381bb05c90e1602791f70546074c1c284ae8de7106424f83f88c6708c409b45f7860211da166c4fb049a127c16642d5a3ee06fc16a44af85a222b216ac2d1115a074a166ca1d033508c6230809709f609340e584e1009e066450c8229256608c417382cd0eba0e1c1688097143208a40cc823109c20b9c0cd800723ee074c456861f0e4e51c431c82ad11260154ad38ca8859b138423089b5012e4d5436f84fb049a066c114863325ba127c2fb96211439072e16681cb25c2157c257804f012e0b549aa94e32922594a166c2cd03964b8402784af0f2647dc151824d093e025c230822915c90b3615682a303a6196c3c981cb093e4b842af8435095e1cd4126804f012e118416a822926aa4acc55694e329224b0c166834719ee569a0e5c647095e013c15182ad0de6280c0e5474388160a2a0e5c1d30c8e04dc0e5873117663df406480c70f763fea398ca8d24a1072e5bc8f7d227a072c7fd46f3969656dc50284768ddf186413b828a895f197c32d8007095e1b6c3c984130b2e265c13b8ca088ef) (q (ReplayFast.packedGroup 6 0xb5e0dd921b23ed052e50f814b144d0a0652382812c020b5a14ac09f1b562d0414a4323898e3b8a185c8cb03f90a4e20a95e684bf11bc0114191804611ac01184a10c8e06440a581ca8323008c0c88015000e47dc12f813684b30054003849b08265634145825912de47e400f86ef1445097e08882a304be486c65682e284bf005408886630f2e0ebc151849b082a25bc3778879003d06460c884a10045034e069805683230054011864708de097c0dd8b1303220fda140c6e522e106be17382e502324b0a0a6d3831806309460f867b17f103261aa962e811f104c0024023809e03244da8023000e06bc04784fb029a538c00384fb029a04c415182ad012e4c5416692170ed6224a0a6c249029a4bbc06887aa844b09ac0368292811f0ab401181af01921384112828129c604bc0988249000e023c0fe81b9119612e4046805902ca0982047c2ad054604bc098824903c215c4a7184e1000e025caf292c714f61774047828b02f609ac03681cf04550a0600382ad02990896124800723ee06eca7a8111243604c40db8759039f17c425141af819213840e782ad00460c2c9a68225035e4b5c140430b844a06bc32381ca844b032427081cf23ee53d401182a3282e06dc3b39409055a329c90d8111035e191c112824b17361acc09c8323074d08962b8921703fa0ce4119826b044a4e0c3558698844b0c2c11283ef140e2c0a1f7c2250cda1be43bf8c4486172fcc5928beb267e2f62112d38318fd06be0e780c900460c2c15682a303a613843238b292b6e12f40d7878504960ca437c945f04d622d441e83ef242e2e6c11243ef897a1e140f086b3074e0d445959632874f27cc16d8b3713221c9c14543298a32074a0d7c1d3169606bc4b8854f03ae2ce2185c023019213840e791f729ea06dc653921b02220a8c1569409166e1c9c185824b03fa1acc09c899105160c8e1968c77093e5632185cb4b12e215c418082d30a9e2a1429b8b5285a70c0c83e41cf80460ab448c81bb0192138432381cf04965a3c752942305d212e41128280855f30541c98c0085035a4c2768b42844b074c59495b7097a0ccc3c2826b0df214620e7c023055a07fc29981bb0c8e06bc0e5c31b07ed06ee0dd830306020c147df41bb8ffa0c241858fbc835f074c4b895b7097a1b9472540c9809e03220a6c24914ca4bbca1180e98126023401940c980460324a8380c90046001c074814d012e538c0cc414d8192538c0d780070046032407482ad0cbe196c32381ff12321ce439a925f2c0e005c002814d0fae1d0a0a6c6ef125655440a5969281d30a8c5fe82ad0cbe103c20883fd29c60a2c53281ff0a021ce439a925f0106346a064c0230cbe191c074824b2702073c19187930ada0e9c24f875721963284a1282ad04ee212c594941510ea03220a5c9712b6e09140c840e98046191c15681af01d2052c1248097256648440fe85330501052e15182ad035e03a40a6802317fa191c00386b3037608940a59217066e072a112c6470e721cd42b381cb0cbe196c36d925112120cd4a4885fd0d3d06ee00281d30c8e48ec08894f52ca62a4464c89910e1a1a5c4b895b7097a1ce429786071c950536011865f0cb6191c0ff89190a664c1c22f892b050103a60d7802305462ff4156865f0cb6191c003814d037608940748929181a0a060e9828107ea29aa140d4f904630fdc1218ae081d304bc098824929ea4fac16583af036a07f43ac873901d225ba0ddc1af0c8e06ec280925103972ca43ef41bb829a008c1518bfd24764fac90f815c8323074c4b881d7027905360d7802305462ff4156865f0cb6191c0ff837d123214cc39c814d0492025c0c9414d800e14043b9814d066e2ca40c841af943e128c8fb802305462ff400381af29ea1a5ca0a8e77075e044491d921f055a10541ff841305160cb40dd824902622a0c23185f1045906ee1518bfd282a47dc91d921f127906be1518bfd23ee48ec90f82ad1232287c0a6c41507fe104c966893d29820a2a09ecb35140e2c62047d2b30461018e2518401093100b62a88d88804706bc09e80630376008c01691f7029a128c140808f03961ff416882a3281205761ff893c811f023c13a815d03550a060dd802300c6053425191f7000e00b432d865f0db639dc14082dd039632e43fe41cb835e10240e542818db61714338861904ee0fbc30241cb8376008c031814d094647dc0d7813d049e001c01683af0c8e2d2cadb82ad082610541458057065a1dc42fb830329dd06be03181bb0046287a0a6c137027b018c0dd8023054647dc22f813d029a178432f857b0d4d05360dd8023027a025c3b1814d050206ec0118063027a128c04b92df0ec600b437791f7055a0a8c0a680070cb64b0c4738a672cda10248fb845f00ae06bc16980ba827b0a8c03181bb004647dc22f82ad29c6044409d8019027a16bc32f94f50af632a4a04861d058a0ca443a413d829a538c15180630376008c8fb845f005a025c3778007027a088414088e7055e147465c81ca855f0a8c01191f708be0ebc32380070cb6239c36d851d069a112415784452bb10abe32385330ca6199c15795d88893259c5f58ba5270e31fa222c2ff191d0b5e372907e855f0ec4681413d804647dc088813b00324854a7182a308be0ebc00388a505ae03b432d86db055e04f416283290867) (ReplayFast.packedGroup 6 0xac43ee80b10ada30bc3a38db5094603ac43d948d082643045a58287144d1f761d487a70e8e30bc1588db502ea15b403147d7863603da3e8c31b07791c2601287088f9f0354068925e8f431cfc30a87a08f974b5c386873e8adb0ea42b687470f4f0ea400f47a3ac4e0d723d0c2a70e7d1e1e020948b29d91dc63b888d08ee736ac3b8d3c329e51dae94f895703f11ce633587388eb740d417d90ba8a1b4b1c64c438183861c743e5822a86db0e044a342c9878e0b220d8c1a5265d05ce2a9893282130a3413582b6814713e40e5408186a21e1435f866d01be08f40a385812bc2501441b883b10661f3c4368213111e05cca1680a30a1a04241b6807f010206c23abc77f0ca250a239dc3511961129e35f86ff094e3714a16473981c208f41a895e10e6b4cdc41d87c910ca52bc07b4731aaee1b32397d381026d1c2630a88268df318a414b46df80863aa236dd5ad0d911b1e5a3834b181d1abe7428d1f19f51a5634a91e88d3f0d141a58bf68d2b1a54aa091b281eb489c07a46998332093450d4695889e11347d746938ac250da33dc22f064e1a22339c08b256519c601d8d548ccf04c4097825d0066232c53946638ade07fa034c06901d918d631a9599237d197e935926d286d1976ab485008cb7091c11f8b328ca7113c4eb46458f2205d461b88268bf7308c83b44938bf6124a31cc6a70b2e4c1a31bc0a1013e440231ac5e90be64372319c73f25e22772318c5eb04e517fe53b864489bb13742ff86950dbd188e0ef8cf486eb0dd4138461da7564222302c287033117f670f8b3c88cf175423345f98e2617de3c987408beb00942f18a6e8b1f05e42c745e78baa13622f0c73b0f2d149ea5088c4816f122405b85270e11177e38988268bbb0284b35419d8bae06722cfc25b00f200ca2c8c0b70871149e293843a8b1f015c4494531a5f630b208ac1150a61150e1848b928a7f0cfc1a68c468a6b1e9c5fd4531944655bc222452f860a30e228fc51f12ad1486543844b2345147628c83091b5d146649d8f8e89cb13947cc8fb5089a3ec2272c4e52372113c8f244e588a611448da443d823602dc291843c89c351043d044d98b96174485a44d59dfa0bec77544d1a9f230b2148d103231244c48f090ab23a618a414844afa1620bec89b4499a24e0bec84b4497a2620bec85543898712054223bc76d0e8111ce8ea84c5205511ae14c87f488c7364c2f781e10021116e3a087dd14dd115681784511e9111267ee84511e7d053e7f7814e888b301c3c34433a9f22b82208c1df02650ff617d910887e725746f743ef9dd20bec77d431f9df20bec77342d39ee20bec7ad402f805e310a152c2ab003d08761528278805f0c7c01785371855040e081821d172a2e9c2a18ba0859b08bc302871884c313640e94259825e0892119c2331862155460742338a92152c60a422995962b7c56b953d15b507de6498c8a829710cc18082d2803f013c0a5846b0046007c0e541918b9e34c4307414b803e072c0118663003e072c0a5809700461974003819105160fbc0038023045211bc250849b0f2e17d42c38c988397188437a4191803e001c135827f04fa01b498886f50832052c011860329360b3432e866117763e841f9936c82db370c5128134827b14d4618853f1849007e2048415055a096427f84f9003e04f415183ff02da04dc0dd8c7282db188415389ab0dc2257c09b880a827f152429e855518f5007e156825909fe04f40ff86b30c420a9c1519417240e485c0e389ab2baa13e427986e10c8e001c20a83ff081231340b6843f0cc2116c24d819126b6072c1fa801f006a04fc64741cb839614d44938c308397323c16f8c8b2c024ea48cc416d89f2260447f8e9d0c3904f6237813c827f387c8fd87ef0f7e0c2454d8f84827b001c1308621027e13e409e857a827f196c09f413d8526098427c84a30c42575415382ad027a23fc110822701d623242fc87910ae22604298413d84c218840038637027a04fe39c88a6827b098427c84a309162a7420d82a30c420a9c69482ad0c8e15c44da84e10a2e13e4251847d08120a4c1ff84150c42502c27f84f30dc214cc09e811f29ea07ac63b91f70d7a161409f85f906221dec0e5816d15c22ccc11e83fc82db163c4418881110a1f3c436885d115e1484580845503ee32243f387ed24ba208c1a9816d0982134c26886c71bcd07de2608ee5212642a4a7d9468827b07dc0dd823307fa1e3c09e43fd9862300c62a8622827b165409e8883110a21b44578b01028e278c53e95f92752179c45843f5a82a06ea190d49311b9040e190810285d71ffc52940b5816a0baa1d8c3510fa1072633981c885f315bc3fb42f3887e1a4a165c0510d5d0a4617984e485030d2c17c426184b211cc011425f9286310212cc02308d60a8c12f8023029613ec27a80970522052c04b84fb002a0a4c135806d0826008c24d86630f2e059421f82cb030e4854485958d114a067c12c81d318e60a0452582d1159225ec632857d076216441308f2f1116017406e87d284b3006c12c91f6859706ec40582ca8523198c3cb80150cc20594003892d049204c490b829127ea07f418581b500b2007ca0a826085970a040e9401f8cba284c1658277003d0fbe2ee8370832328a42d792ca8297008c250846b002a064421f864702950e9e0dd8d7923ed)))) (q (q (ReplayFast.packedGroup 6 0x451a1bfc34b15790d064208849108648bc3dc85b2862707c43a3421b817a0bac176821b06260634002431386820bac0068cb30fce2044154847900da0eb41d7805107ea48ac1bf83131bb214e46fa434184360d043b281f125b9086e175800d00da0ebc028838303e232cc3f4889904360a1ca33835d03ee1b842f592be8437086c1a087650b4201b41358292870701441c1841f9b22035a1c1c4a106830aa41a043139c4a37a403683131c0d0d061a082eb001a1304afd8e25017a0bac176834103e20c2400687650bb60124156924d198a24e21bfc76d0eca327c44e43138626344a1a0c2eb001a02f4176806d055a32cc3f3925d068210fc251847d29d63754221844d1d02121c7344341801a02f470f82ec85d7102400242cfa9720a72161c7491bc50a0e38282cf27a508360e9834717fd053e0a784b6837f001c4a040e98492001c454942301d24ada0cbd2fb181d01a6124806909fe0d6c0cb80b98492001c1d18ea525de03443fa406986b604c409784ff036e0eb41248069016202e420f80a90746481a05cc0b909fe48441d1820c817309241d681b709fe04bc09882990163001c16188c280d313fc0f981bf0172126c0f9820d02620924003806908d60d02034ca19016201a2106c1b719b20e0a0dfc131025e13fc0db83ad0492001c31592110eb21af42f888c105064af4a0b40b983e604c409784ff0492001c17585f106821fd40df81f3075a0b9c66c820d0b6e16bc34b80b906fd0bae00381f3075a0bac23b82e719b208342db85af0d2e0dfe134837e88ef06dc003838708231c6c95e437f84020b9c1bf8697287e395a1e7c10f08210db61e7836c88b70104a31961e8867155472843f799a615d21f8c75f064e11121d0c78d068e1b04a2c87ac872f1c244304391872e0e441cc8c00872f2e1c1c78b7486fb061c0bd8a3c8667176401d8e00865301340c595a8813b21bc109809d09a50bfe2e785091a150be62e780610ce10b5604f922d0f7a09946ab80cd072e53ca0acd23b0db903de401882f074103ae4dd80290d09018e1d487a70e8e0254037806322c245242e880eb01ee5562075c06f229203ac7be80f783e24902075c721038e03ac8a98db50ee243ba075c0a1190e4f0c9ce40638ada0ea43d380631b6e083c280874702ea00941ff80eb0cba089c49182f9056103ae1d4809502b20804a07832901d6293c16a40eb85fe30bc2b683a900c602543d381750e8e36dc10787650a0205641ff84db0402503c19484150a66196c07580bd100a036421984d101ee489441c95dc81d7503c299806f075215b439088c905f224fc268893501d60fdc325847706c253e460143298f4e49541d487470d6607c44f792d682b315b40ac42ff87521e9c03182ff00de00942f18a6f04ee0ca217fc06300de1e9c04a8c2f075205d43a0870f0ada0bfc2f187131b6e083c3a3853307ea196c0e984d108661e14194949b04fa1064199920f11fe03643eb93ff07e10cce92a83a90e8e30bc6da925905610ca60ba802508b6100c14542ff8e821c4c3a3853307ea24fa04ac7a700c60ea404a886116510bd6243841882bb0ca41a6834b164902562b6809502b3056428092510366159c0ae41b38f4e49120acc06301e71e44428409580c6372c2b68971075e1e9c03780630752009417f82f5109a02540ac80bd01aa033cadb8b4b100e1524199807d132203cc0d980d9100a08ac8e981e724910cce1458419261e1b142478805142247820acc2f5109a025417f87a700de018c1be8139298a056413b827d0d220cca1bec84d012a487c1d787a700de0ea4012884b0cc612945a540958f4e01bc031801701a20254145827706673e8446a8a5885eb0bfc2b689710f4e01bc03183a90e420bd400c803501a20ac46f9828d063656dc199837d0d3a12dca98856725023fbc20d86950ef60f7c5a5938d0b2a21fc70f929b10be42bc85684810a1e2a04958834d17c10df6a079251053a16ec965433381a201bc1d4805706fa246413e869d06650bd61d49467097a30e417a923b023a117c25b82992a12167c7f744bd80de018c4d242ff80de018c8d882ff0986519c297901285ff01bc1d4916d0f4e15b44b880d105624224146831b2b6e0bfc19481d3097a54649a092b0898701bc3d383a9260e1acca628db712fd12968eb845108861b64261901b094a512a36ccfa72386129606781e303da2dcc40e4477a1e63da4776960f21d903ae884910f08a23daa037c2a5075215b461781750e8e01bc1588db501d64ca42d683fb0fc20154617856d243a503c08886d884c71d1c63b920b08ed03ae1d48c2f02ea01bc15888c90e8e36d42b68c9c80df03ac617925507521f3c2d692590e8e40c40f880cf01a202f46db817500c600942b683fb0812552c25984a3193a11f406c82a1044636dc6ce85c70e8e14cc131827b00de074cadb89710f124ffa131c63519f2275413187e724ba1294a75873b898a46f2252d02b205a3f8c164902081d70ea43a381ed03e2033c06880250812103449b406387521e9c3a3806303da07c406780d1017a1c242998db724aa181c012840b0826100430c861f082e24dcaa58a6f0ef61d94111856d03a64c1c252858b11b621a406c873b27fe2cca031c3a90f4e1c241d487a70e8e0ac46da8175185e15b407588c900c503ae1d480250f4e) (ReplayFast.packedGroup 6 0x92425082a505620c2c0f0813124be16ac38285af0b8e523414684a10ada0a94124800708c214bc145921b067a05e4351887b00b232a40b282f7215e19c479c42f785ee1cb438d830913990bde26b82f72a721c6e61a8bbd280a2b9a382c4610b090c2e098934d094215b415282b11d260924960830b0e0a0abc462925f0b5a2582382c08d049207f4959921727ca4d34250856d054a0ac4749827b0db20fec03d46d98a3232a236ac8a9036a03a2045c0070122022c21046c582f20a2a35ed49126c2162a274c15709d24a5217ec099253a107a108c2fd05f60842215cd0b208907d60fa8cdb097e4082133c26700763022002c0050855130e00284c28d73001448040b1800a02c21bec00506f91a8e00286a281d700140754381800a0e02322c0050c8919ee002867a86db00141b646af800a2742333c0050ccd188e00286228d2f00145104115800a04521bac00506e91a3600289448d1300145974271800a09c2231c00508c51a160028c3282db00140b642cd800a0b32331c00518ed1976002890a89bf001426f41c1800a070232dc00514c5192e0028a368c7f0014402425d800a097231dc005137518ae002863a8c3700144764605800a22920bfc00502fd17ce00288d68023001400845db800a1a322eac0050d11170e00285c28b1700142c54589800a1622055c0050155161e00285868b0b00142c244ef800a13ba203c005080d0c76002831c80d700140354269800a09a2117c005045d08ae002822a87a70014478425f87a6097a2e6c06109551506002956f0b0d1486002896f0052297a0d7c1af25ed141600c924e8963090c33580e10e6a1eb2254c0050d2203b44804479965a0cfc59d4421800a09243e643c5838e049c0958b2c85b7006c16d897e875f1cfc38887ca875b3044605863f15b1019e033900108124022033c3af1da609f40028fd307820a948078fbf078a400c03385f3075a403425d8f451c3e10fc22684430542402c8028fe119661f9c92e8ccd09860fa42549006878b0ebc2018ed2875b0eb41d7cfbf075e4034152900f1a16402481f83ff20050ebe2099008875b0a2476941938116064a176c2ed07320e745ff42ed96e20e6c5c242eb843e2982161c3a50bf107368b6918d097641ea056cdeb20dd023e2f582c280db2fd47014031878a0284a73400585d60012006c1cd0ee500160368285000a02b400684cb19290016056806d050a00c4006800509c6131c660406d811e01b4135828b082a001210dc5cd279902b6006803d011e01b41d78dc1075a11e417680ad0436343467082fb11421084ae98caf19c90eb6006808f1b8200c4258807d075a01b42f5805f075e0aac2828d8f08a2335465784aa8a0b31e403644b1817a01b402f803d0782362c28280f1053e0aaca768dcf1d163adc3f387ef0fd6027c92996950f7e099406681230961141605e829f0556373c745909880630a9401843ad811e204a018c08f001a01b4018847905da02b4024821b19d634346708d0f05620c242f5868b051a141466e4031801a0eb405e803129421abc290800d017a1abc0218e1f1aee51146b345219b1e264c71644b188a249f49548d5711a253cc2ac877f26021f64934442b880e1bda20fc78d12a9103e0ce840f09b10f9e2098e40807f112c01f43e58a2e3a4a01fc627014249849e1803e860f12c498342e788f6126ca6541f58992336a09ac62d264d00e61e18038813319b415e4075a5e23672029c0b30be210e2019c41f0886112c0198f9908123eb2019c033006a14842ea843f083e110c29c805300a2405c03a924d0fce204492e804b1e3e005c26291ab2362165c25183ff08fa466c03094eb07ca0f9c86684cd0bca12dc13c912106221ae203ac30705cd00ce20f844300a614e4290843f026a405c2a086272362165c01985730a0621643f392630946035c23e8099085500ce8d892ff1e3e01140fa9171255e1f9c92e81f5004a07b40f18597001a033c25183ff08fa466c03094eb07ca0f9c86684cd0bca01d425b85850066448418880fd1a6d150620a91b085cf0aa48b84135883e110c0298539087e07c4a4081f1001a04d41be91b080a714e42048053087e0b9c81581f1290204ea173c5210a721024129841f078a011442c87e7098a4754206903107f63cdc8df806105ce1e6405382a122090b9e07e8101258e44cc7f782e68a73107c2218447236a10248ef4521883e110c84684092159107e20f8fa30c8e14e4290441f8a72468c22691cd087e107c265901e883f01440f8841f03e20144741837d239114e620491c88597086c16541db8baa076a0d8c541036105de10d817687e31e4c29c42418a96090208cc76f07e1025619e8094816b046405a407b849201ea1b4c36910d5173e30d88be838311640e0425d84ba29b215ac02505690c2e012830a855f27e415745b3953e53aa2cfcf4f1c3e3de229cc7112b71090612093a08a5f0d6c37a450f80aa48aa1b8c61f06e114268fc85c504ee0b9a269c0972d1112963c6878318dd109e252842689a331b41a38c3e898736cc28b85bb16e612e4759831c88cf0a2430241db88960284b0f81db0c4e112c3c3854708cd12f614286d4894b49cc42d44818896406a23bc777165501d6135806d292601c403a880488d71fec38e81f30af10e0e1c1915b0982452a1c1c4c7097e)) (q (ReplayFast.packedGroup 6 0x55e3c48ac304860ef441d888702ae50cc5ca415782ae025c9aa4157893e2b0c5cb833d0f5a20ec43287c9049a13c41218157171e03846d6854f296e0f7c03e944d28d6143c0ca44f795862e5c36884f711120f7c2be824d16ca127c33680df171e1584242457d972a15f4445883d15861e34b198391071a25a44b687c716c915f62de8b948ac313a4433833d14b9153e12180e1105a48fc2d4874f0f862e6442f89e9111114f625b9509040114e63c993788a6f0a9415840f581ea3462296c2af18aa00bc29b854f18a514a60f382ca815302a41b086b28a2f132c7e44511845e1c6431d40ab80a202ac52144e3807657b2217c42f0a51136e7648f291dce3ce40ed8f3482ff18140bf805689a741bc8ae91611efa076c8a944c9962e0d3458544c1a44e592a25fc0191ccd12ce23d84a281634b6498b80b08007000c35644a78006129a1d0c00307410276001809c86d3000c1b44473800649e2238c0030f89084e001821288bb000c3d4444780061f4a21ac0031129109600188908847000c44744018f221e821a0c05f0bd60d021f5c7132a850f9e0aa8420862707bc18943e5a0e20bec88643e393062384263902886c305e40c282ca86670d5c222432986da1d4217bc45d09850b96238836085c7358c1ff884c83f315840dc824b03f1056e24f8561086d035e43e8599045d02ae06b8179030a02aa001c3e302b60a9400182e305ca33cc7298e47099212fc7208d2d1c7a35bc17b87e706664abc6fe83291c390bde92e926305ee38dc223842285ef044c28883ff044a38c417b8da085cb0b8c001815b054a131c2128ea11d6a34246c383e50fce497417283ff1cd50f9619992af1c2238ac194c18d03de04da171c4b30006131c75084151985000e0018e4100060f9c17183611a5a35bc42c87e724c6131471e84c31c6e59fc1508dbc80070b8c1f3832900060d8602881f106fa290a001c32905c60f9c20a800307fe0d82001c4c10006132c2618d3e8007175c15284cb192e354c69c82e50886000a1b0c4cb1a650ca61718329098257ec746432989963512171c3e702b633cc17184cb19a10b8e0ad82a51a22335c2608cff1a0a165c1b08cfd0c4e110c171885b24c61fc444f832886c3145ca6a815b19da15fc2be851707ca32ec692877519be3194671858706c2166462743e782b60a9421f847108b234446798cfd0c4e0b8c42d92630fe2227c2658cd102b6130467f8d0519ae0ca60ad82a51a22498467684e303e6339c194833319210bde2c1858107d5056e15282f707ce394c756841302b63ae21f3c2a508123ab217bc2f707c70fec2058409081a399421a8ea685ef0f8c1f383e30802104c732804305ee210492e83e3082e104c1728cbc87c70f8c726804308e60bdc738884124ba0b9466384151d4d0f8e1f1804308e60bdc0ad967b10810f8e1f184b39956105472043e387c6342c6b743e38fce49741f18e3107fe390221accbd07c6214c3f88d0b1b01056e23984350bae1ad41528581082a12cc7438e751996056c26584c71c2e354c75a84e30226145c2cb8459102e2dcc2b8857309b6098a259c5d70d6a010c22882f7108249741f18e590966131c73544b38afe15f428b859708b2318a239c4350bae1ad41ff82a50b0615fc7508ead1cfa145c22c8451090e316221ac04309820a9474d82f71082497421a8e5f07fe3a3221ac3e305ca3a5420b8cb6884b131c2658d488713010c17bc5d328f90b962c185812ce50b8e221842281270a9414d82b0811b024c046887b0f5508b6833845120e908767808e1f1dbd00fe7938f331dae3b1c01f8f0e837f0b8c6ac82e482ef35d425940e989fe072a058c81901150166154968e80a713ec04b8059256e5a240a981bf130a15842b6805308c20e8c15282490b3205dc05880e9081606720bbc5850e3e0872074c09700b25a240a981bf0492240c4c285610d7a02c42e58472816312842b6805308c2025c02c89032d12054c0df8985093e09242b086bd07464d84138809703320cf439181650306074c26989d519f21e24a9c8d5d105a307202cc09708c2014c250856d054a09240b2813103e6077c2d093e50eba127c02c925f08160fec2d585c70b5a16bca0e92cb0a5a10d405880e90b0a54e40bb853d18fa1ac4615417782ee438479d90b323ca43542f5842482ef14e450b8f351aba0be486940b183be07bc098812f04922864058829f045903a62b684a100a607cc9f28ca881a31eb4aba8dac80b3014c0f993e503de15b42508ca9054a1a52029c4a10ada09240038059017a034406787f505ee04bc0bb81dd0cbe0b2c05885f10ef61d7406c833d08c203a4a0b83890e36497c2d680532b920c2c54a84d395b22b9c2aa82288617090cb1842f7800e016406880cf0fea134a074c2a100b3092402c92ef01d1016625082a505620924098830b03c2025c39a925f291a16ac38280590d8a1a8a02cc165094215b41528249056204c418581e1012e0bdc39a925f0b8e16ac3828749269a3a4c00388c310f60d6c02c8ca922f6112c7a886711d851d2678a90811aba432239ac2f7094215b41528249056204c404b934d1d26001c28c873511860d6c65447358d4605e40e58ca885ef12842b682a505620c2c0f08097269a3a4c17b871b05324304157471b8262092400388c310f60a1c00889fe85ef) (q (ReplayFast.packedGroup 6 0x4c0c0638aea86d72e941a68b7a85af0eec9a389fc85930dac0d7c0e912ea153497d8974811b0cf4026828b005e0154028801704f2561c2da85b70c020b2490d8b2914d604c40d7838d05560b5c30d808d260a03a2046c54909ca023461c42d785560e34594813114d601540288019070e25642bd89e7011a065c21d88c4835f00bc00b833d009a0a2c13c85b705ae06bc167d539041906be01782c900aa013419e8017051609e402882cf0b6e486c0d789e71342503c1518573118a25da167c33d009a0a2c00b805100320b3c29b42c9867a0134145949b005e013402a82c8870f11b459442c993fe2ca2017c33d009a005c0178621051609e436782c9070e1e5437842c9802e013414583e104f106463078191112e42cc85382c9209d0e1e017833d0c4212e41538387071a10cc23695d912e510ce1d18442870f005c026828b04f216dc90d85ab0b6a1994ac3805100320ac49e089a1070e088447f43e18d9e083a017c6210da60cf401786f085c30a7c4e242278472091c121831b02622b1a017c33d009a00bc14540af8aae0b82017c4b90f2a13cc4d382a509fe0c6c3c887610eba1dec19e805500a2006401792cb292212dc2dd85a713ce085c11393c111fe170c1c695d907761b1c41a88b7015e08cc1a5855516b102be0468531186210cc601402f826e00bc98f83e11cba07ac29b848b2942193c646402f826e3a7409b82a50636130c2458e930a520ac4196838d2bb20eec3638835116e1444017834b015d14460468531184a1c5461844c391fe231490386c706de4e2225cc33d039511e611c8243157d11c634f847888df0d2c58b446d82620eaa221c4ff026d101e38f8406884b1d9c482865b066d105eac6865c878312242884041882e00ec02083c1249600f220bc3c1007a10241e08ec900830f0401e80370082102477343e582f20614115403d807a354477180371ea50f0620a82852c910dee12183b510761f2491f87af17610c8604683e4863b03a409b83c500cd0bfe3b48b7f06f6178c15a40c5828e0312129c541097107b6a96831c83c7068c9f741638ffe190c0e0415f9d2614da08bc3030dca545207dc18d0b0d03ce0c685f30a0102be9d98b50804711bc39e8023013b1884079408d867a0c0ca36406b8f8e592a025c04b00d610fc2368a2680d7012c04e8f03081a11bc129404b80960bfc8a4806b013a3c0c152841708064584505915f22a202341ea85e90c4e212446987c1015e43bc150829f142a3df489e839f290502be8a4806b07aa210c44c88410c4e234c1e080af1999023602582ff2292174c03583d5108a09944218899108249741e0809d1e06454c04687ff082e100c877915f22a2095c31494f30bd21f94057c6a10c1d023604e8f0308fa121c8a894eb251901ae024906e809702747819275009601ac152916080d70f4404e8f030c8e110c226955922a64574057815b0641012e003809d1e0610342519149054a4584212955908861134025915322ba122c057832101f6078c0f6863f011a01ac0af880702c6045c3f14425813a3c0c2068a2685ff02742068f0284a74524263915c813b094c17f809d22924584513843f0985027604e840b22bd0bfe1568253854a02748af840b2ab2289a04ec2a522c20bfc33c86770d5a0fec8a884711efa41bc01b85e900c20f0c2e482531a16542c9d482f90fce03bc078925d1b2e1afc0a3809d084a189434344718d5a0fec8a8806107860a948b080bd054241bc877803b1a16542c17c86290fce08f492e89871bde365c070814708e11ab615286ad22c10bfe152916105fe1ab68a48a27087e5564261c443089a130c8a942ff87f6454417f906e89a7181c03e86568987457426180fb0fc511b6234845708da134a06bc49f01ad1a561c18303191d14a629482b10cbf077c0f4822a8bb7115c20c45d78c422702023c04912f9011602380452955110651d929f0881172e594835d0801171e2e38ac92b2625ec6ef95948b8f57642e38b7b046e2b822e3d5d9176e1b6c61645af8f121e0c64245a984861b6a2c3c1112825160e35486b113b1160637587968237046caa3457f845e0de42c44329865206ea2bec72b1abd158612a93d88a9f0cf41454407880e176c20c44fd812e4aca278c5cf06b9133648a852a852347842e882908803133420082a51ffd13362668ff488033ef470f8401099b10247fd4401887e3fd467888e308a2110c7a184c31fed00f6021803d00923af21f0c5971cad0e860a39524834f001c2004157881a1d0a074c3a101d24e0c5ca40e9899a2c3c2308b8302ae2e441d080e90f122b0c12183bd106e207c9f1943111762e5c41c88af1076219443686bf0dce4dbc0d3868b0b96042c24f8b8f0a9e038499e94290616189c050803707c11336074815707622e421d0c4f101d1055e07483a1172a055c0eb8b0e8743055c6f280e90f122c3c1a883bd107222bc41d88651586127c5c780e1099a25a44b68b970a9e19aca149359296e36b418586270c12182c1ef8d970142548442792431706215c4469487074103a6074833d270613f2074c0e9161e13f49c1834b16e903a60748b988a9f2b0c5cb878d105a2e3a27ecb99172a13dc5878b9709fa0d5c5c18145067a13dc58785a5018913f60518b9889ef0d6c27e81ca82af055c27b8b9882af055c278c34d16e9) (ReplayFast.packedGroup 6 0x2b9c5de82df951250ca16dc0712a720836106833f069a3122131d253245e1ef437c8de3019a0da426b4259812e0962038c09700e2096609a828a80e30964038921084b304d416d828b00e309640bd82a5075214dc333807104c50b6e09a828b00de0b5ea4d8418826b025c14384132c6a014c310860700965034535813502bd0b3e1ad81ca85930c0cad141e3872a078a0b1c45902c502761ab809c8327054c0c940058d9e001201cc25500710a8e3c685ae80930124271429b80520b6a12dc25b0a1105f60be858e82db17bc0b6407ba42e01ea0b9c173045d090648e84de844f0c0c1fe40b78c5602da10fc05106f907660c28622839b1114197857e83670bc41828fba8337156c695418f84a21c1c45580bd25364e7c15841098ca21554083c7532c1103060608b4d0d6e2cb2017c0e9026e00ba060c0c100c62ac45a480e9165a0e649a48839115e20cc94d883b0f921e3458e866d258a49a426987ae81830304596833d169215b4074841f10761f6c152810707e22d12060c33d168e53e429980c1036603a2060cb47067a139a026c2a5058500be1e2840080470c141818fce803b04c404a80230182066c017801d06962b2a017c34b1779007600d8131012a014402a804d003a00bc08480230182066c3c594b3111620f49a1838d067a0d2c1a2868f17562eb40db93c7039a0a2c13b818f0cc2178a0e6c27f0c2e0b7440a419b96322c9c0bfc39b26310306028804d026200bc0848023012a05fc060931882ff05fc1bf8ae682ff0cf4049c0df01250306028804d026200bc08480230cda152c3968fc28127377cb258607018221fa011c051009a006c098802f0212025419e817f033606bc011834b094230c4026833d00a2015400d8131005e04240bf8095033606bc1c9802306960e344b98c03054a18843778093036e0a2c2f1818e80470e3423b802316b20e6c59941af81be090c3c696330db620cc30380c1a5360304145419b83361284590419b869612845db417f803604c40bf84a1156d05fe00d834b09422b82084cb3f0da6025419e817f069630d45dc8ae301be0f24616931904820e3443f929b0c4214dc084828a82ff2ae45ae8b3504861e0c1cd96331076221c1e4952716a900be098808302620574adb80df00360cf4026802f0c0e0a2c1358099101a221c250964b12e100be09895b702ba006c2508ddf12e1008e125856b2581006e028802f0046181c00d8131012a56dc0ae808302fe0e8c0db93c70e4e0ac4146878d07b905fe12186db137211da041c9b9166a1ac45ad401b8036008c13f833d026e020c9af92f50dae53d2041c0230c0e00bca06815f01060e342d4808c810700bc011801b0106057ca06860700a20064152853716fe17dc53581359bbe0232041c33d07560fd4167401b804609fc017833d009a0154028811f0032020c1c682ab053e0e9409b819d0036503409a85bb02fe14f4ac5819b0af215ec9b9849f0871066e0b284e11932323c16f840509f619c46ae82c514b505fe2dd833d13ce24842bc843b033e087c462931501d212941628988826b008c0418055009a09fc14f83a5026e006c30f86190c0e0cf400e921b06e2279c1c5846b25ae087c64793150606171a00dc33d25ea0b7419e81552a12006c09a833d052504d619e819b049a15ec2864083804609fc19e805500a2020c09b81350a6e0a8c28c8e930ffe268424581c30a7a05fc0e68b8c826b008c13f802f067a014400e813526be1b5c29b829b06e104d6303940d02be0b2409a415fab6a2f0c0e9413587660f74046c53f0a69020e011827f005e0cf4028801d01d204dc0af82390a6e024c30f828d14ce1344a06878d25624a6c41983bb073225e2011c08d0046118409a802f1695008e09a802f169604d4041808d067a0134145802f00aa014400e801b002e04c40ec82270af6008c15882d7035d089e0ec813501060134017805500a214dc0d7892f0d0213d417a87fe835f04c41c881ae83b300bc09a8083026215cc02a8051054a14dc7498747095a1b620afcbd9069a2eba09ac083026a04c40ec815f0ae6089a0afc33d005e0234041813503b2057c026828b054a0bcc0288019278216eca7a8db726d90bce0288537054a015400e801b002e0b5e14d89e70bc614220afc155009a0a2c13b805500a2006c00c801712a61e5c11393f7054a14dc0af88c50bc6589446f892e844f015402882a511ea14da0ecc08d08c204d609a8095026d04d6041805500a2076409a815f854a149c29b4135805e0134028833d051609ac04181370a6604d49a6815f044d04d6adb815d01be0c6c4b8813510fe4a6c15b82c9851a14da113c05500a20a94b3741d9809a015419e828b011a020c09b8277036e4f1c0c782a50bc5063e00e801b002e1714284818e810707641c6833d009a0a2c0468277005e020c3cb8227169625d40988384844f0aac02a85e3053e0cf4028801d0032089c098857b118a139425183c1065e17fc12f83211871089e09b931f118a128c24583c1066214a2041c1d90556023419e804d051600bc02a8051044e118409b931f0496077c1d188c50106121c4884083918a0cf400c80170106127c20c80ed2b1e0bcc63583d2844f11845a541d9871a023401783a5075204dc23081af835e0b240ec855706d5076608f822705ae20ec3ed836b03b2))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c582431780e20662109c3170632084a260c4c12a7d012611c8247009114b625b89e2840b56dc10242f180960b2417843e184f20f842c24527a542592a28cc8cf04164ffa28bc8fd0696168a28ac46f20ed1446aec830481a70f64069444d8dca1002223c0df088d07c63798011083101261218ac6808f19b40f84045808e01240224063889a3f2a019c03323c5001e003806283cf001c0f3450f800e29a2208c007082110be003842e8a1b001c4a44509800e18ca066c00701991086003842086e3001c1b844f1800e32fa271c0070d31137e00387b282fb001c0be44db800e270a166c00705990e2e003838a89af001c30b44d3800e1852232c00708c9134600388c284d3001c13444cd800e1712264c34b150110a66db8338822f045c78484091e21045e08b8ee0855b0284a4181c70c4e2104422926304ca10a46438503299d045e78882ad1d86010c08b84bb1e29045e264846d009e3bfc1ff81171e150ab678884091e1211cc2048f09055a3c5477082e51e26113470f44c988263c42031c0cd00c5130e15f95be81e708e4a7e80f3073a112c9ca44bf8ab254ca25cc6a316fe18f42f944a99a76378a058c071016111be204907a88db11b48b8846f08e7132c033446f88de0a94239446f855a12a423784c7231d12a623982e5231511ce7c6907f232611b425d917088df45c4236c40923150b062b782c0836701540d9446b818e304a0fbc24301be07da21ac78304860eec41d88650f9219acb158745247e36b499d80c30c9a226a18ac0df086a11cc40783152589113e35984a8839b04440e644438b6e09dc90d429180e20a420fbc1f72c6510e618684008867078432e441f8282050c3d244058e7640621fec95100cd0fd628b908887cf010c43843e1802e0f3a1eed5912b250f5ea7c830487a70e942ef40b7816e16421e4c91129350f162d280c087834e0c63343b3a1663d74228908a872b1c2c5994387a1663d84227908e82e721f428f84370eea2dcc1158021005205ca1c2c651020d069620e81a484bb015412e42e98eba11fa0f3c1e714560ba21bfc72b0ee503de04f80f719450df63fc93fc86d7027c9e792a886d325c4041826102ba0a3cadb4363869a2d3a1b0cc052822309a1a7c2a514750bc6178905c867f0cfc585834516e10cfe1a5833f1619098613084c9069e11ba116c22d1e9d0d2625080c08427084c406809886631e2c336867f1c6a57a20f8c0df0d9a0c2c0f88832860b560c093812916f5080e4988202808b01147e042ff8cda1e1433f42f38a1a326408983e285bf4f9424e8578859f13fc16742dd8aa24ffa16dc0710da90b0606a884a856b04dc58a840083c7068c1a582390732051416085b107721d2c3a6953703c50a7603892cc823b04742c44291897e12a212ec0712465094e30980710a1d086e2b6813727b614e2108c5eb0435064e1a088bc812301c41248193125a02441b14205826e1eec20040f78ca203dc37c41fd80e226120fdc071120506960d280c728a2333c3ea874b10e614520fbc83b035e1f249ef41f1a5360d2415d41ef8cd61e2c43141eda46601c4a6241e78b760b7414e41e1830a093a0eec0712d1107665888b9f07622e720e7c4f5096d06ce088941300e204ea07ac0bd00fa03d20c8c6d12ac504d61088303036502be4ac80af14f104c60f68252823701c412481fa81e74d74a5f9356819f4b149e882ba819b01c4532402594fe046a00ac27b019a00540388051298a033ca3b82a10c260092067c01503e2014403894671931033600a81f103ce01c4028943d0b421d7c27840a987360b6a012c1ef03e20c4c1488a9501aa08ca00ac13103ce01c402880150a0202a4038849f095100561ff835701aa0054189813100e2047c19e80250182129461e806c804b01c40ee81f103de04c400a86e10dda0c4c06780d500a2519c0f386b909f209ec09c84090bc6067437486eb121e0094a96899f01e60b34267863b056a0bfc102852d03ee18bc0668190802b51dc00a413180a2243c27984ed00e209ec2df412fac2a128a08dcecb14ae3cea066c5e90bd6434a03dd3f126bd01c6097813100e205e403d81e11b4a03340c4818d026a092402782b104ba046c0dac4690831046e03d8131025e01c40bc80530cc6001c0e7407b80e2013c03d80cd00e20634097813100a60924003811b039e0d8208dd2c103fa0ac40da829d0b5a16ec994811b193101ee03880cd03120634124804f27ea035413d82b100f652841fd847a819b01c40ec800703be0924066801110f602cc098812f0be207bc0f9805307f60a9425940cd80e2001c097813103b217c40c4818d026a033405984190bb6532421c40cd875201c40f9812f02620764155835b04f6001c2f881df03de06241aa818d067a014c0e3816507460a7c9f584a3087e11ec1eb82df09b6434417982d3006e02243da879b0f7a1fa40668a992a9a18da179c1d3027a160a16fc007099a4bb43bc42db87263012038c07109fe01c409a852e84eb1614339827884b30d349c14071aa7209d4038805304b21ac4618425984b24e0a13ac25900e2014c9c18c8284b301c4029953904b230c41a68c8284b354e4003812f02620b6c12c827507ce17c413580710c5a0bcc63a8b0705be2fca179c07104b209ac16d8007025e04c413a83e70be254e4316834d183a) (ReplayFast.packedGroup 6 0x54c0ab8199032a0aa414f817c82af054c00f876f0b2e100c9f3801f0abe166c31c858b096a127ca964153803e165c2cd840d289206540a98157091a56920abc01f081a165c0cc803f0ad2166c0ca8155074a06fc15491eb2892157c9b0858b067a0e340b285330306275420285d923f61fbc3db849f19920eb41bd8228823b04c431c403f803e166c2cb811d081a51242af93610b160a942b487930ada36dc0ba85f90652127c06b83fb080a0a944ea85d908ea10340cc833d02ca14cc01f80bd07222e2c3c682290616037c1b1403f93aa47ac92687ef0f6e332401f84c51db1047600f859708ce0a943c985f525da007c2cb82a50f260c1c3a0401f823a1d1c00f811d8556055c13d811d2c8e1c3c38681a709ae01d20d3c4f9023b055c3c992dd04360d740d385a1042e4bc439f8da306761c4c08e81f4834f1e4c20483ff0826178c2844157a5c209dc0ab81a706e21e4c18a82b504ee542459443718ada04da15ac4a104ee1e4c2b682b5093e03e43a183f108810ad61e28401075e055c1c142778f261cfc386827725ba15b409b81a72c720dc422d879325ba15b415a8137071a172c2328204866f37340e942778f260cdc10b85a10826102413b87930bc6137a19bc79325e20cdc39f83f10e1e1c34212869d04ee0dc426f85e3081207d2240c26507aa419c17cc2f9228511960d7871688570ecc229860c84cb212442287f104ca10aca7991651a1641d2215c42b21e10c5639f894f0d4d0b566c295dd18d9049e5a580c10ada03a409385f9071a2394a81878d18d900be2b68b4b005d049e06080e9024e0e444728c6d15f2314416a42138cda037c109831488b7105422d840d07e9116e07c841508b6103437289a488b7105407c83030dea074a226c44d2055101e23d892487d70c3480b43e780e223aa05bc0b70c56126c32043e38ad20f121efc0c717120c2c06d80dd00021e721e8c05318e2030457d8c6f047e0d4424f8c5d01a2144c1ef8607083213b41d88c60818b04a41a580c480b301640fc43b5849a1b441f142b5aa020ad21cac45914e2128a1b1cb612bc62eb217ec45909120bf43ba432b8442143a17ec55f094503c61c4884504ca21243e0884124a611442e884c707ce355c6d594f301e220aa092c1250dbd0bce618865118590b96245952c850301c41ca426f9e6a436c8ef8c79215509b657d8af915e6101c578426787520c4a115c701030502ce3588c688053150c08b4021804200a4059832b045505660ac884c84bb3d1c240902c843b13241b18a80841707e43b541d5a29a41cc8b284bb1f0106260f4844e81e72bf437f843f094603cc559828115b503ce02980f3158901ce05980728293026c07cc4150095026e025809b08123c02065c44b0bb9026e04d82a51e0d026e04d84c71e09026e07c80cb013503e61e8864712d6087204dc3d101361002065c2e50095026e2658f00810b48fca5b82f901a1016e0198189067a27fc24f83df01f205245778af70cd600dc02980e902ca08e4aee883b10ca121404d805b010a1ed43de80ca829303e401b818913fe0f7c029803301d20cf407880bf03aa034419e816506b60d540a441d58066127c62d805301d203e412e82a5067a1eb44198825147228d4077816506aa30ec6f98bd305fa5014137826d050505265248a4d182231b461f8d850d8220dc40f81490f3a017402f942681f300cc02980e909f6127c12e8189067a047c11c83ad07320ed441d87db0f92099c78b80a11dc6116c0ed80f904160752133c4bb1dcd097613d8189050e00cc152816504ba57f41338e1f1aba433a133c2a51c3e3c8212eceeb2082017c6f984ab211d00ce27d80ab03120a94860840b07f600cc7948ec908963ce2019c033015643040b282f31f3a3ebc4b1826704ba0b4a179c03305e6470417c90ae85e7112c8dd82f912c50b666d381c12d1a08aa16ac78d131107462db82f2824304840e840cf930e0b6406f81a30342033a141c629013e00dc044879d0f621ed492987e505aa0a0c37c43cb854a591c26989a2872f1e44a7f4395830e19720b7c2c70fe5053627f84f306260e340a6809d0a22576418d8973183e2ccc0b79298829b13fc27983130f220fac04a82a5071a02740a6873f0e2253441ca891b0e1620dc4368bf9184a0f2c60f414d8a66159c0a643138f220e5c19e804f06ae245c41387471b6e1c2438985331b3a535c232814d072e14941ab804f104e1c3c389864506b61d4418986b3278114961cb804f104e0d5c6db87091b3a535c3a385330e260d6c19e93db07ae14940334397854a0e5a2a0c7bb0e2e011e3c68046867f37949a3883b067e14e62ab8930867f0cfc2588b1102522dda235caab0ad2157c0608b31046e4bf49dd4417957e4c2456b407b82aa01ea10cc219082d03ce2a280f2846f08dc23540b78c5602da29ac3570bad0dbe02782b0827f04fc1b744258eba1092298c01523d9001e1d480068a5f191c2f340ab802a02aa0fec5ad03f90fae3d383ea86271e9c18940b980e202e210fc071043d13a63d39254894f0a9486042e185420b82220c43f088110be25885ec884b1da421240d78942035a0adc56b02b50f8e27a84e8860f0c1c1f144078efa129a0fec5b5085d0776143835b03fa15bc029879703fa1594038968b0ade07740a984691f4202e4203431995c2)) (q (ReplayFast.packedGroup 6 0x2c5d6898f13162b2c912887310be1e2c6dd867d0c161b8c211862501a619645da889f03864d4c92e9263005a2ec2005c78b0cda1b24503860b0dc6000c3128659113e494c91780a9052e002c0718631013102a615d82b901ca09ca035c6090cd2530a016c23b03de36b491f94350196365c06981b08003009c27380270a9a08ec0468593111620f49a1838d038e00041c88ad9138e272c0358bae8003009c2a686e1023608ec0468593111620f49a1838d13720cf443f929b038e0a941b48001082e5034565866d012e033c13582bd0572036414692c30a6e085434692de8003009c2a6808d0f160a3c063802d0152262c4c7851901b6037400081230f39047627380268237071c013854d023612b40cb411b804e071c04686a915ce0a3c1ee95d881a7189437f87030fe502f6013834709cd02a606382dc811b034c59a80270f1e2b8c0468c3526ea2df498c824900e20e3405480b9036e3a94337811b017a036429993fe811b04740698b35004e1e3c5718245054a57641c685bd10fe2214445929b244a20f41de833d011a05545dc943b017a02445c581271b6e1e7c9b6412795c62ee406f9439051a0adc1358428823b034c59a80272bb2035e1c68313186a0e74054806916f9034e013878f15c6091406981d301ae30842ca888310fe2214445886d253648949c1883d0f1e2b8c19e8bb90f5e58cc03e838d0626188461a80a915c62ee406f828b04d64b1415b8755051a0e84a048c2681af034c0e98165004e1e3ca59887f2536035c19e8b3f2a1205841358bb91c1a49dc60c40d7a706009a069c1d7004d03462b281b903fe14ac129847a804f2b841218c2d0f1a034c60780d7077620e44578027186209445db402795c2090c616878d01ae0eec41d80d3181e009c1d4853916f5009e068802681af009c1c680d701a30c4c068897081af0e34570824301a6303c61682a51862063c5db40d3804e0cf46168ae1023a2ccc4b8897301ae0d441a286d30c4201f473b8bb7024e0e3409883130dee25ec62a91ff0536263400e80d282632b846168027067a047459980d706a20d145db812700fa25c4310814d18620a2c13580df0f1a1cb440441278cda090c3c683bb06e61b6c41985c9011e0bba08ecae1185a1e34013833d059e2edc068838d03ed03460e9802714d60cf40aa8097053a1b946168bb70cda2b8415282ff0b8e22ac94d92c504d6033e6db93ec804f009c5db40658f5a20ec432933d0c4e00dca5b80d10bd201842e480e1106620941b5829511720a0c0a08065085d009e1188ae1185a1eb441c88af1066209494d883b0f92090c01389db13be19b406f87af280a1b24962943b006e0a3404f86290b9217ac02f80bd06de047414180cf08ba051420f837c819f4b1402f809f006e033a08ecae105e6031c1d48b7a804f03e46168bb70cda2b8412180270c0e1eb4419929b0cae4b1206bcc2d15c208f40b2814912e2188406b87c3244a4a6c41c9347071a0c4c4bd89fb176e4ac414680f3854e505a06bcae10f5e2eda03bc38d0625013600f8461041900be27c8795003e00bc0268ac915ce50f43498651093e14cc56f83bf01e501363368243009a194499b833d0145013627c801f167214d45ff8345096200ca017c78d003e19b401780df2c6658dca2d883b0ca2112c432933d0067127c60e402f95562b9c11f865106e5008623c824300a62aaa00fc01f004200bc2cb872e805f00bc19e82a50042047c00f855f0ad214cc2b6849f007e00cc074835b04720b54161883b07221f6c7ca9303189500fe5b9851f07c900be010801f0b3615b40178055093e05b400f8569004200bc99485ab081a102c14585970b36118413a402f8042007c2cb855f0b3615a42b68505026e025c26892951432162c00d9652804300842058639003e127c2af859b0f2604c2010c03f003e165c2af85690a6615b424f80210dea00bc102804d063a019c19b804b00ee09840d2821c809b00fc2b6804d03a60cdc200839904c1013601f804c80ef0d341a88b30809b15b424f801f0b2e012c130821d069a0d44235815c805f007c2cb80210dea127c01f859b0a661e4c2b6838d005e08141d2804d03a611343c48b152c6620ec498826109622dda026c521026900be00f85970dea00fc2b4802e8043127c00f855f0b361e4c08e801f0ad20134154838d024e0fec03b849f007e165c2af859b0a6615b41ae8fef02a60bf406b851f004210da0a9c2a502a62c5412e415382a6379419e8203096207620a9c2a50f760972026c12707f6007c03b833d093e00fc2cb82a50abe14cc2b6835d1fde054c033804d1716055c560822882af12c40238b1f17c20ec45ee41538a822c52093c0770ada007c01f83e3054a157c2b48533024d01de19e803f003e15a42b689af062604b4369838d00ee0f8c0748235018230f44834077803e15a418982a90abe1e4c1c6859b093e00fc0b989af0da6165c152856d04ba2c5419f87ba807f00fc25e801f007e10340a9855f0f26192c31c403f807e007c2b4859703320aa48f5859b032a51242af93610b161e4c0a9836d0c360e34299856d093e01dc16789d50bb210140cc833d02ca060c0e9924d08f21e241dc87ef10761edc4188cc9075a055c56f8add15b62afc20e88cc82af11e41dc883b126220b45bb4153803e0bf401f85970b36) (q (ReplayFast.packedGroup 6 0xc0c28a811720f242040218f50816337cc000809b03aa02f40b1851d0162167a05ec00102961d1c20380af00ee5282058c0b120ce41d4021906a8163387c17c40a9807a0d3c04c40a7ac0612aa051c4a3072a070204ccdf30136026424088bd2299010e02188bc8133099404d404390921f0402182ac812b3b6c1868eea81230c0c21c408da3c63eb48ef91c90ba215f203fc0ef08ba059c07f8482802300441fc4077925e0b9a039ca2d044e28ca035c49d17c1008e011843920e901a666a8514809b04d40004033892a01ca017c9e306120ff2016c1bb000100865af801f16ad003e0078020804f1adc0004021956e009c0168021154e4dd497d8077157900b60168ab500422a9c29d8547156e007c55e402d80020084553802d157a0e7c0178ab715722aa4336850311e623dc6f2935d270e1b6c41d88330c9a1944324886525362094060855d093a2acc0738e972772106c0538681274a2abc16393e8805f00b455e802126ea2a9a016c01f156e00b40608021154e009c03b85c0805b0a943888397004d00860138267157a003c010402780021ac455d400f803e2af40078ab90ca20d22007c00f1572127c559866b26ca0cf405186a9157500860079319156d003e1cd800080171ac40004005869a1952001c0952705000600080030942002a001c00f0f1a000c01080050002007c3d6963313720d1427c853505d9002e0078021000a000c00581d3005a03a439c8026805b20ec3e4802d0016000c0078001003e30a4654402d8002007c002800317023054063943b1779009e00280270001002e000801f000a003c0108165001612b401783dc801720ec3e48003000a000400f800b1702305411b80328017000441c88af001e001400580e90eae009a005c00f000630a4000802102ca1564005849f1815003e01080050006000400f8c3516fa0e74016883b001e1f6c60880c7097d00b6000801f186a00145be839d0f0658cc00140218002007c01081d3005a13dc59c402d805a000401081d3000a000c0268b0b18520d22026c4f7000100b6000802103a60014001801f186a2cd45be80d709424d740cd8c10804300140018001003e00b461a8b7d093e4d7460c883b0f9208dc010402d8dc2000c000801f0d522ce4026849f183a12c40344027893e2dda002c001093e0004029801f000a2ce40168c1c80431284608400580421e0c013800100a6000c121879509f21284349943d0a6601ac0058c11184e107429a8b3f077220ec418836107460012005c6e10006090c00081070016194419e81ad08e101ae001824318320e1460540278002014c00f8027183230740078c0b0ca201ac0178bb080d7000c60c8243043a4cdc3368bb0804f0004029801f004e2ce4016c02d00d3128460a402d8002007c61a80030e7212c40e9833d068a13e42eb8bfe804f003c1c98003071a0004029801f000a11dc60282af0e7212c40e9834509f200bc29a8baa800b1e0c00180010496014c01086e10f2a13e43498005067a002c6088c270e622ee2002c1b7278e1044adf9417000a19d42a984452a5a0902005c0030f5a12c4a5b89c71396002c06040218d52074a005c0e10cd61e34121883b106620e43e48865115e48fc242942900fe17a4326864927aa183c37e88970846497436183e880072b8c000800f15b2000c0058165005e2b2a007c4a10001002e0018aab06b6000c0008aab00160ed456e400b8002000c00f8aab00a62b249f2802115c62b9c005855d02122b62005c00300022aac1ac8ad50d96014c55f8ae3003e2b9c3bf8adf05be4cc43358ada8007000400f953915cd00060058003011a009c1238593111620f4000800f03a62b2c97387ad071a0cf40ae80cd01ea0242007c00f00062b2a007c00104ce002c013808d048e164c445883d00060a9497387ad071a0cf45de8393175a01a458c834517561b4c14d8e770a1a0ac41c686d3067a0a6c73b850d036e4f1c14c898d003a246419c85a704fa096c1ed8056800300040018b608017009c2a5800300022d84013808d0b7a222c41e82470a660a94005823315ce04f406a95d9071a034420d842d03de3072005c2670752074c6c2833d01620252001c027000615242a58001011a002c06f82470cda16f42938dbb140e130443f80370b924a6c3b992b080172afc5738c2f15b1000e046866d0002009c12394f925f652f49968593067a0e34303887f110e4a6c0058abf00060ae4146800f06262b9c1c980f315ad003e19e95b7012e0332001c60704d6153c00189b9001d000e1c6833d004e091c046866d0f160a941898ae711f20e4c3928ad915ae000c06a80690d760ac428b829905362642005c59310fe4a6c443888b0cda4cb4a5e878b1b620acc95892c5006e03dc1b28367088e000c10981690dc60d4c4108de28003009c2a6800103a6002c013823b011a164c0e392fb26ea0e341898ac913e227b43e382d0801700040e98027047602342a68593111620f400581a90625002e013937517790006013823b011a15342c9888b107a2214457887f2536221c0e380bd000210fc08e806b26ea4c249a1800b07ba0474013808d047615342c9888710fe4a6c44288af017a000421f806b26ea4c24005802d0cd6126c5d8402d804e4c24046823b0a9a164c443887f2536221445780bd000210fc08e806b26ea) (ReplayFast.packedGroup 6 0x21c00289cf17b612c4066400f804e002c02e4003804e033c0158049001e000c590801f094202a2024c02b0092007c1ee806500d6007c00086ab16dd01ae0158049003e0f74000806500d6036c00f8ad3019e1e341a683b70a7220ea035c02b0092007c1ee80010d56019600f8027019e2b445b68bf318522f6421a806a8093009c024805d97d6022c04c40498002009c067834d009219540694049800200ac1a68049019e2b3c4d689a916d201945ea805d0d562fb2032c7ad10761f243c683df034201b202ec72100562da40008acf069a033c02e8209085e01ba02ec00100562da41cc809700ca00141d281170e420d340678acf135226b4024805d00df126c5ef405d8f5a20ec3e48837103620cc1cc962b085e021405f80c300fe017418781050f3901963908001069a033c56787ad1066209441d88650f9200ac5b48399135226b402481a300da2f5424d8bdf0e8a58ac99e8dad247e52dc03286270bd2182c0b7820680db1eb441d87c90fb60e643c680c702420f7a015c02b004e014c036809d07520924038806f012e0324059409d81322fb2036c0530002009c06880ae805700040138b2500062c8400f86ab164d000e0018098804f0b3c0158313004e027406b8000804f0b3c015831300da009c593406d819e0004062812906960364310878d009601b41ab8145178204b45df40d9819e0274015831309f213fc279800101ae2c840628be481af033caec865507360d2c593409d80560c4c06c402b81ae00ac04e80d9804e2b4a06bc02b013a009c06b409d854a007c04e82cf04ce0f4c5e08b2116d200040f1800481af033c3c6838d2c6620cc412802b17da1e5427c8535178a036406b80db89422f6a06cc38d07461a4c002800110aa2f9a06bc0cf0f1a58cc41c88af01ae2dbc3ab849f16cd035e067878d2c6620ec3e48c29046e0332067c001004e2fc400f8be9019e2c8c06b8b6b2b820b3c5f740d7819e2c8c0138bf1003e2fa4133807117de0b041a683cd17ad033e0138bf1003e2fa40b287330006099c5b54099819e035a002c099179e00140678bcb01b62d8c0298b1b179a2b3406c8bc70e72127c5e440d981322f3c00280d881b72b345e6800517a230a45e38099179e036606784a1179500165e68099179e2b3400f80051795026606d809917a2036400040998132099c5b140db803e2f4406e8b6301b6000206ecacd179a30a42508bc681332b3400f80991795036e06d80d904ce2f4206dc01f0d6e2f4206cc17f1795035e0688bf28117034c0458b6d0a9a4b9c1cc80008117034c5f7800300e20b045ec83cd067a022c0af40038016000c5b68b250e660002067c0d301a22fc4002c0050001022e067808a81ab012c00d840081a72b4412c800081a305fc000408b80e209240aa808b2c5d033e06c876300fa149a066c49f17c500b60008a1f003600b2059c0010ea2080401740a9964e2c2461480c081330c4c1c6939a81270c4c3c883a50ba9010e8e390ab1f56109c8f0402587360f4200ec0c1094a0d2c3e8806d1076051c44385bd18bd006e1ff801b026e102400d86910d66010c00e827b050e0e8c0ef81c7082a0aac98f829f0552009408893eb1b1a0d5c192893d0cbe127c0764025807a000404983ef004a17f419140938002024c272809918f20bec4d84099876610ac329908e81270674000809301320f5442487c101523d2c1a08f5e81532344263904e81334124845908f06fe3d4a049ce1f00e60bec8738d171edd0076204801c80e717648fd401d80860e8c00d931f00020074039923b070501ce19084c700e50076021801b263e0074a338695000101a604989708087000402191f7022248a4021806904fe0a4a034c043000247dc14584430366044400d82a50bc601a41d39555002e0ac2034c043000247dc0d982a50bc60a2c2218111044a0ac40f68017802e00640f382788087010c13d801b00d2007c18984e915460d72034c409009e010c00a827b050e0a1419e801b0002047c0348533013202a42cb839b29f23202054c53300020e6ca7c85970632011c5f64099807a045c236880100ef013c00080770d6226f203bc5151ea2420422886b119a901a601e8001009e01dc08b846d1002294435889bd00d101de000833d00ee4e0c1cd838f1902501c62b4077809e000401e833d00ee011c32a839b071e2fb4a038bd080ef00040078077010f0e6c5694077a42e013c158828d067a000433680770632092c9a682e12582190c25c84a10a3a13b413640778f1e510c4f58343066205140a180870952556c81c4043826e006e00d818d0525006e13f807700860a7c1c6818d030e102403892150a0a13fc27a84fb054a062c0b28001013202c400d849b01da181421e86948037128c24584ef003602a41a78721195102c623d88c52bb202ca04cc18b081201dc021829f031a061c038921509f60a940bd8165014603342bd80b10e420262066c071242a141427d849b050203b430280bd03ca27d205ec3a50ac63fb2058c57b003615cc39b922b09b5028e1ca845905b1026601e8099087e028ca8840af8d622faa03bc18700e24854282817b043e0b2c24d80ec808706340c3840900e2141427f84f509f6062c0bd8165000209fc8fb81cf054a37cc15880010162010c0a58747015e097c03b81fd2781010e0b1851d0602)))) (q (q (ReplayFast.packedGroup 6 0x10e27081bd26260caa00ec00d003a04da01fc013211100761d5800d030a0d5400e8111243608041bb81190b6e0f9495d81b3083200462478010803b0d6c1d5800d053e09ec38e8043003a1e5c2ba8355001e0f940098419007e11ec05b84dd191d00fe081826e803b004c01e8df3001a09ec250849f003a00fc6d7805b1d7a3d7c7a581931ea50076009811f00020cf400e9379033e255c3bd8daf00b6306c0744043801a0eac14f871d030a09ec021825f0aea09ba021c055008500d67f4817113ee1144ad7403380260fd2006c013001a0fd2007c419091e00cc259400d80be018c13d800105520a7c0068035049e004c26c83fb08d2003c0c180670dc20d5c2758201012615dc24589470d060194857903b209a429431a862904aa0f1c9ea406780260fec0c1800f08fa11a426c85e10af61c841d287370cf60bf48578f5b1abe427201ac599093e166c01a835709d6060c199952d022900d62cd849f0b3211a41fd801f07560d7401a86af0d0a5634acb925e806b004c8f5803520b10036154829f00c609ec000818300ce093c009833d001a0d5c1e5820100920f5c7e5400d802647ac26c806b0e4242bc1378fc91eb64134229800c80d70d7419383ab0f2e1e7c1bc86af045e1244251923904be09ba033c4a1002642bc1378fc91eb6114c0954065802642b2031d1ef0002060c100801313a9013e1fd84a31cc211f41f9403b836a15ea01cc01320f500d60098ee70026136481d90ad215e3f2484a905d209a0f0c34581010c52027c2b0402b8026018c7e740298af2007c2b9401984ea0f82009c029003600640008013059100a600980190099007600f82e926f10066000830904f60a1c009802b00320aa4014846d18f21d6a00cc001009e0a1c00c801d003600ac6a8827b00e61fbc423804f0bb20004009802b063e0b4cad0803508a2541463c90de806b004c015831f117a568200ec013061a05c47f482fb09763d0200cc0010026006420482a915290066000828704f6004c00c801d00362a5200ec28704f60064129801b00aa013c0008013006a4c7c01c803b03d20194033943d0946064400e4067850e09ec00c801b00aa0004009835d0dba019c2d0875f0b9d019e027801d80260c341698497003a114cac24065803207a498f805509360a4201dc3cf00360a1c099847f021a1d9c4d187a28073006c02783a900ea4bc46e184f106b900d6143827b0032004c038803913ce0e94945828704f600e41d2801313ce0064038818500aa000401a83fb0076010e24f865c8077004c015810309460fbc2578a31093100d6143827b006900e600c807102f20614129801b00560eac00f8039001611a499488290b5a0b6201cc01900e20eac00f818504a6006c00080130d2e08842708035058a125a01ac019030a0154038865d08fa006c0278457011a013c000801300560bec01a8efb09aa3afc0ed8ef6806b00ec0278013008644d47b881db225100660008013061a00ac7688e2305f631e47e8401380260aa400c8013802600d401c81b300bf088c00040398002004c07d8309061a019a00cc0130366006414f803504f6004c000804f005647ac0398065061a1f9c2ec805f1fc60fec35286291fb600e480c405f881600ac8f5830d07f6017c8154065861a40b202fc50b137a17a47eb40498756510412f40358002004c0d9809080331024009c0010026017c00c8201061228ba00cc06503da00d400c8049022214c41438001009e004c1b785e303ce1794184802b022e01dc23640658026000402f83092731017e009801b00020c2423985fa80bb18e427684b68093004c01640178a020fb4218893c8027012400b958b27d6006c009828700560e8c09b802787ca123c10c401780260d54024801b026e4c7c1d1923b1931004e024829f0552005c13f853d0036000401393eb06be0a940098e1f2b7611445c64027802e09fc024853d022209fc01582a91aa2006c00082a5033a47ec3f78847004e01ec1af80132b760e245c640278036017409b40178092006c015828b2622110c13c804903da0aa400d8001054a178c015828b26221064221802702220cb419780171d3e14a409b931500be0d7c1d2825b00261e5c31584a71c3d017e0158001054a0e3448683ab1f4a235430d80b080270c0c009405d83e63262013c621004d004e876914f00263de2013c02700930aa402482870092017413d804f0002017c0ce8e1f00ca31e46ae812908a90196186844880bf00ac04a84bb1a390176024800100ba0a1c1f58c7904f60c347ea405d80560c3476a404981220002015c28500fa00ac0a440478a4e25c2015c3030001009e00d86f4801f06d4251400b842a088434b92b6800b000c336809700a601c412481fb01920014000940d0f1a002c5818aff15d2228c36588371066207c211958927c61bec2618aec800b000c1528005067a003c1d48046801f000c336878d000a0cf4366883325364b1441d8887280a090c06f82a5008e00140298001050e025c12480710192071c15282a9001e562c1f38533264e002c35b8c82801f47ac0b88ed11c4614bc02f8d5d011241643d887b5013e098a002c097049201c4064829d0ec602e4138804c8007003c2508005001e007c0138003047e033c0058bf302122f62002c00f003e009c00189b90002033c1ee838f0736) (ReplayFast.packedGroup 6 0x3d3c31484092c1a419a005c4090031001e0048005003e1bd400e8013000a002437a8001074a001c14f82a9003e1c841c6816503320a2c005800d08324c4416b86030792243441f84871b5e03a44ba834d25d64bea006c19900aa00040f682f08017004c04d9075208a3d3c12b8629006e027cb06906707f60154129906903da41b41e1806120a6042c3ce4009800a0024005840909e6006c00a400b80220026009829f05520004002800b001210246f980030032005c82280d51e9e00341169067013e049200cc01b09ea0052004c00b000a000c00c8013000a0aa4004828b0832526c001807900161e5c151838d03320c5c95983ab02aa241423f81cd1f4a124c097847b015a14cc97d8c7f03ee2c0a004c3fb00160aa40028009003b000c00cc04b002f020c03495b68013004c0b28199062e094c26c80ad001214cc024400b800a005c00d800a802f0014000828b0b1a005c20c84a10f02526c4869355074604dc0098018802f00141c682a9053e0a2c00180170096020c0d795b6803305ac0608013015a008c5ad86510041005e250849f014a13f450c8317049a138c230801901760eac1c08728802b004c296804c802300140e5400f802610ac1c3400d802637cc11683ff0026026c83485cd20cd002e009804d09da12dc20489e2801300ec0098ee91eba42c46dc9096800b0a14002800908120004006827b0036002c007801109e6004c154852d0ea100461ff835d0a020aa41508a96801f006c2768597093e167402c86890d4d00360028009001e0002002c013001a001400080090036002c1ff827b002210fc25080150dc213cc29688d91c45005600d835d0b7e140449e82e30aca48ec1d181fe80230ffc00d801d0022128c244801b0bc6005437586e9099e09a416680eb0ae21a9a00ac35d0b7e140400b955703921332008c24b0b2e127c1054005802600040058009000a006c160800d04f6103c0298581087e09240b283ff0936004475285208023004c76880a71fd10016004818109fe002c00d833d001a015c13d801300a6059425181ab0842122c6d780050781003620480098016002400a82a900020a843a8845f1a5d0026004827b001a00f46f9843f007e0f5400990ad1dce0d0481d400d8026002413d80110dc2003425182f5007a36bc856903b04224222006c01104f6003400484190016092c3ca849f287a1a4c0b9802508c626ba012c001003b004c6d7802702520302008c01304f60034004800b038e000419e835d0022007c01986b3003a4c7c0ad80391b5e009200ec35d00661a44125801d27e6056200ec1d10de5004600984a3025e0bd46d78010801b0024005800100e2014c124819526c20b6c251815505ea05f41ba818280130fec006800b000207741ec849b001253140c48a948013004c00681b500163a2400081dd04f6128400489d30bb608ac4ea400986360d741fd80130622176c0da8f5b215a42bc773903b212a57c4855909d006e580c6f18255095200241e18611011e02843fc80ef0cee19e435f87b724621e9466480cb0282141a006c3fb003a09ec005800d0052128c23e80410056015412986b3265204e44d185ad01fa043401781eb263e0b641898e56805f004c03a8e9d027e10ec774903d21663d7484f960304aa00c2015c001002627540a781828053002c00e827b001a092c24f812d00510036009835d062200ac251847d001900ae1ae8cef0496127c014c02900aa113a014c01303f205dc4ea401d8016000403891eb07f6004c038805302ca27540a78e23009e3b42008c0c107824e0c5228a4115ea31a462f80810005003681d85b32129002e006800b000209ec00e82a90026006c20480451be60cf401480111d9e3edc7e68fc106820f540158fc505ee278a014c01b0ea213b425b802e803b0004005800d001f0aa400d84090ea2073c017400d801e002c00d827b067a0034013801d162a1eec158828d280a000a013c0131be647ac7678fb71f9e3f3479e8fc106820e2200ec00b0036003400783550165003e005801b001e0afc14f800d0052007419e8027002100a600991eb1d9e3f3c79e8fc101e23ee2013c01b00b90076007800b039e0034009801b13c5004618287bb0caa2c52007c0010016003414f801b23d6004c82c8fe902e227dc00783890e4221041d5925324e1003e009803520b10036204800b801a002c05580510942126c219400b801a002c0078027003e078400e81370222046420c835502a208042db92bb06de02d400883e4804f003409b801d001a044408c800f083206141ad835502a208049f585b70b761a6c95d879f03e2582c3cb822e803b002c54a8000801f004c005800d00aa094c237800f026e04ec0bc8185021e007400f805a803b01540f682d12d0e0fda007c00b00021d1c009846f067a2b241b78003051a50145d4400b801a0074005813706aa0e949f5400b801a04dc005800d003a007c0f0800f004e08842778043017a00a2021c0130a361872007c013001a003c08780010a0a0d6c005801d074a071430e801f071a148c058400f8016007400f800d001e0f92005c00d026e0034129801d003e07840bc80430016016e23480a31051010e13d801d001a015412983fb0086007c0f0813b09de004c00684d9003a007c390800104320b9423e849b058a3dcc8598d5f213d)) (q (ReplayFast.packedGroup 3 0xe340088165000e00241d2800f0226002a007c62100f650340d7853e80130014205801104fe004c00d92b3062e187c30c829f07560e2c29e800a800f0524004800f1166001a009c0050816104c0194011850e00161528004801f004c116400b80261872004c01320cd001e0099032800b00140168007082a001437a82a9000e001407c807d012e2ca4001800b003e116c2068009001b07cc250800f1695002613e85b90011002eadb80df008e020a004c3ab05d60cd43b3847e800f002400280070036002c107876f0da6024c026400b800a002439082a9053e001c00d91eb001a007c001800b002d00360099075208a) (q (ReplayFast.packedGroup 1 0xa240024001802200b4009811f0022000406a80050022188400180130552102c1528017001a04da000c0010006001413f801300360aa420582a5033a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34742 : (runProg 6 (evenMask 217) (s34742,get4 s34742 0) p34742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h32 h42 h44 h58 h82 h84 h86 h88 h90 h100 h104 h106 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s34742 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,Z7118,(R u1 Z3 1)⟩,⟨Z723,Z4450,Z723,Z723⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5523 u90 90),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2635 113),Z6458,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z152,Z3759,(R Z7246 u82 82),Z152⟩,⟨(R u84 Z1004 84),Z4696,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1999 u40 40),(R Z5870 u120 120),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6614,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3994 u72 72) u90 90),Z7466,(R u1 Z414 1)⟩,⟨(R u58 Z1301 58),(R Z4894 u72 72),(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨(R Z2291 u106 106),Z6080,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3128 63),Z6819,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z601,(R Z4180 u120 120),Z7710,Z601⟩,⟨Z1492,(R Z5114 u90 90),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6215 u44 44) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),Z6979,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3581,(R Z7158 u44 44),(R u65 Z24 65)⟩,⟨(R u79 Z748 79),Z4496,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1879,(R (R Z5574 u90 90) u120 120),Z1879,Z1879⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6500,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3811,(R Z7269 u82 82),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4728 u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5968,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u58 Z2966 58),(R Z6675 u44 44),(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨Z465,(R (R Z4038 u72 72) u120 120),Z7594,Z465⟩,⟨(R Z1364 u31 31),(R Z4962 u87 87),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2338,Z6120,Z2338,Z2338⟩,⟨Z3177,Z6846,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z619 15),(R Z4346 u87 87),Z7744,(R u15 Z619 15)⟩,⟨(R Z1525 u22 22),Z5183,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2503,Z6255,Z2503,Z2503⟩,⟨Z3321,Z7012,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R Z7186 u82 82),(R u1 Z41 1)⟩,⟨(R u15 Z765 15),Z4605,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1929,Z5623,Z1929,Z1929⟩,⟨(R u113 Z2744 113),(R Z6551 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z251,Z3866,(R Z7338 u44 44),Z251⟩,⟨Z1236,(R Z4756 u72 72),Z1236,Z1236⟩,⟨(R u58 (R u42 Z2144 42) 58),Z6014,(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨(R u63 Z3025 63),Z6719,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4098,Z7641,(R u15 Z513 15)⟩,⟨Z1397,Z4989,Z1397,Z1397⟩,⟨(R u42 Z2355 42),Z6148,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R Z3225 u122 122),Z6888,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4374 u90 90),(R Z7789 u44 44),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5439 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),Z6314,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R Z7043 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,(R Z7224 u82 82),(R u1 Z92 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z4636,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1956,Z5806,Z1956,Z1956⟩,⟨(R u86 Z2798 86),Z6580,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3939,Z7393,(R u15 Z309 15)⟩,⟨Z1280,(R (R Z4822 u72 72) u90 90),Z1280,Z1280⟩,⟨Z2235,Z6050,Z2235,Z2235⟩,⟨Z3071,(R Z6753 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),Z4138,(R Z7680 u44 44),(R u79 Z557 79)⟩,⟨Z1452,(R (R Z5088 u87 87) u90 90),Z1452,Z1452⟩,⟨Z2378,(R Z6184 u82 82),Z2378,Z2378⟩,⟨(R u127 Z3250 127),(R Z6915 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,(R Z4408 u90 90),(R Z7844 u44 44),Z704⟩,⟨Z1782,(R Z5486 u87 87),Z1782,Z1782⟩,⟨(R u113 Z2573 113),Z6412,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3464,Z7071,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3536,(R Z7123 u44 44),(R u1 Z7 1)⟩,⟨(R u15 Z731 15),(R Z4460 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5531 u90 90),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2652,Z6472,Z2652,Z2652⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3763,(R (R Z7252 u44 44) u82 82),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4704,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2006 104),(R Z5887 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6624,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4002 u72 72),Z7568,(R u1 Z424 1)⟩,⟨(R u58 Z1306 58),(R Z4906 u87 87),(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨Z2304,Z6087,Z2304,Z2304⟩,⟨(R u63 Z3140 63),Z6829,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z605,Z4188,(R Z7723 u44 44),Z605⟩,⟨Z1497,Z5134,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6220 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6987 u44 44),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R Z7163 u44 44),(R u65 Z28 65)⟩,⟨(R u79 Z752 79),(R Z4504 u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1896,(R Z5579 u90 90),Z1896,Z1896⟩,⟨(R u49 Z2707 49),(R Z6514 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R Z7280 u82 82),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4736 u72 72) u87 87),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u42 Z2086 42),Z5990,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u58 (R u42 Z2977 42) 58),(R Z6680 u44 44),(R u58 (R u42 Z2977 42) 58),(R u58 (R u42 Z2977 42) 58)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4046 u72 72),(R Z7607 u44 44),(R u42 Z475 42)⟩,⟨Z1376,(R Z4966 u90 90),Z1376,Z1376⟩,⟨Z2342,Z6128,Z2342,Z2342⟩,⟨(R u58 Z3190 58),(R Z6858 u44 44),(R u58 Z3190 58),(R u58 Z3190 58)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4353 u87 87),Z7755,(R u15 Z631 15)⟩,⟨(R u86 Z1546 86),(R Z5191 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2524 49),Z6264,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z7023,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R Z7192 u82 82),(R u1 Z45 1)⟩,⟨(R u79 Z785 79),(R Z4609 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1933,Z5652,Z1933,Z1933⟩,⟨Z2755,Z6556,Z2755,Z2755⟩⟩,⟨⟨(R Z268 u22 22),Z3875,Z7351,(R Z268 u22 22)⟩,⟨Z1245,(R Z4767 u72 72),Z1245,Z1245⟩,⟨(R u58 (R u42 Z2155 42) 58),Z6022,(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,⟨(R u63 Z3036 63),(R Z6726 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4108,(R Z7647 u44 44),(R u15 Z524 15)⟩,⟨Z1404,(R Z5026 u120 120),Z1404,Z1404⟩,⟨(R u42 Z2359 42),Z6155,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R Z3229 u122 122),Z6898,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z685,(R Z4386 u90 90),(R Z7809 u44 44),Z685⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5446 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2542 49),Z6328,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R (R Z7048 u44 44) u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R Z7229 u82 82),(R u65 Z115 65)⟩,⟨(R Z889 u22 22),Z4646,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z1961 104),Z5812,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u63 Z2811 63),Z6586,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3955,(R Z7418 u44 44),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),(R Z4836 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2240,Z6056,Z2240,Z2240⟩,⟨Z3107,(R Z6760 u82 82),Z3107,Z3107⟩⟩,⟨⟨Z573,Z4153,Z7689,Z573⟩,⟨Z1464,(R Z5098 u87 87),Z1464,Z1464⟩,⟨Z2388,(R Z6191 u82 82),Z2388,Z2388⟩,⟨(R u127 Z3254 127),Z6934,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z709,(R Z4413 u90 90),Z709,Z709⟩,⟨(R Z1789 u36 36),(R (R Z5503 u87 87) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2597 49),Z6426,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,Z7097,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,Z7131,(R u1 Z12 1)⟩,⟨(R u15 Z737 15),Z4468,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1859 100),(R (R Z5556 u90 90) u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6479,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨(R u84 Z181 84),Z3769,(R Z7257 u82 82),(R u84 Z181 84)⟩,⟨Z1038,(R Z4712 u120 120),Z1038,Z1038⟩,⟨(R u104 Z2013 104),Z5955,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2930 49),Z6660,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4018 u72 72),Z7578,(R u65 Z440 65)⟩,⟨Z1341,Z4913,Z1341,Z1341⟩,⟨Z2317,Z6095,Z2317,Z2317⟩,⟨(R u127 Z3153 127),(R Z6834 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z610,(R (R Z4316 u87 87) u90 90),Z7728,Z610⟩,⟨(R u32 Z1503 32),Z5159,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2477 u44 44),(R Z6228 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3291 127),Z6993,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z7173 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z757 79),Z4511,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,(R Z5583 u90 90),Z1911,Z1911⟩,⟨(R u49 Z2719 49),Z6535,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7287 u82 82),(R u65 Z232 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4742 u72 72),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2128,Z5996,Z2128,Z2128⟩,⟨(R u58 (R u42 Z2981 42) 58),Z6690,(R u58 (R u42 Z2981 42) 58),(R u58 (R u42 Z2981 42) 58)⟩⟩,⟨⟨Z496,(R Z4064 u87 87),(R Z7623 u44 44),Z496⟩,⟨Z1387,(R Z4974 u90 90),Z1387,Z1387⟩,⟨Z2347,Z6134,Z2347,Z2347⟩,⟨Z3197,Z6871,Z3197,Z3197⟩⟩,⟨⟨Z643,(R (R Z4358 u87 87) u120 120),(R Z7760 u44 44),Z643⟩,⟨(R u32 Z1618 32),(R (R Z5423 u87 87) u90 90),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u113 Z2528 113),(R Z6276 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,Z7031,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R Z7199 u82 82),(R u65 Z66 65)⟩,⟨Z811,Z4614,Z811,Z811⟩,⟨Z1943,Z5700,Z1943,Z1943⟩,⟨Z2767,Z6562,Z2767,Z2767⟩⟩,⟨⟨(R u86 Z290 86),Z3882,(R Z7365 u44 44),(R u86 Z290 86)⟩,⟨Z1256,(R (R Z4811 u72 72) u87 87),Z1256,Z1256⟩,⟨(R Z2211 u44 44),Z6031,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3050 127),Z6735,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4116,(R Z7655 u44 44),(R u79 Z539 79)⟩,⟨(R u32 Z1413 32),Z5047,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2363,Z6162,Z2363,Z2363⟩,⟨(R u63 Z3237 63),(R Z6906 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,(R Z4392 u90 90),Z7815,Z692⟩,⟨Z1712,(R Z5453 u87 87),Z1712,Z1712⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6342,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3437,Z7055,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R Z7234 u82 82),(R u65 Z126 65)⟩,⟨(R Z940 u20 20),Z4680,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1965 104),Z5816,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u127 Z2846 127),Z6591,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z364,Z3967,Z7431,Z364⟩,⟨(R u58 Z1292 58),(R Z4870 u72 72),(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨Z2275,Z6062,Z2275,Z2275⟩,⟨(R Z3119 u122 122),Z6806,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z589 u44 44),Z4158,Z7694,(R Z589 u44 44)⟩,⟨(R Z1470 u31 31),(R Z5102 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2395 u106 106),(R Z6196 u82 82),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3258 127),(R Z6966 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,(R Z4419 u90 90),Z715,Z715⟩,⟨(R u100 Z1798 100),(R (R Z5507 u87 87) u120 120),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2609 49),Z6438,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3496,Z7105,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7140 u44 44),(R u65 Z20 65)⟩,⟨(R u79 Z744 79),Z4484,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1868 100),(R (R Z5563 u90 90) u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6488,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨Z194,Z3794,(R Z7262 u82 82),Z194⟩,⟨(R u86 Z1057 86),Z4720,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2029,Z5960,Z2029,Z2029⟩,⟨(R u113 Z2955 113),Z6666,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4030 u72 72),Z7586,(R u65 Z449 65)⟩,⟨Z1351,(R (R Z4952 u87 87) u90 90),Z1351,Z1351⟩,⟨Z2327,Z6108,Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z6842,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z615,(R Z4324 u87 87),Z7737,Z615⟩,⟨(R u32 Z1512 32),Z5163,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u104 Z2494 104),Z6248,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3317,Z6998,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R Z7179 u82 82),(R u1 Z37 1)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4591,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1920,Z5589,Z1920,Z1920⟩,⟨(R u113 Z2733 113),Z6540,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,Z7320,(R u65 Z239 65)⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R Z4748 u72 72) u120 120),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R Z2134 u106 106),Z6008,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u58 Z2987 58),Z6703,(R u58 Z2987 58),(R u58 Z2987 58)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4074,Z7633,(R (R Z509 u90 90) u106 106)⟩,⟨Z1392,(R Z4978 u90 90),Z1392,Z1392⟩,⟨Z2351,Z6139,Z2351,Z2351⟩,⟨Z3217,(R Z6876 u44 44),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z648 79),(R Z4366 u87 87),Z7766,(R u79 Z648 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R (R Z5428 u87 87) u90 90) u120 120),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2532 113),Z6308,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,(R Z7038 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3668,(R Z7218 u82 82),Z88⟩,⟨(R u49 (R u1 Z831 1) 49),Z4628,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1952 104),Z5791,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2778 u22 22),Z6571,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z300,(R Z3895 u72 72),(R Z7383 u44 44),Z300⟩,⟨Z1261,(R (R Z4817 u72 72) u90 90),Z1261,Z1261⟩,⟨Z2218,(R Z6036 u82 82),Z2218,Z2218⟩,⟨(R u127 Z3061 127),(R Z6743 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4132 u87 87),(R Z7673 u44 44),(R u79 Z550 79)⟩,⟨Z1430,Z5053,Z1430,Z1430⟩,⟨(R u42 Z2367 42),(R Z6172 u82 82),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3244 63),(R Z6911 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z696,(R Z4404 u90 90),Z7837,Z696⟩,⟨(R u100 Z1751 100),(R Z5479 u87 87),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6406,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3455,Z7062,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R Z7240 u82 82),(R u65 Z130 65)⟩,⟨(R Z969 u87 87),Z4688,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1969,(R Z5863 u120 120),Z1969,Z1969⟩,⟨Z2870,Z6608,Z2870,Z2870⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z3976 u72 72),Z7441,(R (R Z378 u24 24) u40 40)⟩,⟨Z1296,(R Z4874 u72 72),Z1296,Z1296⟩,⟨(R u100 Z2285 100),Z6068,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R Z3123 u122 122),(R Z6813 u44 44),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z594,Z4172,Z7701,Z594⟩,⟨Z1480,(R Z5109 u90 90),Z1480,Z1480⟩,⟨(R Z2399 u106 106),(R Z6204 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3263 127),Z6972,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,Z4434,Z719,Z719⟩,⟨Z1817,(R Z5517 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2624 113),Z6452,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,Z7112,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,Z7119,(R u1 Z4 1)⟩,⟨(R u15 Z726 15),Z4452,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5528 u90 90),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2636 113),Z6460,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3760,(R Z7248 u82 82),(R Z162 u20 20)⟩,⟨(R u84 Z1006 84),(R Z4698 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2001 u40 40),Z5871,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,Z6618,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3996 u72 72) u90 90),(R Z7479 u44 44),(R u1 Z415 1)⟩,⟨(R u58 Z1303 58),(R Z4899 u72 72),(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨Z2295,(R Z6082 u44 44),Z2295,Z2295⟩,⟨(R u63 Z3136 63),(R Z6824 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z602,Z4182,(R Z7718 u44 44),Z602⟩,⟨Z1494,Z5118,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6216 u44 44) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6980,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3585,Z7159,(R u65 Z25 65)⟩,⟨(R u79 Z749 79),Z4498,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1892,(R Z5576 u90 90),Z1892,Z1892⟩,⟨Z2700,Z6504,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z211 1),Z3813,(R Z7270 u82 82),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4730,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u120 120),Z5970,(R (R u104 (R Z2080 u72 72) 104) u120 120),(R (R u104 (R Z2080 u72 72) 104) u120 120)⟩,⟨(R u58 (R u42 Z2968 42) 58),(R Z6676 u44 44),(R u58 (R u42 Z2968 42) 58),(R u58 (R u42 Z2968 42) 58)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4040 u72 72) u120 120),Z7597,(R u42 Z466 42)⟩,⟨(R Z1366 u31 31),(R (R Z4963 u87 87) u120 120),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2339,Z6124,Z2339,Z2339⟩,⟨(R u58 Z3182 58),Z6848,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4348 u87 87),Z7745,(R u15 Z621 15)⟩,⟨(R u86 Z1534 86),Z5186,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2509 49),Z6256,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3322,Z7013,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R Z7189 u82 82),(R u1 Z42 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4606,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1930,Z5648,Z1930,Z1930⟩,⟨(R u113 Z2745 113),(R Z6552 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z258,Z3868,Z7343,Z258⟩,⟨Z1238,(R Z4759 u72 72),Z1238,Z1238⟩,⟨(R u42 Z2145 42),Z6015,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3030 63),Z6720,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4100,Z7643,(R u15 Z517 15)⟩,⟨Z1398,Z5001,Z1398,Z1398⟩,⟨Z2356,(R Z6150 u44 44),Z2356,Z2356⟩,⟨(R Z3226 u122 122),Z6889,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4375 u90 90),(R Z7803 u44 44),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5441 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),Z6316,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,(R Z7044 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3684,(R Z7225 u82 82),(R u1 Z101 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R Z4638 u120 120),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1958,Z5807,Z1958,Z1958⟩,⟨(R u86 Z2799 86),(R Z6582 u44 44),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u15 Z314 15),Z3943,Z7411,(R u15 Z314 15)⟩,⟨(R Z1282 u90 90),(R (R (R Z4823 u72 72) u90 90) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2236,Z6051,Z2236,Z2236⟩,⟨Z3080,(R Z6754 u82 82),Z3080,Z3080⟩⟩,⟨⟨Z562,Z4140,Z7683,Z562⟩,⟨Z1454,(R Z5090 u87 87),Z1454,Z1454⟩,⟨Z2382,(R Z6186 u82 82),Z2382,Z2382⟩,⟨(R u127 Z3251 127),Z6919,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z706,(R (R Z4410 u90 90) u120 120),(R Z7846 u44 44),Z706⟩,⟨(R Z1786 u36 36),(R Z5487 u87 87),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6414,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3465,(R Z7077 u44 44),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3540,Z7124,(R u1 Z8 1)⟩,⟨(R u15 Z732 15),Z4462,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5551 u90 90),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2658,(R Z6474 u44 44),Z2658,Z2658⟩⟩,⟨⟨(R u84 Z175 84),Z3764,(R Z7253 u82 82),(R u84 Z175 84)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4706,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 Z2007 104),Z5915,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6654 u44 44),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4004 u72 72),(R Z7573 u44 44),(R u1 Z426 1)⟩,⟨(R u58 Z1307 58),(R Z4907 u90 90),(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨Z2312,Z6088,Z2312,Z2312⟩,⟨Z3149,Z6830,Z3149,Z3149⟩⟩,⟨⟨Z606,(R (R Z4313 u87 87) u90 90),(R Z7724 u44 44),Z606⟩,⟨Z1499,(R Z5135 u120 120),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6222 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),Z6988,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,(R Z7164 u44 44),(R u65 Z29 65)⟩,⟨(R u79 Z753 79),Z4506,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1897,(R Z5580 u90 90),Z1897,Z1897⟩,⟨(R u49 Z2713 49),Z6519,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3826,(R (R Z7283 u44 44) u82 82),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4737 u72 72) u90 90),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u42 Z2087 42),Z5991,(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u58 Z2978 58),(R Z6682 u44 44),(R u58 Z2978 58),(R u58 Z2978 58)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4048 u72 72),Z7608,(R u42 Z478 42)⟩,⟨Z1377,(R Z4967 u90 90),Z1377,Z1377⟩,⟨Z2343,Z6130,Z2343,Z2343⟩,⟨(R u58 Z3194 58),Z6860,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4354 u87 87),Z7756,(R u15 Z632 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5418 u87 87) u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2525 113),Z6270,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R Z7027 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R Z7194 u82 82),(R u65 Z62 65)⟩,⟨(R u79 Z788 79),(R Z4610 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1934,Z5675,Z1934,Z1934⟩,⟨Z2756,Z6558,Z2756,Z2756⟩⟩,⟨⟨(R Z270 u22 22),Z3878,Z7356,(R Z270 u22 22)⟩,⟨Z1247,(R (R (R Z4799 u72 72) u87 87) u90 90),Z1247,Z1247⟩,⟨(R u58 (R u42 Z2156 42) 58),Z6023,(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨(R u63 Z3037 63),Z6727,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4110 u120 120),Z7648,(R u15 Z525 15)⟩,⟨(R u32 Z1406 32),Z5027,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u42 Z2360 42),Z6156,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3232 63),(R Z6901 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z688,(R Z4387 u90 90),(R Z7810 u44 44),Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5450 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z6330 u44 44),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3399,(R Z7049 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R Z7230 u82 82),(R u65 Z116 65)⟩,⟨Z917,Z4674,Z917,Z917⟩,⟨(R u104 Z1962 104),Z5813,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z2814 63),Z6587,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3959,Z7423,(R u79 Z344 79)⟩,⟨Z1287,(R Z4845 u72 72),Z1287,Z1287⟩,⟨Z2241,Z6058,Z2241,Z2241⟩,⟨Z3116,(R Z6762 u82 82),Z3116,Z3116⟩⟩,⟨⟨Z579,Z4154,Z7691,Z579⟩,⟨Z1465,(R (R Z5099 u87 87) u120 120),Z1465,Z1465⟩,⟨Z2389,(R Z6192 u82 82),Z2389,Z2389⟩,⟨(R u127 Z3255 127),Z6959,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z710,(R Z4415 u90 90),Z710,Z710⟩,⟨Z1791,(R Z5504 u87 87),Z1791,Z1791⟩,⟨(R u49 Z2598 49),(R Z6430 u44 44),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,Z7098,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3555,(R Z7132 u44 44),(R u1 Z16 1)⟩,⟨(R (R u15 Z741 15) u31 31),Z4478,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5557 u90 90),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6482,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z182 100),Z3773,(R Z7259 u82 82),(R u100 Z182 100)⟩,⟨(R Z1044 u22 22),Z4714,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2015,Z5956,Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z6662,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4020 u72 72),(R Z7583 u44 44),(R u65 Z441 65)⟩,⟨Z1343,Z4917,Z1343,Z1343⟩,⟨Z2318,(R Z6102 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3154 127),Z6835,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z612,(R Z4318 u87 87),Z7730,Z612⟩,⟨(R u32 Z1504 32),Z5160,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2478 u40 40),Z6242,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3293 127),Z6995,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R Z7176 u82 82),(R u65 Z34 65)⟩,⟨Z758,Z4512,Z758,Z758⟩,⟨Z1912,(R (R Z5584 u90 90) u120 120),Z1912,Z1912⟩,⟨(R u113 Z2727 113),Z6536,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R Z7288 u82 82),(R u65 Z233 65)⟩,⟨Z1141,(R Z4743 u72 72),Z1141,Z1141⟩,⟨(R Z2130 u106 106),Z5998,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u58 (R u42 Z2982 42) 58),Z6694,(R u58 (R u42 Z2982 42) 58),(R u58 (R u42 Z2982 42) 58)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4066 u90 90),(R Z7624 u44 44),(R Z506 u90 90)⟩,⟨Z1388,(R Z4975 u90 90),Z1388,Z1388⟩,⟨Z2348,Z6135,Z2348,Z2348⟩,⟨Z3201,Z6872,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4360 u87 87) u120 120),(R Z7761 u44 44),(R u79 Z645 79)⟩,⟨(R u32 Z1619 32),(R (R Z5425 u87 87) u90 90),(R u32 Z1619 32),(R u32 Z1619 32)⟩,⟨(R u113 Z2529 113),Z6282,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,Z7032,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R Z7215 u82 82),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4616,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1944,Z5701,Z1944,Z1944⟩,⟨Z2774,Z6563,Z2774,Z2774⟩⟩,⟨⟨(R u86 Z292 86),Z3884,Z7366,(R u86 Z292 86)⟩,⟨Z1257,(R (R Z4812 u72 72) u87 87),Z1257,Z1257⟩,⟨(R Z2212 u44 44),Z6032,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3051 127),Z6737,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4118,(R Z7662 u44 44),(R u79 Z543 79)⟩,⟨(R Z1418 u20 20),Z5050,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2364,Z6163,Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R Z6907 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,(R Z4398 u90 90),(R Z7833 u44 44),Z693⟩,⟨(R u42 Z1729 42),(R Z5473 u87 87),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2547 49),Z6344,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3445,Z7057,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R Z7235 u82 82),(R u65 Z127 65)⟩,⟨(R Z941 u20 20),(R Z4682 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1966 104),Z5828,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u127 Z2849 127),Z6594,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z3973 u72 72),Z7432,(R Z375 u40 40)⟩,⟨Z1293,(R Z4871 u72 72),Z1293,Z1293⟩,⟨(R u100 Z2276 100),Z6063,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3120 u122 122),Z6807,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z590 u44 44),Z4160,Z7695,(R Z590 u44 44)⟩,⟨(R Z1471 u31 31),(R Z5103 u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2396 u106 106),(R Z6198 u82 82),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3259 127),Z6967,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z716,(R Z4420 u90 90),Z716,Z716⟩,⟨(R u100 Z1799 100),(R Z5508 u87 87),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2610 49),Z6442,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z7107,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R Z7147 u44 44),(R u65 Z21 65)⟩,⟨(R u79 Z745 79),Z4490,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R Z5564 u90 90),Z1871,Z1871⟩,⟨(R u100 Z2687 100),Z6494,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3799,(R Z7266 u82 82),(R u1 Z195 1)⟩,⟨(R u86 Z1058 86),(R Z4722 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5962 u82 82),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u113 Z2956 113),Z6667,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4032 u72 72),Z7588,(R u65 Z450 65)⟩,⟨Z1355,(R Z4954 u87 87),Z1355,Z1355⟩,⟨Z2328,Z6110,Z2328,Z2328⟩,⟨(R u127 Z3165 127),(R Z6843 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z616,(R Z4334 u87 87),Z7738,Z616⟩,⟨(R u32 Z1513 32),Z5164,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u104 Z2495 104),Z6251,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3318,Z6999,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R (R Z7183 u44 44) u82 82),(R u1 Z38 1)⟩,⟨(R u15 Z762 15),Z4600,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1922,Z5617,Z1922,Z1922⟩,⟨(R u113 Z2738 113),Z6546,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z244,Z3860,Z7321,Z244⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4749 u72 72),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2135,(R Z6010 u44 44),Z2135,Z2135⟩,⟨Z3018,Z6713,Z3018,Z3018⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4086,Z7637,(R (R Z510 u90 90) u106 106)⟩,⟨Z1393,Z4982,Z1393,Z1393⟩,⟨Z2352,Z6140,Z2352,Z2352⟩,⟨Z3219,Z6879,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z656 79),(R Z4368 u87 87),(R Z7771 u44 44),(R u79 Z656 79)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R (R Z5429 u87 87) u90 90),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u113 Z2534 113),Z6310,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3372,(R Z7040 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,(R Z7219 u82 82),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4630,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1953 104),(R Z5793 u120 120),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u86 Z2788 86),Z6572,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z302 15),Z3902,(R Z7388 u44 44),(R u15 Z302 15)⟩,⟨Z1273,(R (R Z4818 u72 72) u90 90),Z1273,Z1273⟩,⟨Z2219,Z6040,Z2219,Z2219⟩,⟨(R u127 Z3062 127),Z6746,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4134 u90 90),Z7674,(R u79 Z551 79)⟩,⟨(R u84 Z1440 84),(R Z5054 u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2368,(R Z6174 u82 82),Z2368,Z2368⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z6912 u44 44) u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z697,(R Z4405 u90 90),Z7838,Z697⟩,⟨(R u100 Z1754 100),(R Z5480 u87 87),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2551 49),Z6407,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,(R Z7063 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3741,(R (R Z7243 u44 44) u82 82),Z139⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4690,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1975,Z5865,Z1975,Z1975⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6610 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3978 u72 72),Z7445,(R (R Z379 u24 24) u40 40)⟩,⟨(R u58 Z1297 58),(R Z4875 u72 72),(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨(R u100 Z2286 100),Z6070,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3124,Z6814,Z3124,Z3124⟩⟩,⟨⟨Z595,Z4174,(R Z7707 u44 44),Z595⟩,⟨Z1482,(R Z5111 u90 90),Z1482,Z1482⟩,⟨(R Z2400 u106 106),(R Z6210 u82 82),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3264,Z6974,Z3264,Z3264⟩⟩,⟨⟨Z720,Z4436,Z720,Z720⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5518 u90 90) u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2632 113),Z6454,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,(R Z7113 u44 44),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z7120,(R u1 Z5 1)⟩,⟨(R u15 Z727 15),Z4456,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1852 100),(R (R Z5529 u90 90) u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2645,Z6464,Z2645,Z2645⟩⟩,⟨⟨(R Z163 u36 36),Z3761,(R Z7249 u82 82),(R Z163 u36 36)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4700 u120 120),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5872 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u58 (R u49 Z2914 49) 58),Z6622,(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨(R u1 Z420 1),(R Z3998 u72 72),(R Z7480 u44 44),(R u1 Z420 1)⟩,⟨(R u58 Z1304 58),(R Z4900 u72 72),(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨Z2300,(R Z6083 u44 44),Z2300,Z2300⟩,⟨(R u63 Z3137 63),Z6825,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z603,Z4184,Z7719,Z603⟩,⟨Z1495,Z5126,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),Z6982,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,Z7160,(R u65 Z26 65)⟩,⟨(R u79 Z750 79),Z4500,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1893,(R Z5577 u90 90),Z1893,Z1893⟩,⟨(R u49 Z2705 49),Z6510,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3816,(R (R Z7278 u44 44) u82 82),(R u1 Z212 1)⟩,⟨(R u86 Z1110 86),Z4732,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u58 Z2969 58),(R Z6678 u44 44),(R u58 Z2969 58),(R u58 Z2969 58)⟩⟩,⟨⟨Z471,(R Z4042 u72 72),(R Z7600 u44 44),Z471⟩,⟨Z1370,(R Z4964 u87 87),Z1370,Z1370⟩,⟨Z2340,Z6126,Z2340,Z2340⟩,⟨Z3186,(R Z6851 u44 44),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z622 15),(R Z4350 u87 87),Z7746,(R u15 Z622 15)⟩,⟨(R u86 Z1535 86),Z5188,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2514 49),Z6258,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,Z7014,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R Z7190 u82 82),(R u1 Z43 1)⟩,⟨(R u15 Z767 15),Z4607,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1931,Z5649,Z1931,Z1931⟩,⟨Z2750,Z6554,Z2750,Z2750⟩⟩,⟨⟨Z260,Z3869,Z7344,Z260⟩,⟨Z1239,(R Z4760 u72 72),Z1239,Z1239⟩,⟨(R u58 (R u42 Z2146 42) 58),Z6018,(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨(R u63 Z3031 63),Z6721,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4102,Z7644,(R u15 Z518 15)⟩,⟨(R u32 Z1400 32),Z5024,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2357,(R Z6151 u44 44),Z2357,Z2357⟩,⟨Z3227,Z6890,Z3227,Z3227⟩⟩,⟨⟨Z669,(R Z4376 u90 90),Z7804,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5442 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),Z6318,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,(R Z7045 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3686,(R Z7227 u82 82),(R u1 Z102 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4640 u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1959,Z5810,Z1959,Z1959⟩,⟨(R Z2800 u120 120),(R Z6583 u44 44),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u15 Z317 15),Z3950,Z7412,(R u15 Z317 15)⟩,⟨(R Z1283 u90 90),(R (R Z4824 u72 72) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2237,Z6054,Z2237,Z2237⟩,⟨(R u58 Z3086 58),(R Z6758 u82 82),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨Z565,Z4142,Z7685,Z565⟩,⟨Z1455,(R Z5093 u87 87),Z1455,Z1455⟩,⟨Z2383,(R Z6188 u82 82),Z2383,Z2383⟩,⟨(R u127 Z3252 127),Z6921,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z707,(R (R Z4411 u90 90) u120 120),Z7849,Z707⟩,⟨(R Z1787 u36 36),(R Z5495 u87 87),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2594,Z6416,Z2594,Z2594⟩,⟨Z3467,Z7095,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,Z7125,(R u1 Z9 1)⟩,⟨(R u15 Z734 15),Z4464,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5554 u90 90),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6476 u44 44),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z176 100),Z3765,(R Z7254 u82 82),(R u100 Z176 100)⟩,⟨Z1023,Z4708,Z1023,Z1023⟩,⟨(R u104 Z2009 104),(R Z5935 u44 44),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2926 49),(R Z6655 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4014 u72 72),Z7574,(R u65 Z434 65)⟩,⟨(R u58 Z1308 58),Z4908,(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2314,Z6090,Z2314,Z2314⟩,⟨(R u127 Z3151 127),Z6831,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z607,(R (R Z4314 u87 87) u90 90),(R Z7725 u44 44),Z607⟩,⟨Z1500,Z5137,Z1500,Z1500⟩,⟨Z2454,(R Z6224 u82 82),Z2454,Z2454⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6989,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3601,(R Z7165 u44 44),(R u65 Z30 65)⟩,⟨(R u79 Z754 79),Z4508,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1899,(R (R Z5581 u90 90) u120 120),Z1899,Z1899⟩,⟨(R u49 Z2717 49),Z6526,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3827,(R (R Z7284 u44 44) u82 82),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4738 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2089 42),Z5992,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u58 (R u42 Z2979 42) 58),(R Z6683 u44 44),(R u58 (R u42 Z2979 42) 58),(R u58 (R u42 Z2979 42) 58)⟩⟩,⟨⟨Z480,Z4052,Z7609,Z480⟩,⟨Z1381,(R Z4970 u90 90),Z1381,Z1381⟩,⟨Z2344,Z6131,Z2344,Z2344⟩,⟨(R u58 Z3195 58),(R Z6869 u44 44),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4355 u87 87),Z7757,(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5419 u87 87) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z6272,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3335,(R Z7028 u44 44),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R (R Z7197 u44 44) u82 82),(R u65 Z63 65)⟩,⟨(R u79 Z791 79),(R Z4611 u120 120),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1941,Z5679,Z1941,Z1941⟩,⟨Z2764,Z6559,Z2764,Z2764⟩⟩,⟨⟨(R Z272 u22 22),Z3880,Z7359,(R Z272 u22 22)⟩,⟨Z1248,(R (R Z4801 u72 72) u87 87),Z1248,Z1248⟩,⟨Z2189,Z6024,Z2189,Z2189⟩,⟨(R u127 Z3045 127),Z6729,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4112 u120 120),Z7649,(R u15 Z530 15)⟩,⟨(R u32 Z1407 32),Z5028,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u42 Z2361 42),Z6158,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3233 63),(R Z6904 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z689,(R Z4388 u90 90),Z7812,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5451 u87 87) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),Z6336,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R Z7050 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R Z7232 u82 82),(R u65 Z117 65)⟩,⟨Z934,Z4676,Z934,Z934⟩,⟨(R u104 Z1963 104),(R Z5814 u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2815 63),Z6588,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z3963 u120 120),Z7424,(R (R Z349 u72 72) u87 87)⟩,⟨Z1289,(R Z4847 u72 72),Z1289,Z1289⟩,⟨(R u100 Z2273 100),Z6059,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3117,Z6781,Z3117,Z3117⟩⟩,⟨⟨(R Z587 u44 44),Z4155,(R Z7692 u44 44),(R Z587 u44 44)⟩,⟨Z1467,(R Z5100 u87 87),Z1467,Z1467⟩,⟨Z2390,(R Z6194 u82 82),Z2390,Z2390⟩,⟨(R u127 Z3256 127),Z6960,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z712,(R Z4417 u90 90),Z712,Z712⟩,⟨(R u100 Z1796 100),(R Z5505 u87 87),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2607 49),(R Z6432 u44 44),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3493,(R Z7102 u44 44),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,Z7133,(R u1 Z18 1)⟩,⟨(R u79 Z742 79),Z4480,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5558 u90 90),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u100 Z2681 100),Z6486,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3774,(R (R Z7260 u44 44) u82 82),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1046 u22 22),Z4716,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2016,Z5958,Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z6663,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4026 u72 72),Z7584,(R u65 Z446 65)⟩,⟨Z1349,(R Z4918 u120 120),Z1349,Z1349⟩,⟨Z2319,(R Z6104 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z6837,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z613,(R Z4320 u87 87),Z7733,Z613⟩,⟨Z1506,Z5161,Z1506,Z1506⟩,⟨(R (R Z2479 u40 40) u44 44),Z6244,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3296 127),(R Z6996 u44 44),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R Z7177 u82 82),Z35⟩,⟨(R u15 Z759 15),Z4589,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1918,(R (R Z5585 u90 90) u120 120),Z1918,Z1918⟩,⟨(R u113 Z2731 113),Z6538,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R Z7290 u82 82),(R u65 Z237 65)⟩,⟨Z1142,(R Z4746 u72 72),Z1142,Z1142⟩,⟨(R Z2131 u106 106),Z6000,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u58 Z2983 58),Z6695,(R u58 Z2983 58),(R u58 Z2983 58)⟩⟩,⟨⟨(R Z507 u106 106),Z4070,(R Z7625 u44 44),(R Z507 u106 106)⟩,⟨Z1389,(R (R Z4976 u90 90) u120 120),Z1389,Z1389⟩,⟨(R u42 Z2349 42),Z6136,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3211,(R Z6874 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z646 79),(R Z4362 u87 87),Z7763,(R u79 Z646 79)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R (R Z5426 u87 87) u90 90),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u113 Z2530 113),Z6288,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3353,Z7034,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R Z7216 u82 82),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4618,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1945 u40 40),Z5704,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2775 u22 22),Z6564,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u86 Z293 86),Z3885,Z7368,(R u86 Z293 86)⟩,⟨Z1259,(R (R Z4813 u72 72) u90 90),Z1259,Z1259⟩,⟨(R Z2214 u44 44),(R Z6034 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3056 127),Z6738,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4120,Z7663,(R u79 Z544 79)⟩,⟨(R u84 Z1428 84),(R Z5051 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u42 Z2365 42),Z6164,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u63 Z3241 63),(R Z6908 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,(R Z4400 u90 90),(R Z7834 u44 44),Z694⟩,⟨(R Z1735 u36 36),(R Z5477 u87 87),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2548 49),Z6402,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,Z7058,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,(R Z7236 u82 82),(R u65 Z128 65)⟩,⟨(R u84 Z951 84),(R Z4684 u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1967,Z5837,Z1967,Z1967⟩,⟨(R (R Z2855 u87 87) u120 120),Z6595,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3974 u72 72),Z7434,(R (R Z376 u24 24) u40 40)⟩,⟨Z1294,(R Z4872 u72 72),Z1294,Z1294⟩,⟨(R u100 Z2277 100),Z6064,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3121 u122 122),Z6808,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z591 u44 44),Z4168,Z7697,(R Z591 u44 44)⟩,⟨Z1478,(R Z5106 u90 90),Z1478,Z1478⟩,⟨(R Z2397 u106 106),(R Z6200 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3260 127),Z6969,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z717,Z4422,Z717,Z717⟩,⟨(R u100 Z1800 100),(R Z5509 u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2621 113),Z6450,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,Z7108,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,Z7148,(R u65 Z22 65)⟩,⟨(R u79 Z746 79),Z4492,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1873,(R Z5565 u90 90),Z1873,Z1873⟩,⟨(R u84 Z2688 84),Z6495,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u1 Z199 1),Z3800,(R (R Z7267 u44 44) u82 82),(R u1 Z199 1)⟩,⟨(R Z1075 u87 87),(R Z4724 u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u104 Z2058 104),(R Z5964 u82 82),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u113 Z2958 113),Z6668,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4034 u72 72),(R Z7592 u44 44),(R u65 Z452 65)⟩,⟨Z1356,(R Z4957 u87 87),Z1356,Z1356⟩,⟨Z2329,Z6112,Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z6844,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z617,(R Z4336 u87 87),Z7742,Z617⟩,⟨(R u32 Z1516 32),Z5166,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u104 Z2497 104),Z6252,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3319,(R Z7004 u44 44),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R Z7184 u82 82),(R u1 Z39 1)⟩,⟨(R u15 Z763 15),Z4602,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,Z5619,Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6547,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z3861,Z7330,Z247⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z4750 u72 72),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u42 Z2141 42),(R Z6011 u44 44),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3023 63),(R Z6714 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4088,(R Z7638 u44 44),(R (R Z511 u90 90) u106 106)⟩,⟨Z1394,Z4987,Z1394,Z1394⟩,⟨(R u42 Z2353 42),Z6146,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3223,(R Z6884 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z657 79),(R Z4370 u90 90),(R Z7782 u44 44),(R u79 Z657 79)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R (R Z5430 u87 87) u90 90),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u113 Z2535 113),Z6311,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,(R Z7041 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3672,(R (R Z7222 u44 44) u82 82),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4632,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1954 104),Z5795,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u86 Z2789 86),Z6578,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u15 Z305 15),Z3903,(R Z7389 u44 44),(R u15 Z305 15)⟩,⟨Z1274,(R (R Z4820 u72 72) u90 90),Z1274,Z1274⟩,⟨Z2229,Z6042,Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z6751 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4135 u90 90),(R Z7678 u44 44),(R u79 Z555 79)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5055 u120 120),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2376,(R Z6176 u82 82),Z2376,Z2376⟩,⟨(R u127 Z3248 127),(R Z6913 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z702,(R Z4406 u90 90),Z7840,Z702⟩,⟨(R Z1763 u106 106),(R Z5482 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2568 113),Z6408,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3458,Z7066,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7244 u82 82),Z141⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4692,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1977,Z5868,Z1977,Z1977⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6611 u44 44),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z406,(R Z3980 u72 72),(R Z7448 u44 44),Z406⟩,⟨(R u58 Z1298 58),(R Z4878 u72 72),(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨Z2287,Z6071,Z2287,Z2287⟩,⟨(R u63 Z3125 63),Z6816,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z599,Z4176,Z7708,Z599⟩,⟨Z1490,(R (R Z5112 u90 90) u120 120),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R Z6977 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z721,Z4440,Z721,Z721⟩,⟨(R u100 Z1846 100),(R Z5519 u90 90),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2633 113),Z6455,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3517,Z7114,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,Z7122,(R u1 Z6 1)⟩,⟨(R u15 Z728 15),(R Z4458 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1853 100),(R Z5530 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2647,Z6470,Z2647,Z2647⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3762,(R Z7251 u82 82),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4702,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2004 104),Z5883,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u58 (R u49 Z2917 49) 58),Z6623,(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4000 u72 72),Z7567,(R u1 Z423 1)⟩,⟨Z1305,(R Z4903 u72 72),Z1305,Z1305⟩,⟨Z2303,(R Z6084 u44 44),Z2303,Z2303⟩,⟨(R u63 Z3139 63),Z6827,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z604,Z4186,Z7720,Z604⟩,⟨Z1496,Z5129,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6219 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),Z6984,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,Z7161,(R u65 Z27 65)⟩,⟨(R u79 Z751 79),(R Z4502 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1894,(R (R Z5578 u90 90) u120 120),Z1894,Z1894⟩,⟨(R u49 Z2706 49),Z6512,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3817,(R Z7279 u82 82),(R u1 Z213 1)⟩,⟨(R u86 Z1112 86),(R Z4733 u72 72),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u42 Z2084 42),Z5982,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u58 (R u42 Z2971 42) 58),(R Z6679 u44 44),(R u58 (R u42 Z2971 42) 58),(R u58 (R u42 Z2971 42) 58)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4044 u72 72),Z7601,(R u42 Z472 42)⟩,⟨Z1371,(R Z4965 u87 87),Z1371,Z1371⟩,⟨Z2341,Z6127,Z2341,Z2341⟩,⟨(R u58 Z3188 58),Z6857,(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4352 u87 87),(R Z7754 u44 44),(R u15 Z630 15)⟩,⟨Z1536,Z5189,Z1536,Z1536⟩,⟨(R u49 Z2515 49),Z6260,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R Z7022 u44 44),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R Z7191 u82 82),(R u1 Z44 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4608,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1932,(R Z5650 u120 120),Z1932,Z1932⟩,⟨Z2753,Z6555,Z2753,Z2753⟩⟩,⟨⟨Z262,Z3874,(R Z7348 u44 44),Z262⟩,⟨Z1242,(R Z4764 u72 72),Z1242,Z1242⟩,⟨(R u58 (R u42 Z2153 42) 58),Z6019,(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,⟨(R u63 Z3035 63),Z6725,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4104,Z7646,(R u15 Z519 15)⟩,⟨(R u32 Z1401 32),Z5025,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2358,(R Z6152 u44 44),Z2358,Z2358⟩,⟨(R Z3228 u122 122),(R Z6896 u44 44),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z671,(R Z4385 u90 90),(R Z7808 u44 44),Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5445 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,Z6320,Z2541,Z2541⟩,⟨Z3395,(R Z7047 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R Z7228 u82 82),(R u1 Z104 1)⟩,⟨(R Z888 u20 20),Z4644,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1960,(R Z5811 u120 120),Z1960,Z1960⟩,⟨Z2806,(R Z6584 u44 44),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3954,Z7413,(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),(R (R Z4825 u72 72) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2238,Z6055,Z2238,Z2238⟩,⟨(R Z3096 u44 44),(R (R Z6759 u44 44) u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z567,Z4144,Z7688,Z567⟩,⟨Z1456,(R Z5094 u87 87),Z1456,Z1456⟩,⟨Z2384,(R Z6190 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3253 127),(R Z6927 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z708,(R (R Z4412 u90 90) u120 120),Z708,Z708⟩,⟨(R Z1788 u36 36),(R Z5502 u87 87),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2596 49),Z6418,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3488,Z7096,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3543,Z7126,(R u1 Z11 1)⟩,⟨(R u15 Z735 15),Z4466,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1858 100),(R Z5555 u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6478,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3767,(R Z7255 u82 82),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1037,(R Z4710 u120 120),Z1037,Z1037⟩,⟨(R u104 Z2010 104),Z5954,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2927 49),(R Z6656 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4016 u72 72),Z7576,(R u65 Z437 65)⟩,⟨Z1309,Z4912,Z1309,Z1309⟩,⟨Z2316,Z6094,Z2316,Z2316⟩,⟨(R u127 Z3152 127),Z6833,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z609,(R (R Z4315 u87 87) u90 90),Z7727,Z609⟩,⟨(R u32 Z1501 32),Z5157,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6226 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6990,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3602,Z7170,(R u65 Z31 65)⟩,⟨(R u79 Z755 79),Z4510,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1905,(R Z5582 u90 90),Z1905,Z1905⟩,⟨(R u49 Z2718 49),Z6534,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R (R Z7285 u44 44) u82 82),(R u65 Z227 65)⟩,⟨(R u86 Z1122 86),(R Z4739 u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2099,Z5994,Z2099,Z2099⟩,⟨(R u58 Z2980 58),(R Z6684 u44 44),(R u58 Z2980 58),(R u58 Z2980 58)⟩⟩,⟨⟨Z486,(R Z4062 u87 87),(R Z7618 u44 44),Z486⟩,⟨Z1382,(R Z4971 u90 90),Z1382,Z1382⟩,⟨Z2345,Z6132,Z2345,Z2345⟩,⟨(R u58 Z3196 58),Z6870,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4356 u87 87),(R Z7759 u44 44),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5422 u87 87) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6274 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3341,(R Z7029 u44 44),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R Z7198 u82 82),(R u65 Z65 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4612 u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1942,Z5698,Z1942,Z1942⟩,⟨Z2765,Z6560,Z2765,Z2765⟩⟩,⟨⟨(R u86 Z281 86),Z3881,Z7360,(R u86 Z281 86)⟩,⟨Z1254,(R (R Z4809 u72 72) u87 87),Z1254,Z1254⟩,⟨(R Z2210 u44 44),Z6030,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3049 127),(R Z6731 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4114,Z7650,(R u15 Z531 15)⟩,⟨Z1410,Z5034,Z1410,Z1410⟩,⟨Z2362,Z6160,Z2362,Z2362⟩,⟨(R u63 Z3234 63),(R Z6905 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z691,(R Z4390 u90 90),Z7813,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5452 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),Z6338,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,(R Z7051 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R (R Z7233 u44 44) u82 82),(R u65 Z118 65)⟩,⟨Z935,Z4678,Z935,Z935⟩,⟨(R u104 Z1964 104),(R Z5815 u120 120),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u63 Z2826 63),Z6590,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z354,Z3966,(R Z7429 u44 44),Z354⟩,⟨Z1290,(R Z4868 u72 72),Z1290,Z1290⟩,⟨Z2274,Z6060,Z2274,Z2274⟩,⟨(R Z3118 u122 122),Z6782,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z588 u44 44),Z4156,Z7693,(R Z588 u44 44)⟩,⟨(R Z1468 u31 31),(R Z5101 u87 87),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2394,(R Z6195 u82 82),Z2394,Z2394⟩,⟨(R u127 Z3257 127),Z6961,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z714,(R Z4418 u90 90),Z714,Z714⟩,⟨(R u100 Z1797 100),(R (R Z5506 u87 87) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2608 49),Z6434,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3495,Z7104,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,Z7134,(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4482,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5561 u90 90),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u84 Z2682 84),Z6487,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3793,(R Z7261 u82 82),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1048 u22 22),Z4718,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2019,Z5959,Z2019,Z2019⟩,⟨(R u113 Z2953 113),Z6664,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4028 u72 72),Z7585,(R u65 Z447 65)⟩,⟨Z1350,Z4919,Z1350,Z1350⟩,⟨Z2326,Z6106,Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z6840,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z614,(R Z4322 u87 87),Z7735,Z614⟩,⟨Z1510,(R Z5162 u120 120),Z1510,Z1510⟩,⟨(R u104 Z2491 104),Z6246,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6997,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R Z7178 u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z760 15),Z4590,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1919,(R Z5586 u90 90),Z1919,Z1919⟩,⟨(R u113 Z2732 113),Z6539,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,Z7296,(R u65 Z238 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z4747 u72 72),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2133 u106 106),Z6007,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u58 (R u42 Z2984 42) 58),Z6702,(R u58 (R u42 Z2984 42) 58),(R u58 (R u42 Z2984 42) 58)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4072,Z7627,(R (R Z508 u90 90) u106 106)⟩,⟨Z1390,(R Z4977 u90 90),Z1390,Z1390⟩,⟨Z2350,Z6138,Z2350,Z2350⟩,⟨Z3213,(R Z6875 u44 44),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z647 79),(R Z4364 u87 87),Z7764,(R u79 Z647 79)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R (R Z5427 u87 87) u90 90),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u113 Z2531 113),Z6298,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R Z7037 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3665,(R Z7217 u82 82),(R Z87 u82 82)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4620,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1951 104),(R Z5706 u120 120),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2776 u22 22),Z6570,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z295 u72 72),Z3886,Z7373,(R Z295 u72 72)⟩,⟨Z1260,(R (R Z4814 u72 72) u90 90),Z1260,Z1260⟩,⟨Z2217,(R Z6035 u82 82),Z2217,Z2217⟩,⟨(R u127 Z3057 127),Z6742,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4130 u87 87),Z7665,(R u79 Z545 79)⟩,⟨(R u84 Z1429 84),Z5052,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u42 Z2366 42),(R Z6170 u82 82),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3242 63),(R Z6909 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z695,(R Z4402 u90 90),(R Z7835 u44 44),Z695⟩,⟨(R u100 Z1750 100),(R (R Z5478 u87 87) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6404,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3452,Z7059,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3737,(R Z7238 u82 82),(R u65 Z129 65)⟩,⟨(R u84 Z952 84),Z4686,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1968,Z5859,Z1968,Z1968⟩,⟨Z2860,Z6596,Z2860,Z2860⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3975 u72 72),Z7436,(R (R Z377 u24 24) u40 40)⟩,⟨(R u58 Z1295 58),(R (R Z4873 u72 72) u120 120),(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨Z2278,Z6066,Z2278,Z2278⟩,⟨Z3122,Z6810,Z3122,Z3122⟩⟩,⟨⟨Z593,Z4170,(R Z7700 u44 44),Z593⟩,⟨Z1479,(R Z5107 u90 90),Z1479,Z1479⟩,⟨Z2398,(R Z6202 u82 82),Z2398,Z2398⟩,⟨(R u127 Z3261 127),Z6971,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z718,Z4424,Z718,Z718⟩,⟨Z1808,(R Z5512 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2622 113),Z6451,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,Z7110,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7149,(R u65 Z23 65)⟩,⟨(R u79 Z747 79),Z4494,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1874,(R Z5573 u90 90),Z1874,Z1874⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6498,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u1 Z200 1),Z3810,(R Z7268 u82 82),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4726 u120 120),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5966,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R Z2961 u122 122),(R Z6674 u44 44),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z459,(R Z4036 u72 72),Z7593,Z459⟩,⟨Z1361,(R Z4958 u87 87),Z1361,Z1361⟩,⟨Z2330,Z6118,Z2330,Z2330⟩,⟨Z3175,Z6845,Z3175,Z3175⟩⟩,⟨⟨Z618,(R Z4340 u87 87),(R Z7743 u44 44),Z618⟩,⟨Z1519,Z5170,Z1519,Z1519⟩,⟨(R u104 Z2498 104),Z6254,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3320,(R Z7011 u44 44),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R Z7185 u82 82),(R u1 Z40 1)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4604,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1924,(R Z5622 u120 120),Z1924,Z1924⟩,⟨(R u113 Z2743 113),Z6548,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z249,Z3864,Z7332,Z249⟩,⟨Z1235,(R (R Z4754 u72 72) u90 90),Z1235,Z1235⟩,⟨(R u58 (R u42 Z2142 42) 58),(R Z6012 u44 44),(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,⟨(R u63 Z3024 63),Z6718,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z512,Z4092,Z7639,Z512⟩,⟨(R u32 Z1395 32),(R Z4988 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u42 Z2354 42),Z6147,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R Z3224 u122 122),Z6885,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4371 u90 90),(R Z7788 u44 44),(R u79 Z658 79)⟩,⟨Z1659,(R Z5437 u87 87),Z1659,Z1659⟩,⟨(R u113 Z2536 113),Z6312,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,(R Z7042 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R Z7223 u82 82),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4634,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1955,Z5803,Z1955,Z1955⟩,⟨(R u86 Z2797 86),Z6579,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3918 u90 90),(R Z7390 u44 44),(R u15 Z308 15)⟩,⟨Z1277,(R (R Z4821 u72 72) u90 90),Z1277,Z1277⟩,⟨Z2230,Z6043,Z2230,Z2230⟩,⟨Z3068,(R Z6752 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),(R Z4136 u90 90),(R Z7679 u44 44),(R u79 Z556 79)⟩,⟨Z1447,Z5056,Z1447,Z1447⟩,⟨Z2377,(R Z6182 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3249 127),(R Z6914 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z703,(R Z4407 u90 90),(R Z7843 u44 44),Z703⟩,⟨Z1765,(R Z5484 u87 87),Z1765,Z1765⟩,⟨(R u113 Z2570 113),Z6410,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,Z7069,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z146,Z3758,(R Z7245 u82 82),Z146⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4694,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1990,(R Z5869 u120 120),Z1990,Z1990⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6612 u44 44),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3992 u72 72) u87 87),Z7449,(R u1 Z408 1)⟩,⟨Z1299,(R Z4892 u72 72),Z1299,Z1299⟩,⟨(R u100 Z2288 100),Z6079,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u63 Z3127 63),Z6818,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z600,(R Z4178 u120 120),Z7709,Z600⟩,⟨Z1491,(R Z5113 u90 90),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6214 u44 44) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),Z6978,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z722,Z4448,Z722,Z722⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5520 u90 90),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u113 Z2634 113),Z6456,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3519,Z7116,Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34742 ok34742)
