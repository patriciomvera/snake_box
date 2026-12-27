import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s19556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349911810076) (lf 57349) (lf 57349)) (node (lf 59926403964941) (lf 14967046232) (lf 59926403964941) (lf 59926403964941)) (lf 120410684874907) (lf 3342667)) (node (node (lf 13490069641) (lf 117661435084876) (lf 13490069641) (lf 13490069641)) (node (lf 8120623157) (lf 765688910251900940) (lf 8120623157) (lf 8120623157)) (lf 6912794663) (lf 810737552788455440)) (node (node (lf 1204243) (lf 864790088797028396) (lf 1204243) (lf 1204243)) (node (lf 118211393167559) (lf 11141021734) (lf 118211393167559) (lf 118211393167559)) (lf 13724918087124272316468) (lf 123158389325868)) (node (node (lf 10805813389) (lf 900822185693216826) (lf 10805813389) (lf 10805813389)) (node (lf 1728595) (lf 13556842570) (lf 1728595) (lf 1728595)) (lf 3293449) (lf 95667175669776))) (node (node (node (lf 1204363) (lf 105564793733166) (lf 1204363) (lf 1204363)) (node (lf 1433745) (lf 7748299118475156291592) (lf 1433745) (lf 1433745)) (lf 1843423) (lf 3473755)) (node (node (lf 7453250302387237781643) (lf 136354475212896) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953542837) (lf 945832895347048460) (lf 12953542837) (lf 12953542837)) (lf 1925227) (lf 548908)) (node (node (lf 10182981046450943836164) (lf 918844280247222316) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 48933166948361) (lf 972870985248866346) (lf 48933166948361) (lf 48933166948361)) (lf 2039929) (lf 900827140072210486)) (node (node (lf 1237135) (lf 8265069192104676802624) (lf 1237135) (lf 1237135)) (node (lf 64327135158341) (lf 972892976018292818) (lf 64327135158341) (lf 64327135158341)) (lf 3490077) (lf 8855139796094808195088))) (node (node (node (lf 565253) (lf 105565330604086) (lf 565253) (lf 565253)) (node (lf 102816485367955) (lf 7969876220142187741192) (lf 102816485367955) (lf 102816485367955)) (lf 942183) (lf 3211625)) (node (node (lf 7526974222789667537028) (lf 9150368772665060474908) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1564847) (lf 7748515297854340235284) (lf 1564847) (lf 1564847)) (lf 7584211051) (lf 14362632278)) (node (node (lf 14429642887) (lf 7600878309163263246382) (lf 14429642887) (lf 14429642887)) (node (lf 99740291233317385855918146) (lf 7453376426261984362564) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 8255266875) (lf 981890282822516800)) (node (node (lf 1466531) (lf 9150593976835685220424) (lf 1466531) (lf 1466531)) (lf 135804116164807) (lf 3391789) (lf 8855247882485865283600))) (node (node (node (lf 11208351879) (lf 12885590080) (lf 11208351879) (lf 11208351879)) (node (lf 7852171285) (lf 972852293551194120) (lf 7852171285) (lf 7852171285)) (lf 8929278100447367282850) (lf 3342709)) (node (node (lf 11745222791) (lf 9150449837458353291292) (lf 11745222791) (lf 11745222791)) (node (lf 97926681115941660810297348) (lf 945837293393559572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13577380161132323242088) (lf 981874339434151964)) (node (node (lf 15944730714125) (lf 7084387492795500675124) (lf 15944730714125) (lf 15944730714125)) (node (lf 59928551661581) (lf 107759388131396) (lf 59928551661581) (lf 59928551661581)) (lf 8658034753) (lf 1080977173353726030)) (node (node (lf 1368201) (lf 9932890132) (lf 1368201) (lf 1368201)) (lf 66526426865737) (lf 3440961) (lf 9150593946049359642640)))) (node (node (node (node (lf 155655) (lf 12885426220) (lf 155655) (lf 155655)) (node (lf 11142328850567594852390) (lf 884831) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 15101288605) (lf 3457359)) (node (node (lf 5033271307) (lf 136353133035596) (lf 5033271307) (lf 5033271307)) (node (lf 1405189058732671028) (lf 882782499758440460) (lf 1405189058732671028) (lf 1405189058732671028)) (lf 16577781927) (lf 918841536031588368)) (node (node (lf 10134659219) (lf 927841584031383596) (lf 10134659219) (lf 10134659219)) (node (lf 7896134315035445444742) (lf 801734199945347114) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 13724918087123332661300) (lf 927848737299611694)) (node (node (lf 1286293) (lf 9150566947541339553850) (lf 1286293) (lf 1286293)) (node (lf 102158438020456222141603906) (lf 111057923014730) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3326221) (lf 112159850332176))) (node (node (node (lf 1597587) (lf 123156980039726) (lf 1597587) (lf 1597587)) (node (lf 1974465) (lf 666607519426314248) (lf 1974465) (lf 1974465)) (lf 1843297) (lf 3375457)) (node (node (lf 42333143965709) (lf 900805692213264412) (lf 42333143965709) (lf 42333143965709)) (node (lf 1532061) (lf 76973062553612) (lf 1532061) (lf 1532061)) (lf 16040943819) (lf 13087703092)) (node (node (lf 99516339626117) (lf 1117004865827602476) (lf 99516339626117) (lf 99516339626117)) (node (lf 110514274869385) (lf 882803390747803698) (lf 110514274869385) (lf 110514274869385)) (lf 66528306077785) (lf 981891933365026870)) (node (node (lf 2214830097) (lf 9150548936441364922432) (lf 2214830097) (lf 2214830097)) (node (lf 48933972254741) (lf 7785513064) (lf 48933972254741) (lf 48933972254741)) (lf 3490079) (lf 864770297587662864))) (node (node (node (lf 10000375941) (lf 123157516910646) (lf 10000375941) (lf 10000375941)) (node (lf 8929061901273753084066) (lf 7969885227341442498568) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1925349) (lf 3244397)) (node (node (lf 918820095555379332) (lf 8043591149838238384156) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1597507) (lf 882786898610257940) (lf 1597507) (lf 1597507)) (lf 7449731119) (lf 16107724912)) (node (node (lf 3959660571) (lf 864786791604420654) (lf 3959660571) (lf 3959660571)) (node (lf 120410416455883) (lf 111063828348996) (lf 120410416455883) (lf 120410416455883)) (lf 1007735) (lf 927853686511222860)) (node (node (lf 160535408967684) (lf 1008919572671791182) (lf 160535408967684) (lf 160535408967684)) (lf 9076798002144061571222) (lf 3506479) (lf 7527136352371890192400))) (node (node (node (lf 13356032135) (lf 131954281152576) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 6272559594774731063308) (lf 1499191) (lf 1499191)) (lf 7047258181) (lf 3187075)) (node (node (lf 1187857) (lf 8265060165114212745244) (lf 1187857) (lf 1187857)) (node (lf 125907571875973) (lf 81371645968404) (lf 125907571875973) (lf 125907571875973)) (lf 1657395039200706664) (lf 1080953531236483100)) (node (node (lf 1279038238836817932) (lf 8043645206227906461748) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13758931085) (lf 909835983628353606) (lf 13758931085) (lf 13758931085)) (lf 3162371) (lf 981902379597906006)) (node (node (lf 58827026571307) (lf 11946156082) (lf 58827026571307) (lf 58827026571307)) (lf 136903762043081) (lf 3547567) (lf 98966515908636)))) (node (node (node (node (lf 1138821) (lf 688172) (lf 1138821) (lf 1138821)) (node (lf 11745452175) (lf 5460866824533992112136) (lf 11745452175) (lf 11745452175)) (lf 15101173917) (lf 3195219)) (node (node (lf 10403029131) (lf 16107044948) (lf 10403029131) (lf 10403029131)) (node (lf 32439015923739) (lf 891789699281633292) (lf 32439015923739) (lf 32439015923739)) (lf 66528037642341) (lf 963877532305375248)) (node (node (lf 12013723795) (lf 900825483422728236) (lf 12013723795) (lf 12013723795)) (node (lf 1646665) (lf 891806191687614506) (lf 1646665) (lf 1646665)) (lf 8121147479) (lf 1008913530592428078)) (node (node (lf 270351) (lf 7527172407557188288576) (lf 270351) (lf 270351)) (node (lf 120410953375891) (lf 14093746258) (lf 120410953375891) (lf 120410953375891)) (lf 3490065) (lf 131951059927056))) (node (node (node (lf 1409359877) (lf 102266661453876) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 93467615510536) (lf 1466419) (lf 1466419)) (lf 1585337444088922144) (lf 3490145)) (node (node (lf 81000834017446539126980612) (lf 1008892084880769052) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482909) (lf 7969741118750436147220) (lf 1482909) (lf 1482909)) (lf 62129722712109) (lf 13087752250)) (node (node (lf 98966046916740) (lf 123151745450028) (lf 98966046916740) (lf 98966046916740)) (node (lf 972888033719779464) (lf 7969903264829696196658) (lf 972888033719779464) (lf 972888033719779464)) (lf 113643749955258445950943320) (lf 927843788759089210)) (node (node (lf 6509830161) (lf 918844280784126024) (lf 6509830161) (lf 6509830161)) (lf 48934106587207) (lf 3227941) (lf 1116971880478507024))) (node (node (node (lf 1543577607) (lf 109963645616186) (lf 1543577607) (lf 1543577607)) (node (lf 1482805) (lf 909801898767892488) (lf 1482805) (lf 1482805)) (lf 1925351) (lf 3457393)) (node (node (lf 3154239499) (lf 7084387479601361141788) (lf 3154239499) (lf 3154239499)) (node (lf 680003) (lf 111060607123476) (lf 680003) (lf 680003)) (lf 16040943791) (lf 107212853051420)) (node (node (lf 10537361555) (lf 9150485876150976970798) (lf 10537361555) (lf 10537361555)) (node (lf 8043708269824413548682) (lf 13154189380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023663) (lf 1008918479804039244)) (node (node (lf 1324114369164197927) (lf 1008926169741606996) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 53332287348821) (lf 3211577) (lf 9150485859658302554128))) (node (node (node (lf 9740205138888510980100) (lf 13422461000) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7986405415) (lf 7969660049559096819724) (lf 7986405415) (lf 7986405415)) (lf 893029) (lf 3383707)) (node (node (lf 1224996691971768328) (lf 8265123215508996046876) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 8412634141899923931268) (lf 882796794214907942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7852679219) (lf 102265520603180)) (node (node (lf 10537361557) (lf 8855446060660679245876) (lf 10537361557) (lf 10537361557)) (node (lf 12322920488879339913230) (lf 13288439878) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 3285391) (lf 1008926176385433690)) (node (node (lf 10994736881380184383498) (lf 13154115652) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 136354006221000) (lf 3293509) (lf 109961632350236)))) (node (node (node (node (lf 1138823) (lf 16107044908) (lf 1138823) (lf 1138823)) (node (lf 96218744414351) (lf 630578721870413832) (lf 96218744414351) (lf 96218744414351)) (lf 794719) (lf 3408215)) (node (node (lf 13624270987) (lf 136353804124246) (lf 13624270987) (lf 13624270987)) (node (lf 12550824107) (lf 9396092940) (lf 12550824107) (lf 12550824107)) (lf 13282160193960349040712) (lf 1008913528579162128)) (node (node (lf 14161436819) (lf 981890277923356716) (lf 14161436819) (lf 14161436819)) (node (lf 57730333745223) (lf 118758665027626) (lf 57730333745223) (lf 57730333745223)) (lf 16712130743) (lf 864790095440904244)) (node (node (lf 1319063) (lf 8265060184905422045248) (lf 1319063) (lf 1319063)) (node (lf 1089990970752647314) (lf 14496464984) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3326229) (lf 7379400270195359711248))) (node (node (node (lf 106501) (lf 12080283700) (lf 106501) (lf 106501)) (node (lf 11289920813158069854226) (lf 801715507442368520) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 843877) (lf 3195235)) (node (node (lf 86321394720901) (lf 7084333436405832597532) (lf 86321394720901) (lf 86321394720901)) (node (lf 516143) (lf 765693307761541140) (lf 516143) (lf 516143)) (lf 13429734148749316948012) (lf 13691543628)) (node (node (lf 5838921751) (lf 1117015860944044076) (lf 5838921751) (lf 5838921751)) (node (lf 1663051) (lf 11946229810) (lf 1663051) (lf 1663051)) (lf 16712122584) (lf 1008908582051905594)) (node (node (lf 15101075617) (lf 1080973869248577608) (lf 15101075617) (lf 15101075617)) (lf 135804250415315) (lf 3162407) (lf 7379508356586416799760))) (node (node (node (lf 9597689991) (lf 131953878499386) (lf 9597689991) (lf 9597689991)) (node (lf 7852171315) (lf 9127690248) (lf 7852171315) (lf 7852171315)) (lf 1990891) (lf 3178869)) (node (node (lf 9731956871) (lf 7600923335263932383260) (lf 9731956871) (lf 9731956871)) (node (lf 1728707) (lf 9932996628) (lf 1728707) (lf 1728707)) (lf 8855513644349823500462) (lf 918841536836894748)) (node (node (lf 14698111115) (lf 8043708253324154880046) (lf 14698111115) (lf 14698111115)) (node (lf 1679437) (lf 945863681672626244) (lf 1679437) (lf 1679437)) (lf 1958079) (lf 981897981551394894)) (node (node (lf 11745419399) (lf 765688908842614796) (lf 11745419399) (lf 11745419399)) (lf 66526963769431) (lf 3506491) (lf 1008885487811330064))) (node (node (node (lf 9731907719) (lf 131954818023496) (lf 9731907719) (lf 9731907719)) (node (lf 1107989974220161190) (lf 6567806579146423091212) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1876164) (lf 13087408144)) (node (node (lf 9731940489) (lf 819750793317302316) (lf 9731940489) (lf 9731940489)) (node (lf 47834058006599) (lf 115459861659686) (lf 47834058006599) (lf 47834058006599)) (lf 16309182643) (lf 13086916652)) (node (node (lf 88521223348365) (lf 864793388674187322) (lf 88521223348365) (lf 88521223348365)) (node (lf 999912930287337614) (lf 108858899759174) (lf 999912930287337614) (lf 999912930287337614)) (lf 3482023) (lf 1117015865977405536)) (node (node (lf 1053944578863022218) (lf 14094426194) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 12765696389844703002650) (lf 3260743) (lf 117658213859356))))) (node (node (node (node (node (lf 155653) (lf 11677319212) (lf 155653) (lf 155653)) (node (lf 7315234829) (lf 1564776) (lf 7315234829) (lf 7315234829)) (lf 999919527894007962) (lf 3359055)) (node (node (lf 900799099506311300) (lf 119860458373196) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8120705079) (lf 97865930522636) (lf 8120705079) (lf 8120705079)) (lf 16040911047) (lf 878301992559493136)) (node (node (lf 3422724115) (lf 918833285130780716) (lf 3422724115) (lf 3422724115)) (node (lf 113812943986823) (lf 972868786762481702) (lf 113812943986823) (lf 113812943986823)) (lf 13724918087124272185396) (lf 131952334995500)) (node (node (lf 1319069) (lf 9150485882748046737466) (lf 1319069) (lf 1319069)) (node (lf 50033618231379) (lf 13556875338) (lf 50033618231379) (lf 50033618231379)) (lf 3326217) (lf 98965710602256))) (node (node (node (lf 1335435) (lf 109962840309806) (lf 1335435) (lf 1335435)) (node (lf 1974447) (lf 7969660047360073564168) (lf 1974447) (lf 1974447)) (lf 1827035) (lf 3490139)) (node (node (lf 1155085) (lf 136355548954736) (lf 1155085) (lf 1155085)) (node (lf 1581243) (lf 972854492306014220) (lf 1581243) (lf 1581243)) (lf 7315742795) (lf 1597484)) (node (node (lf 10182981059645083369476) (lf 1008916274136809516) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 57729259970569) (lf 93465736970282) (lf 57729259970569) (lf 57729259970569)) (lf 8121147509) (lf 918841538581725238)) (node (node (lf 1564823) (lf 9150512907644345892928) (lf 1564823) (lf 1564823)) (node (lf 46734814781461) (lf 118754504409176) (lf 46734814781461) (lf 46734814781461)) (lf 3522845) (lf 9150287701274697891856))) (node (node (node (lf 9463472261) (lf 109963377180726) (lf 9463472261) (lf 9463472261)) (node (lf 133603213615283) (lf 882780301003620360) (lf 133603213615283) (lf 133603213615283)) (lf 942187) (lf 3309929)) (node (node (lf 918813498284261508) (lf 6862999529118679597084) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1581121) (lf 7969876226739257507860) (lf 1581121) (lf 1581121)) (lf 7584211047) (lf 14362894422)) (node (node (lf 14429905047) (lf 7527109347266800336942) (lf 14429905047) (lf 14429905047)) (node (lf 99739700883462732043010058) (lf 108864805060676) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8255135803) (lf 1008911880586788928)) (node (node (lf 160532187676676) (lf 981896874993287244) (lf 160532187676676) (lf 160532187676676)) (lf 118211661586583) (lf 3457325) (lf 8264961079325340647440))) (node (node (node (lf 13355835527) (lf 117660629778496) (lf 13355835527) (lf 13355835527)) (node (lf 7852171285) (lf 972852294088065032) (lf 7852171285) (lf 7852171285)) (lf 1876069) (lf 3252619)) (node (node (lf 13892706439) (lf 7527172387765978988572) (lf 13892706439) (lf 13892706439)) (node (lf 97926681115943859833552900) (lf 972858890352525332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1657386792662171752) (lf 981891931620196380)) (node (node (lf 10477894764999764770828) (lf 8264979113515059462196) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13758980293) (lf 107759925002308) (lf 13758980293) (lf 13758980293)) (lf 8657969249) (lf 117660831105108)) (node (node (lf 1360008) (lf 12819152934) (lf 1360008) (lf 1360008)) (lf 66526963769417) (lf 3473729) (lf 9150666003643397701648)))) (node (node (node (node (lf 155659) (lf 13422362668) (lf 155659) (lf 155659)) (node (lf 11142328850567594852366) (lf 1564788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1794253) (lf 3490127)) (node (node (lf 2885902347) (lf 14362001492) (lf 2885902347) (lf 2885902347)) (node (lf 171531867439156) (lf 882782500563746828) (lf 171531867439156) (lf 171531867439156)) (lf 15503777959) (lf 927831143100301328)) (node (node (lf 10403094675) (lf 1008906378532012076) (lf 10403094675) (lf 10403094675)) (node (lf 8486430125394151096454) (lf 107763548586026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023543) (lf 107214061338670)) (node (node (lf 1286285) (lf 8855446063959214129210) (lf 1286285) (lf 1286285)) (node (lf 102158438002440724053245970) (lf 111058459885642) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3375377) (lf 9664364560))) (node (node (node (lf 7158066364012550996100) (lf 131953073193006) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1974417) (lf 91268592222216) (lf 1974417) (lf 1974417)) (lf 1585337444088922200) (lf 3408225)) (node (node (lf 42334217707533) (lf 927827290380140572) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953493661) (lf 76973599424524) (lf 12953493661) (lf 12953493661)) (lf 16040943787) (lf 12215148598)) (node (node (lf 810733704834072708) (lf 113255335444524) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 119310502125705) (lf 7453376416366379712562) (lf 119310502125705) (lf 119310502125705)) (lf 8121131113) (lf 1008913531129298998)) (node (node (lf 4362346525) (lf 9150566950839874437184) (lf 4362346525) (lf 4362346525)) (lf 64327403610133) (lf 3522847) (lf 900799095143497744))) (node (node (node (lf 13221601413) (lf 131953610063926) (lf 13221601413) (lf 13221601413)) (node (lf 8929043885775664726162) (lf 891787500258377736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1990885) (lf 3342701)) (node (node (lf 1171471) (lf 8264952078723155656732) (lf 1171471) (lf 1171471)) (node (lf 565315) (lf 108861583835156) (lf 565315) (lf 565315)) (lf 16175194347) (lf 16644333688)) (node (node (lf 6107144219) (lf 8265006131814288850990) (lf 6107144219) (lf 6107144219)) (node (lf 120410282221707) (lf 7748542345840383574084) (lf 120410282221707) (lf 120410282221707)) (lf 1007727) (lf 112163272949836)) (node (node (lf 1315106070263595012) (lf 1117005965339295822) (lf 1315106070263595012) (lf 1315106070263595012)) (lf 9076798002144061472918) (lf 3162419) (lf 864770298930003984))) (node (node (node (lf 1122313) (lf 136352327729216) (lf 1122313) (lf 1122313)) (node (lf 3691405351) (lf 7231790286609372577804) (lf 3691405351) (lf 3691405351)) (lf 860261) (lf 3219847)) (node (node (lf 1224988445433233416) (lf 1116978477548601372) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 125907840311429) (lf 97867675353126) (lf 125907840311429) (lf 125907840311429)) (lf 1974510) (lf 1080971123422527516)) (node (node (lf 1279039888305586188) (lf 8265006135112823734324) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 112713499443340) (lf 115462009143366) (lf 112713499443340) (lf 112713499443340)) (lf 3187075) (lf 1008923977362178134)) (node (node (lf 10994520702001000833034) (lf 945860937054306354) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 136904298930377) (lf 3178821) (lf 100066027552796)))) (node (node (node (node (lf 1204357) (lf 14362001452) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 7231754255613330292744) (lf 16040452267) (lf 16040452267)) (lf 1843357) (lf 3277139)) (node (node (lf 11476770955) (lf 16643981396) (lf 11476770955) (lf 11476770955)) (node (lf 67623924949035) (lf 111060070252556) (lf 67623924949035) (lf 67623924949035)) (lf 62129454227529) (lf 981874338628845584)) (node (node (lf 14161207443) (lf 918839882200645676) (lf 14161207443) (lf 14161207443)) (node (lf 48933166964805) (lf 891806191956049962) (lf 48933166964805) (lf 48933166964805)) (lf 8121147447) (lf 1080971124630487086)) (node (node (lf 221199) (lf 900825484228100160) (lf 221199) (lf 221199)) (node (lf 1089990970954113218) (lf 14093811794) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3522833) (lf 136349106503696))) (node (node (node (lf 73733) (lf 105565196386356) (lf 73733) (lf 73733)) (node (lf 63225878437907) (lf 7969759126551875895304) (lf 63225878437907) (lf 63225878437907)) (lf 12987084341976450662432) (lf 3514795)) (node (node (lf 81000834017453136196747268) (lf 1080949679992438812) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105565599989916) (lf 747678909788897300) (lf 105565599989916) (lf 105565599989916)) (lf 62129722466349) (lf 12886237248)) (node (node (lf 810733704834072708) (lf 1080983764853276716) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 110514207752328) (lf 909824988243640370) (lf 110514207752328) (lf 110514207752328)) (lf 16712122584) (lf 927848738104918074)) (node (node (lf 6510092321) (lf 963880277192114248) (lf 6510092321) (lf 6510092321)) (lf 103367511432038939215151126) (lf 3260709) (lf 6641611572038928285712))) (node (node (node (lf 2617319431) (lf 112162668904506) (lf 2617319431) (lf 2617319431)) (node (lf 434227) (lf 115457848393736) (lf 434227) (lf 434227)) (lf 1990887) (lf 3482023)) (node (node (lf 3154239495) (lf 8264979100320919928860) (lf 3154239495) (lf 3154239495)) (node (lf 1614019) (lf 115458653700116) (lf 1614019) (lf 1614019)) (lf 16040911055) (lf 810737553593761820)) (node (node (lf 10537361547) (lf 8043699246124900122670) (lf 10537361547) (lf 10537361547)) (node (lf 8634004080183119200394) (lf 13154222148) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023647) (lf 1080976073842098252)) (node (node (lf 1324114368627269638) (lf 9150666047623862812768) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 48934106603593) (lf 3277113) (lf 918813494458548240))) (node (node (node (lf 1188989884648439812) (lf 117661166649416) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 100617327796375) (lf 666609717912698892) (lf 100617327796375) (lf 100617327796375)) (lf 7852564549) (lf 3408255)) (node (node (lf 9731956877) (lf 8855419025868775440412) (lf 9731956877) (lf 9731956877)) (node (lf 1026930679425286276) (lf 108862791794726) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7718199347) (lf 105564055535660)) (node (node (lf 10537361549) (lf 8043618185729653817398) (lf 10537361549) (lf 10537361549)) (node (lf 131405532717255) (lf 13288505414) (lf 131405532717255) (lf 131405532717255)) (lf 3293443) (lf 1080983770423492698)) (node (node (lf 837765199679471754) (lf 13289119814) (lf 837765199679471754) (lf 837765199679471754)) (lf 1117015867454570696) (lf 3342661) (lf 112160655638556)))) (node (node (node (node (lf 1204359) (lf 16643981356) (lf 1204359) (lf 1204359)) (node (lf 131403384971407) (lf 7231790284410349322248) (lf 131403384971407) (lf 131403384971407)) (lf 778331) (lf 3424599)) (node (node (lf 11476885643) (lf 123159932829786) (lf 11476885643) (lf 11476885643)) (node (lf 12550824091) (lf 9396125708) (lf 12550824091) (lf 12550824091)) (lf 13282196222757368004680) (lf 1080953530431176720)) (node (node (lf 1220629) (lf 1008911876090232876) (lf 1220629) (lf 1220629)) (node (lf 48933166964745) (lf 11409358890) (lf 48933166964745) (lf 48933166964745)) (lf 16577880247) (lf 918833290969448500)) (node (node (lf 1319055) (lf 8855355995265201438784) (lf 1319055) (lf 1319055)) (node (lf 48933972369477) (lf 884840) (lf 48933972369477) (lf 48933972369477)) (lf 3375389) (lf 7600761199080276983824))) (node (node (node (lf 4630618117) (lf 123157382692916) (lf 4630618117) (lf 4630618117)) (node (lf 102816619602099) (lf 7305793433487435923464) (lf 102816619602099) (lf 102816619602099)) (lf 876645) (lf 3309923)) (node (node (lf 112709673787525) (lf 7379481341585722294300) (lf 112709673787525) (lf 112709673787525)) (node (lf 1581247) (lf 97866467393556) (lf 1581247) (lf 1581247)) (lf 13429720636300764741676) (lf 13691805772)) (node (node (lf 12282159251) (lf 7527082325669036064814) (lf 12282159251) (lf 12282159251)) (node (lf 50033081294923) (lf 11946262578) (lf 50033081294923) (lf 50033081294923)) (lf 2040024) (lf 1080966176089964602)) (node (node (lf 1008911880453062800) (lf 1117002666804412488) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 119311441748119) (lf 3211559) (lf 7527082309176361648144))) (node (node (node (lf 10134560903) (lf 109964048269376) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412501) (lf 9127755784) (lf 64324987412501) (lf 64324987412501)) (lf 1925315) (lf 3195253)) (node (node (lf 13892722831) (lf 864776895999770652) (lf 13892722831) (lf 13892722831)) (node (lf 1613893) (lf 9933062164) (lf 1613893) (lf 1613893)) (lf 1974385) (lf 927831143905607708)) (node (node (lf 14698373275) (lf 8855446057362144362542) (lf 14698373275) (lf 14698373275)) (node (lf 59928551710789) (lf 972885278631592004) (lf 59928551710789) (lf 59928551710789)) (lf 135255903944894) (lf 1008919577168183374)) (node (node (lf 12282290311) (lf 12818939916) (lf 12282290311) (lf 12282290311)) (lf 66526426882121) (lf 3350935) (lf 1116971880478834704))) (node (node (node (lf 13490004103) (lf 136352864600136) (lf 13490004103) (lf 13490004103)) (node (lf 1107989974220161174) (lf 93467883945996) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1892455) (lf 734172510832263184)) (node (node (lf 10805715085) (lf 837765192095219756) (lf 10805715085) (lf 10805715085)) (node (lf 98531217821735768226848834) (lf 118758396592166) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 135256239390898) (lf 119857706909740)) (node (node (lf 10805813397) (lf 8265006138411358617658) (lf 10805813397) (lf 10805813397)) (node (lf 1071978770998050958) (lf 108859436630086) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 3383707) (lf 1117024662070427760)) (node (node (lf 8633913991695749628042) (lf 14093639762) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 12765696389844702937114) (lf 3293511) (lf 119857237147676))))) (node (node (node (node (node (lf 548869) (lf 12080021548) (lf 548869) (lf 548869)) (node (lf 1351139264859291660) (lf 852063) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 15101288653) (lf 3408207)) (node (node (lf 1138699) (lf 123158993305676) (lf 1138699) (lf 1138699)) (node (lf 8120705077) (lf 107761535320076) (lf 8120705077) (lf 8120705077)) (lf 16040911015) (lf 837759150552727568)) (node (node (lf 5570207763) (lf 1008905279020367916) (lf 5570207763) (lf 5570207763)) (node (lf 118210990497927) (lf 91267250585638) (lf 118210990497927) (lf 118210990497927)) (lf 112434528969722038816768052) (lf 878301994572759086)) (node (node (lf 10537312397) (lf 8265060181606887161914) (lf 10537312397) (lf 10537312397)) (node (lf 47834460741651) (lf 13556940874) (lf 47834460741651) (lf 47834460741651)) (lf 3244301) (lf 105562780467216))) (node (node (node (lf 1597579) (lf 112161863598126) (lf 1597579) (lf 1597579)) (node (lf 16174669969) (lf 666607518621007880) (lf 16174669969) (lf 16174669969)) (lf 1827031) (lf 3539291)) (node (node (lf 42332338626571) (lf 837755296490553372) (lf 42332338626571) (lf 42332338626571)) (node (lf 12550840477) (lf 972854492574449676) (lf 12550840477) (lf 12550840477)) (lf 7315742763) (lf 11678277678)) (node (node (lf 83418980840616371454885892) (lf 112155823800364) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 57730333745161) (lf 93466273841194) (lf 57730333745161) (lf 57730333745161)) (lf 8121147497) (lf 927848737836482614)) (node (node (lf 8191210140627507527822) (lf 981890277923520576) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327135158293) (lf 118755041280088) (lf 64327135158293) (lf 64327135158293)) (lf 3359007) (lf 810727101253910544))) (node (node (node (lf 10000343173) (lf 112162400469046) (lf 10000343173) (lf 10000343173)) (node (lf 133603213631667) (lf 882780301540491272) (lf 133603213631667) (lf 133603213631667)) (lf 13060808272824844976194) (lf 3342697)) (node (node (lf 918820095555379338) (lf 7084360458003596869660) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1441222253865320480) (lf 882786897804951572) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 7584211023) (lf 14631329882)) (node (node (lf 963870385950048390) (lf 7600896323561772761134) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 99740291179273090748661770) (lf 7969885260326791331908) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1056891) (lf 1080969474624847936)) (node (node (lf 160535408967724) (lf 9150593979034708475980) (lf 160535408967724) (lf 160535408967724)) (lf 9076798002144061571270) (lf 3359023) (lf 8264979093723850162192))) (node (node (node (lf 11208417415) (lf 119859653066816) (lf 11208417415) (lf 11208417415)) (node (lf 12148170901) (lf 74774039298056) (lf 12148170901) (lf 12148170901)) (lf 7315726437) (lf 3424633)) (node (node (lf 13892968591) (lf 900805693018800156) (lf 13892968591) (lf 13892968591)) (node (lf 125907840344261) (lf 972858890620960788) (lf 125907840344261) (lf 125907840344261)) (lf 1657395039200723052) (lf 1008895937198424092)) (node (node (lf 1279039888305635348) (lf 8855274923874838855732) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 112713566560397) (lf 107759925035076) (lf 112713566560397) (lf 112713566560397)) (lf 8657969217) (lf 119859854393428)) (node (node (lf 1400875) (lf 12819185706) (lf 1400875) (lf 1400875)) (lf 123709622509769) (lf 3506497) (lf 10469343260)))) (node (node (node (node (lf 9518817189505810874372) (lf 13690830892) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 11142328850567594819598) (lf 950367) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1794205) (lf 3539279)) (node (node (lf 5033517067) (lf 14630469716) (lf 5033517067) (lf 5033517067)) (node (lf 171531867521076) (lf 108861046964236) (lf 171531867521076) (lf 171531867521076)) (lf 66528037642343) (lf 89619862028304)) (node (node (lf 12013707411) (lf 864793387331960876) (lf 12013707411) (lf 12013707411)) (node (lf 8486466154191170060422) (lf 7969876238833885413418) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8121147507) (lf 963877534318641198)) (node (node (lf 270363) (lf 9150593969139103825978) (lf 270363) (lf 270363)) (node (lf 102158438020455122562727954) (lf 118761349382226) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3408145) (lf 119856431841296))) (node (node (node (lf 1089541) (lf 136351119769646) (lf 1089541) (lf 1089541)) (node (lf 16174817425) (lf 747672311913824264) (lf 16174817425) (lf 16174817425)) (lf 1585320401457315872) (lf 3440993)) (node (node (lf 42334217805837) (lf 963856087935975452) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581237) (lf 7231871355800711905300) (lf 1581237) (lf 1581237)) (lf 15772246187) (lf 13087719478)) (node (node (lf 85771907383428) (lf 1117005965339246636) (lf 85771907383428) (lf 85771907383428)) (node (lf 119310502109321) (lf 108863597101106) (lf 119310502109321) (lf 119310502109321)) (lf 8121131097) (lf 1080971125167358006)) (node (node (lf 6509830173) (lf 8855446067257749012544) (lf 6509830173) (lf 6509830173)) (lf 64327135043605) (lf 3178789) (lf 79170474704912))) (node (node (node (lf 13221666949) (lf 136351656640566) (lf 13221666949) (lf 13221666949)) (node (lf 8929061900174174208146) (lf 111059801817096) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1876163) (lf 3285391)) (node (node (lf 3154255887) (lf 8855247889082935050268) (lf 3154255887) (lf 3154255887)) (node (lf 581699) (lf 891794097059708948) (lf 581699) (lf 581699)) (lf 16175194319) (lf 16644595832)) (node (node (lf 3959644179) (lf 9150449847353957941294) (lf 3959644179) (lf 3959644179)) (node (lf 129207314800843) (lf 115461874925636) (lf 129207314800843) (lf 129207314800843)) (lf 974959) (lf 963882483530252364)) (node (node (lf 1368103) (lf 8855446074954330406990) (lf 1368103) (lf 1368103)) (lf 9076798001593970114710) (lf 3195187) (lf 9150449830861283524624))) (node (node (node (lf 40133315338247) (lf 112163608428616) (lf 40133315338247) (lf 40133315338247)) (node (lf 3691405335) (lf 81373255860236) (lf 3691405335) (lf 3691405335)) (lf 7852630117) (lf 3416479)) (node (node (lf 1224996691971784716) (lf 8265105201110486532124) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1026932878649893058) (lf 107763280150566) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1990771) (lf 98966985670700)) (node (node (lf 86322065875085) (lf 8265060178308352278580) (lf 86322065875085) (lf 86322065875085)) (node (lf 1695823) (lf 118760544075846) (lf 1695823) (lf 1695823)) (lf 3195139) (lf 1080981571400237142)) (node (node (lf 10994736881380318609451) (lf 13153894463) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 123159866687688) (lf 3195205) (lf 102265050841116)))) (node (node (node (node (lf 1335429) (lf 14630469676) (lf 1335429) (lf 1335429)) (node (lf 11745419407) (lf 76974940848136) (lf 11745419407) (lf 11745419407)) (lf 1679517) (lf 3293523)) (node (node (lf 13624254603) (lf 123159664394326) (lf 13624254603) (lf 13624254603)) (node (lf 11585104751532957909018) (lf 115458116829196) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 66528037642313) (lf 981891930814890000)) (node (node (lf 12013756563) (lf 105558753935404) (lf 12013756563) (lf 12013756563)) (node (lf 57729259987013) (lf 7969903260431649685546) (lf 57729259987013) (lf 57729259987013)) (lf 7986667575) (lf 819754099167117364)) (node (node (lf 86441664369572614215221262) (lf 8265042170506912530496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981902380672499858) (lf 14496366680) (lf 981902380672499858) (lf 981902380672499858)) (lf 3277077) (lf 6641530507245635469328))) (node (node (node (lf 4630585349) (lf 109963242962996) (lf 4630585349) (lf 4630585349)) (node (lf 11289668611578937106450) (lf 765686710423339016) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 15101272225) (lf 3539297)) (node (node (lf 86321394720907) (lf 1116978477548273692) (lf 86321394720907) (lf 86321394720907)) (node (lf 532543) (lf 7231889370199221420052) (lf 532543) (lf 532543)) (lf 13429734148749317144620) (lf 13087801408)) (node (node (lf 98966516703364) (lf 1117012562409111596) (lf 98966516703364) (lf 98966516703364)) (node (lf 118760746303624) (lf 115460666966066) (lf 118760746303624) (lf 118760746303624)) (lf 2040054) (lf 107214866645050)) (node (node (lf 10805813393) (lf 981894675970031688) (lf 10805813393) (lf 10805813393)) (lf 103367511432038939215052822) (lf 3309861) (lf 6862999522521609830416))) (node (node (node (lf 4764803079) (lf 12482936890) (lf 4764803079) (lf 4764803079)) (node (lf 7852171315) (lf 118756383326216) (lf 7852171315) (lf 7852171315)) (lf 1892547) (lf 3506545)) (node (node (lf 5301985295) (lf 8855274910680699322396) (lf 5301985295) (lf 5301985295)) (node (lf 1630403) (lf 118757188632596) (lf 1630403) (lf 1630403)) (lf 16040911023) (lf 837759151358033948)) (node (node (lf 12550627475) (lf 8265060175009817395246) (lf 12550627475) (lf 12550627475)) (node (lf 8634058123378647646346) (lf 13154287684) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023615) (lf 113262784577614)) (node (node (lf 1324114369164140550) (lf 12818907144) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 66526426882133) (lf 3359035) (lf 8265060158517142978576))) (node (node (node (lf 1188989885118226438) (lf 119860189937736) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 135801968320663) (lf 666609718449569804) (lf 135801968320663) (lf 135801968320663)) (lf 958565) (lf 3506559)) (node (node (lf 9731956873) (lf 9150593952646429409308) (lf 9731956873) (lf 9731956873)) (node (lf 1026932878448541828) (lf 891803992932794406) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16577880275) (lf 112161125400620)) (node (node (lf 10537361549) (lf 8264979114614571089974) (lf 10537361549) (lf 10537361549)) (node (lf 131405532684431) (lf 972886378143219782) (lf 131405532684431) (lf 131405532684431)) (lf 3318163) (lf 1080987066810892384)) (node (node (lf 1053944579064422562) (lf 13288333382) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 136354476007624) (lf 3162439) (lf 113260167282716)))) (node (node (node (node (lf 1335431) (lf 98967723868206) (lf 1335431) (lf 1335431)) (node (lf 8781505959233624260750) (lf 7305577260705321746440) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 778327) (lf 3359067)) (node (node (lf 13624369291) (lf 131956025983066) (lf 13624369291) (lf 13624369291)) (node (lf 12550758555) (lf 9396191244) (lf 12550758555) (lf 12550758555)) (lf 13282196226605860044872) (lf 13087506460)) (node (node (lf 46732801187861) (lf 1080969471201902636) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729259986953) (lf 11409391658) (lf 57729259986953) (lf 57729259986953)) (lf 16577781943) (lf 981883685752750132)) (node (node (lf 1564833) (lf 9150503900445091135552) (lf 1564833) (lf 1564833)) (node (lf 64327403610195) (lf 950376) (lf 64327403610195) (lf 64327403610195)) (lf 3391773) (lf 702640712344371216))) (node (node (node (lf 172037) (lf 131953475846196) (lf 172037) (lf 172037)) (node (lf 100617462112403) (lf 107761266884616) (lf 100617462112403) (lf 100617462112403)) (lf 942181) (lf 3342691)) (node (node (lf 112710479126669) (lf 8264925057125391384604) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564859) (lf 7305793440084505690132) (lf 1564859) (lf 1564859)) (lf 13429734148748914294828) (lf 13826023502)) (node (node (lf 14429642899) (lf 8264952088618760306734) (lf 14429642899) (lf 14429642899)) (node (lf 58829979639883) (lf 11946328114) (lf 58829979639883) (lf 58829979639883)) (lf 8255332443) (lf 918839888039215168)) (node (node (lf 1368227) (lf 8265105225299742343240) (lf 1368227) (lf 1368227)) (lf 135804250415303) (lf 3162411) (lf 8043591143241168617488))) (node (node (node (lf 11208302727) (lf 112163071557696) (lf 11208302727) (lf 11208302727)) (node (lf 434197) (lf 945830696323792904) (lf 434197) (lf 434197)) (lf 1925283) (lf 3277173)) (node (node (lf 11745222795) (lf 8265006121918684200988) (lf 11745222795) (lf 11745222795)) (node (lf 46734412161093) (lf 7969939277134040809492) (lf 46734412161093) (lf 46734412161093)) (lf 62129856946281) (lf 927848736091652124)) (node (node (lf 8043618171440365453450) (lf 9150666020136072118318) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 42336231399437) (lf 972885278900027460) (lf 42336231399437) (lf 42336231399437)) (lf 8658034801) (lf 1008919579315667022)) (node (node (lf 15503646887) (lf 9396019212) (lf 15503646887) (lf 15503646887)) (lf 53332287332425) (lf 3375425) (lf 8265105194513416765456))) (node (node (node (lf 9731907717) (lf 113263388508236) (lf 9731907717) (lf 9731907717)) (node (lf 1107989974220062870) (lf 7969759128750899150860) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7047274567) (lf 89619861700624)) (node (node (lf 10805715081) (lf 927837185984806956) (lf 10805715081) (lf 10805715081)) (node (lf 98531217785703672605851654) (lf 11140923430) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66528306159701) (lf 119859854393388)) (node (node (lf 10805813397) (lf 8855301948771138011194) (lf 10805813397) (lf 10805813397)) (node (lf 1071978770998018190) (lf 115462277578826) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 3178761) (lf 85771570872336)) (node (node (lf 3020251149) (lf 14497079384) (lf 3020251149) (lf 3020251149)) (lf 14698569931) (lf 3342663) (lf 123155772080156))))) (node (node (node (node (node (lf 90119) (lf 12214255660) (lf 90119) (lf 90119)) (node (lf 1433647) (lf 1564780) (lf 1433647) (lf 1433647)) (lf 1843419) (lf 3440975)) (node (node (lf 2885787659) (lf 131955086458956) (lf 2885787659) (lf 2885787659)) (node (lf 171528109342772) (lf 7748515293456293724172) (lf 171528109342772) (lf 171528109342772)) (lf 16577781959) (lf 864780748316999696)) (node (node (lf 5570453523) (lf 864791188308672556) (lf 5570453523) (lf 5570453523)) (node (lf 8486466157489772093634) (lf 97867943788586) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 13724904574675183108148) (lf 918841538044854318)) (node (node (lf 10537312397) (lf 1116994970223018042) (lf 10537312397) (lf 10537312397)) (node (lf 63227757748243) (lf 972888577971781706) (lf 63227757748243) (lf 63227757748243)) (lf 3293453) (lf 109960827043856))) (node (node (node (lf 1335443) (lf 11677630510) (lf 1335443) (lf 1335443)) (node (lf 1581201) (lf 666607518889443336) (lf 1581201) (lf 1581201)) (lf 1827023) (lf 3318163)) (node (node (lf 24740957921293) (lf 864776894657429532) (lf 24740957921293) (lf 24740957921293)) (node (lf 1532085) (lf 972854493111320588) (lf 1532085) (lf 1532085)) (lf 7181262891) (lf 13087653934)) (node (node (lf 99516339626131) (lf 1008918473160097836) (lf 99516339626131) (lf 99516339626131)) (node (lf 119310502125765) (lf 107764085456946) (lf 119310502125765) (lf 119310502125765)) (lf 8658034805) (lf 107214598209590)) (node (node (lf 1318945) (lf 1116998268757901376) (lf 1318945) (lf 1318945)) (node (lf 64327403610181) (lf 118755041312856) (lf 64327403610181) (lf 64327403610181)) (lf 3473695) (lf 819734300642869264))) (node (node (node (lf 13221568645) (lf 12214501430) (lf 13221568645) (lf 13221568645)) (node (lf 6863008549520194945170) (lf 108860778528776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1892581) (lf 3178861)) (node (node (lf 918820095354028164) (lf 7379508363183486566428) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1581217) (lf 882786898073387028) (lf 1581217) (lf 1581217)) (lf 7584210991) (lf 15033983072)) (node (node (lf 1269787) (lf 8043618181331607306286) (lf 1269787) (lf 1269787)) (node (lf 99740291233316286277107722) (lf 891820485607211076) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 1056879) (lf 963880284506996808)) (node (node (lf 160535408902148) (lf 963883575726997582) (lf 160535408902148) (lf 160535408902148)) (lf 8191327264458147414166) (lf 3408175) (lf 9150422809263519252496))) (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (node (lf 12148162708) (lf 74774576168968) (lf 12148162708) (lf 12148162708)) (lf 7852597349) (lf 3449251)) (node (node (lf 7600842263877932630150) (lf 918820091528314908) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 112713432342661) (lf 972858891157831700) (lf 112713432342661) (lf 112713432342661)) (lf 1657395039200723048) (lf 1008913529384468508)) (node (node (lf 1279039888305635340) (lf 7896071253637961613364) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13758980237) (lf 111063962566726) (lf 13758980237) (lf 13758980237)) (lf 8657838145) (lf 131954482479188)) (node (node (lf 32438747504683) (lf 11409285162) (lf 32438747504683) (lf 32438747504683)) (lf 136904298930391) (lf 3522881) (lf 95667980976156)))) (node (node (node (node (lf 1106053) (lf 13825065004) (lf 1106053) (lf 1106053)) (node (lf 11745452199) (lf 115461539659858) (lf 11745452199) (lf 11745452199)) (lf 1843405) (lf 3162451)) (node (node (lf 9597722763) (lf 15033172052) (lf 9597722763) (lf 9597722763)) (node (lf 1531963) (lf 891789699013197836) (lf 1531963) (lf 1531963)) (lf 62129454243913) (lf 107212048072720)) (node (node (lf 14161191059) (lf 1080966172666970156) (lf 14161191059) (lf 14161191059)) (node (lf 8486466157489704943750) (lf 108863060230186) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8121147495) (lf 981891932828155950)) (node (node (lf 270359) (lf 9150666026733141884986) (lf 270359) (lf 270359)) (node (lf 102158438020456222074355730) (lf 14093713490) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3457297) (lf 123154966773776))) (node (node (node (lf 872488965) (lf 100067638165556) (lf 872488965) (lf 872488965)) (node (lf 131954281660560) (lf 747672312182259720) (lf 131954281660560) (lf 131954281660560)) (lf 12987084341976450662432) (lf 3473761)) (node (node (lf 80999653353768227677749252) (lf 981870486713892892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1581213) (lf 91269397528596) (lf 1581213) (lf 1581213)) (lf 62129722712141) (lf 12483584058)) (node (node (lf 98966516703378) (lf 119852807913516) (lf 98966516703378) (lf 98966516703378)) (node (lf 118760746303684) (lf 111062620389426) (lf 118760746303684) (lf 118760746303684)) (lf 8121032793) (lf 864793393975787578)) (node (node (lf 4362346513) (lf 9150666030031676768320) (lf 4362346513) (lf 4362346513)) (lf 1761367) (lf 3195173) (lf 1008885487811002384))) (node (node (node (lf 1105927) (lf 105565599039546) (lf 1105927) (lf 1105927)) (node (lf 8929061901273685835922) (lf 7969903241739952013320) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1876131) (lf 3375473)) (node (node (lf 5301739535) (lf 8264961085922410414108) (lf 5301739535) (lf 5301739535)) (node (lf 614467) (lf 891794097328144404) (lf 614467) (lf 614467)) (lf 16040943823) (lf 89620667007004)) (node (node (lf 6107389979) (lf 900815588623450158) (lf 6107389979) (lf 6107389979)) (node (lf 129206509461643) (lf 118760409858116) (lf 129206509461643) (lf 129206509461643)) (lf 115457138689183988937637950) (lf 981896882039767116)) (node (node (lf 56628540137479) (lf 1008923970718318676) (lf 56628540137479) (lf 56628540137479)) (lf 1777753) (lf 3178809) (lf 7527172381168909221904))) (node (node (node (lf 1188959098322862084) (lf 113263120072776) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3691307031) (lf 7748299120674179547148) (lf 3691307031) (lf 3691307031)) (lf 7315693637) (lf 3359103)) (node (node (lf 1224996691971784712) (lf 8855401011470265925660) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 918844288368394372) (lf 7969876236634862157862) (lf 918844288368394372) (lf 918844288368394372)) (lf 7852679251) (lf 98960543219756)) (node (node (lf 10537361557) (lf 8855355988668131672116) (lf 10537361557) (lf 10537361557)) (node (lf 12322920488879339945998) (lf 13288407110) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3219847) (lf 1008926174237950042)) (node (node (lf 10994736874783114616842) (lf 13154902084) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 136354476007638) (lf 3260741) (lf 105563585773596)))) (node (node (node (node (lf 1597573) (lf 15033172012) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 630578721601978376) (lf 16040452263) (lf 16040452263)) (lf 123159933714588) (lf 3342675)) (node (node (lf 11476787339) (lf 131955757547606) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751532957843482) (lf 118756651761676) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 13282196226605860044900) (lf 1008895936393117712)) (node (node (lf 14161240211) (lf 963875879145439276) (lf 14161240211) (lf 14161240211)) (node (lf 40136939708425) (lf 115460130095146) (lf 40136939708425) (lf 40136939708425)) (lf 16712130775) (lf 837768497676632116)) (node (node (lf 1319067) (lf 8855337980866691924032) (lf 1319067) (lf 1319067)) (node (lf 1089988771729391762) (lf 14496399448) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3293461) (lf 7084252365015470014480))) (node (node (node (lf 1409392645) (lf 112162266251316) (lf 1409392645) (lf 1409392645)) (node (lf 11289920815357227335731) (lf 97865662087176) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 123709958062240) (lf 3162467)) (node (node (lf 112709673787531) (lf 6641611578635998052380) (lf 112709673787531) (lf 112709673787531)) (node (lf 516155) (lf 93468420816916) (lf 516155) (lf 516155)) (lf 110016382146554406048989228) (lf 13423370312)) (node (node (lf 1237015) (lf 1080987063388209196) (lf 1237015) (lf 1237015)) (node (lf 118760746287240) (lf 118759201898546) (lf 118760746287240) (lf 118760746287240)) (lf 16712122584) (lf 981891933633462330)) (node (node (lf 15100813457) (lf 1008916274136907848) (lf 15100813457) (lf 15100813457)) (lf 119311441748167) (lf 3326245) (lf 7084360451406527102992))) (node (node (node (lf 4765048839) (lf 123157785346106) (lf 4765048839) (lf 4765048839)) (node (lf 3557187605) (lf 9127657480) (lf 3557187605) (lf 3557187605)) (lf 1892515) (lf 3539313)) (node (node (lf 9731956875) (lf 7379562406379015110684) (lf 9731956875) (lf 9731956875)) (node (lf 1663171) (lf 9932963860) (lf 1663171) (lf 1663171)) (lf 16040714415) (lf 864780749122306076)) (node (node (lf 14698111123) (lf 7896134300734210031662) (lf 14698111123) (lf 14698111123)) (node (lf 8634058124478159274122) (lf 7969939303522319876164) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1958111) (lf 963883583041880142)) (node (node (lf 12282355879) (lf 9127583752) (lf 12282355879) (lf 12282355879)) (lf 53332287348809) (lf 3391803) (lf 9150503874056812068880))) (node (node (node (lf 1188989885118226436) (lf 123158724870216) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 855784546461073558) (lf 91268860657676) (lf 855784546461073558) (lf 855784546461073558)) (lf 827461) (lf 10939924496)) (node (node (lf 88520417976457) (lf 9150666010240467468316) (lf 88520417976457) (lf 88520417976457)) (node (lf 1630279) (lf 891803993469665318) (lf 1630279) (lf 1630279)) (lf 16577880243) (lf 113260637044780)) (node (node (lf 1286299) (lf 8265060179407863906358) (lf 1286299) (lf 1286299)) (node (lf 1071978770998051014) (lf 972886378411655238) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3326211) (lf 1080987068958376032)) (node (node (lf 1053937981793255562) (lf 13556768842) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1794139) (lf 3211591) (lf 10469670940)))) (node (node (node (node (lf 1597575) (lf 100067235512366) (lf 1597575) (lf 1597575)) (node (lf 1581231) (lf 81372987424776) (lf 1581231) (lf 1581231)) (lf 778319) (lf 3391835)) (node (node (lf 13624500363) (lf 131956428636256) (lf 13624500363) (lf 13624500363)) (node (lf 855786745484361882) (lf 7969939272735994298380) (lf 855786745484361882) (lf 855786745484361882)) (lf 13282196226605860028488) (lf 1335340)) (node (node (lf 10182836931262867980292) (lf 1116998268757737516) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 57730333745221) (lf 11409457194) (lf 57730333745221) (lf 57730333745221)) (lf 16577650871) (lf 1080962877555081268)) (node (node (lf 1269903) (lf 927847081992372288) (lf 1269903) (lf 1269903)) (node (lf 48933972369429) (lf 950380) (lf 48933972369429) (lf 48933972369429)) (lf 3473693) (lf 8264843985735028801552))) (node (node (node (lf 4630683653) (lf 136351522422836) (lf 4630683653) (lf 4630683653)) (node (lf 133602945179827) (lf 7748515291257270468616) (lf 133602945179827) (lf 133602945179827)) (lf 876647) (lf 3178857)) (node (node (lf 702640716170477700) (lf 8855220867485170778140) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1564855) (lf 107762072190996) (lf 1564855) (lf 1564855)) (lf 1957999) (lf 1597524)) (node (node (lf 12282159239) (lf 8855247898978539700270) (lf 12282159239) (lf 12282159239)) (node (lf 50033081278475) (lf 97864320352306) (lf 50033081278475) (lf 50033081278475)) (lf 8255332411) (lf 927847087293972544)) (node (node (lf 1400995) (lf 9150548940839411433544) (lf 1400995) (lf 1400995)) (lf 119311441649815) (lf 3375405) (lf 8264952072126085890064))) (node (node (node (lf 13355786375) (lf 113262583201856) (lf 13355786375) (lf 13355786375)) (node (lf 958517) (lf 972852293282758664) (lf 958517) (lf 958517)) (lf 1990851) (lf 3309941)) (node (node (lf 13892706443) (lf 8855301932278463594524) (lf 13892706443) (lf 13892706443)) (node (lf 97926681079912863791333380) (lf 945837292588253204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 70926084186217) (lf 107212853379100)) (node (node (lf 1286173) (lf 7084369478396991160372) (lf 1286173) (lf 1286173)) (node (lf 59928551710733) (lf 972885279436898372) (lf 59928551710733) (lf 59928551710733)) (lf 8658034785) (lf 1080977171206242382)) (node (node (lf 8486322024707295297670) (lf 12819005460) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 66526963769429) (lf 3408193) (lf 8265123208911926280208))) (node (node (node (lf 13490004101) (lf 13690896460) (lf 13490004101) (lf 13490004101)) (node (lf 4362526773) (lf 765688909446594572) (lf 4362526773) (lf 4362526773)) (lf 7047274535) (lf 107212047745040)) (node (node (lf 720655664502898824) (lf 981880382318559276) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 98531217821732469624815622) (lf 11140956198) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13724918087124272316500) (lf 123156241842220)) (node (node (lf 10805813389) (lf 9150449853951027707962) (lf 10805813389) (lf 10805813389)) (node (lf 8781650092016033906830) (lf 118760812511306) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3211529) (lf 9664036880)) (node (node (lf 7315234859) (lf 14496292952) (lf 7315234859) (lf 7315234859)) (lf 14698569883) (lf 3162443) (lf 131951865233436))))))
set_option maxRecDepth 524288 in
private def p19556 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a42c941958c6606522d0c6330b41182e319860a8bb718cc31145918c661642006c5db001916de2ed85b68b13176c2c445838bb6160a2b9c6270ae5161e31385868c2b189c30a464d8ca61942304c6530c11170e32985c28c37199c30d461f8cda187a2ebc66d0bad170633685c08c7319c431c461d8ce21872301c6710c05175633885d48c7b193432e45d38c9a174a2c2c6630b09174633585d08c6f19a431b45698cd215a2307c6690c1d153e339854e8c7719d42a746398cde153a222c639088918de31b84448b5718f422245a98c7611120cac5a90329169e2d381948aef16ac0ca400d8aee00322b9c573001915b62b6800c8ad315a40064c43809a17d214ac2b705290a5e15b829687f3106c1fc43b3883a0eca1dac41d07690dc620f837086870b3c1a14347859e0d1a1a0c2cf06810e36168838c88571064215442d883210b2217c1b3085d0bce16982f297c70b4c5f14c1b85b2310a605c1b11855301616b8c1a98030b5c6054be785962f9a5fbc47117ed2fa615b8c0497cb0b346004bdf80962f9209ac2d302690876160821c86ff109c1bf41f3837e07ca0fbc1bf03ed07d60df81f485db0b4c176435785ae0d5a1a8c2d706a10de6213837886ef109c1bb437d884e0df213cc2bf04f109f615f827c87270b641c9429f857a0a7a0efc1bd03bd07e60df81f88433025c10c42478382091a125c1c104950e5616c8394861b0b5418643cd884a0f321e5c42507950f2621283c884ef0afc13b427b857e09ea127c1c1049d09260e08248849b070412641fb837e07ea187c2d5061d0c2e16a830a860f0b54183430985aa0c221a9c2d706a50d5616b835487330b641cc43c5884a0f121e3c425078d100e211840281c30b540704921837e24825abc42517bd2bc615f8be8956706240974ab195622acc58183a915e12bbe03081a495bb165c32f4489891214d2070c06909160c3a06ec0e101ba00aa170c2cb05c110be20c8567085d2b0656e839d07560e9c5604add95ba0e941d08ac295bb2b741d68b56872f0b641cb4ab198962bbc1d68ab098970eac1d38aac831f157c20e8c490706187430f86710cda18a430c8c2f031e0eca2d1c1ad0c6a05942f485a2988b06cc6224c49829e150c1c183f882c7029c60781628867106421942f3808e0bca623c3df07aa2252332c6670cc92d7e20c81ad085d2d6610781f495932b245af839f16b10e5e27c8119072d311620c8567085e301c1624be380962f8a17ac36305e9310e087839898831224242855a987f0b640878396987b0b641cb4c3b88fa015424d80730c861606313858096eb03341064921895a027c0fc44d588d2126a0f5c08703d5134626a84d108c1238e04381f08f9f1f3c47180a712412d165ba8b5b063a2d125bac323062e2dd261cc7e1014e23d2417c281107e20bc1418832986f00ec237c46f05c517c631385f0986b041401e8263074a2f84619c2f10245165e31385968b33176c2cc4c31823a0592617c3df085d0dee21080db06f530b626382b9019a082a615c4190ac610c2614c471094a021c5fb81ef0b9716f42d644378cd2172a0dcc421037210da613c0db01fd30966128b5308e62e7a612c46d08de2d52611c57f0bd930861e8887e983f00d416f4c1d969e0d8454b4c1b812a0d4260cc5dd0b8b19c42e24c178c561676336859c819312a426c40c5818a00440644c1598262d4c6068b489827304c1ae835b1535304e5c183611525304651e8a5906b62932607c19301d930361af835b15092f5e21380e517ad302e04a8354981328f452c83611429301e2f286318c6618c2602c543029e0a52265c4cb0ab52fe62228bf90975049612d83ad02060492601c46b03913006240805705fd2ffe0388bfd8b5e15fe335857e82570434024818502552fee32485b097f3191c334863697ef00e410181ca97eb128c25b4bf3808603e40614bf1894a080425b4bef853a0692324c6630c9103de0bf80f7017d2fb625784988aeb17c42ba8beb8b6a071a2b8c5710cba141a5f4c51f028609ea2ffc5ff0cd217aa5f3c473007e0eb41714be588be112c5f1c36905e92f8623a826303952f7e28f8143079116960d68195085e169433886288b2b0494178c5b30c9a165209ac04b05e104be09a8013025d2f7604980be897b108421b44b985ae2f7221dc4bd087612e25eec4ad013e0d4a5edc43f0931000e0018bd497b3024c10781f6978f042c08481a48b7311fc5e6849b178e16e25ebc4d706f50bbe16982ee97ab13c411c4bd3884e0dea2fdc6270bf52f462a784e70cde19c43274bcf8cd217fa2fac2d305e915ae2b585f4979b00045e5c47f03a52f26017803114d92f1e334863e8b7b19a42de46138ae2184a5e2c47d05f9190624d856f8ade19025e1c49b088213fa2fbc56f0bed2f0616982f28b7716ec33585cc977f12ec5dec5ff0cd2191a5ddc66b0b752ee60868132976f19a42dc4bb588fe126a5d9c10f0265163e31781418ca6163a09ec13d028200aa2bdc13f027600aa162c2b5058915e62638563083603340d884310c5218bc2bd85790c3a163c32883fb01da0d7c2724bb180f201f4015428197622ecc1408840976721ac5d8c28504fe213210cc1bd043207ca5d7c3df07a22262524c31506460c7c5244245837a114c12281de975b018403281a4975700cc01e80391421) (ReplayFast.packedGroup 6 0x299c50b84ef04060e2c30a812499a7147c6694d7b8082072a5dfc08909460d7c5df8344942700e40198a129af30ff460d4d778ace10c26bac4771ae701040e44d7188ea13c40e48239086e16b264ec1ab0ac232726b7c1ab193935b627885069ad711dc02081c69ad315d41714d1386ce344a6b3c3fd01820e626b2c0491ac7043c0964d618086020c6afc019018534760218d1c8183004c01080c09abb014c0374d5b874a34f265bc2bd057e099465b4d099a32198240fc283103d282e4f181cd03c527e668489f90742282a6acc52b0a09355e4f18d4d839a01ac0f14d3d89de141a160c2c1057603e411749f38406071a4f2cbfb096d278e4f28d57140611ac4f181e1038e16d42c089f313aa0c7469e49f393e6278a4f2c9e31a9a281c0ff89e49aaf278c0f0803313a9355623e84989aa7072463b82de9aa306140634d4f84be07226a6c2bd057e0b0468fc1f51a3e07ca6a5c1070ad135261fe83929a8f155429a4d41808235040e44ce5807a33926a2c00f003604c26a1cc8d092d35062d7856f09a934fe0a981c8895f12bc31b4d3d80aa01ca69dc249048e114c00d81de9a6734cc0e34d39810e02c269bc56f0931348e2db81c693e7348c4f94d3580aa34ce2da858100e534c60198259180534be64684989a5b129431b4c8f88d609746474d2b802617d2694c46b191f323c60145718ae216ca693cbfd038d34962fb856c8c2b18542da4d23857e0b04690c48b00d2077a67ec03d04ba33f268fc4510032077a68ec0831a3700640604d198b6e072268bc5b70389345629083f4816702242da858701650bee23e82fa9a270ff460044a7876e0d1e02f830c811b023425383469a2302240594d0f8a520eac2824d0d8b6618f42804d0b8562229a684c2bd057e341e08c84f9049d341632484b49a07070c680c58501612b760918add0a0916162c285b099ff024c0f94cfd82460bc46014cfb863a11f402a82fe99f300f409182f10391135618a847d09a930fe1db8c3e99ef043c0984cf5865a0bca679c1cb0a0a33c631e85b299df13c42824ced898e1392675c56518a306bc6284ab5808200f455a4ce9815206a40b34c9581aa325265cc1b1019e32e42194ce7863e1352672c07319c72ff40e44ce181ae03640154cdf836e12f264dc1b1193533760d8843299b7175c2a74cd98b6e16aa66bc57b005608f413d4cd5835a052c625cc4b08653346450887707b62252665cccb11260f7443d4ccf999e3342669c1430799334643983d910f5333e1f183d71131333608b81130349332e1f183df10e133260eb821c994f07dc2678ca6989f06cc2ee8c4e998f135c072837c98c7079c6314cc582f62f1a661c04d0261170e14b82c50bae177a2dfc4c703ce08142df85c30b8a178c105819118a9306660c820a998306cc6274cbf829630c2303c5430c0d303e0d485910b42303a2c7c58f01d9169e2d380ec997b010c05f4cbb808a020a65cc36f0c1218ba65bc10d048d32c60a183ca8c0f079c6168cb1052d0ed61da8606996b055c0d24cb38b421762658c5d70b8d32be02480be995b053414a45ed8ade17b2655c09f03ed32a602382ee994f12b45e94ca58b8a0822651cad9173e0eb41d28b531722012c5ef82ef07ca0e4a650c58f1909327e30f862a993b0b140b385a10bc9326e06780ec82a731dc170415182a2054c0154c99896613922d3c1410b4d181630f86049923131c06686290c5e17140a0864d185a32440764579829e150c2bc464b897616243254c9786763256264836e89ef13dc2ad4c938992082a648c20109c9323e24d8c8d8ade16ba645c4f10c6d32262f286310865321e2b485ad0395321606680ec990706bc0558c509903079c14b43b58c360ed2603c1b3180d30a661484e498ff15442754c7d898e319a63dc0a718e531e602582ee98cf15946334c778b6e17ca63ac58f086531ce06681e701da30b4638c5c50b1531be2a1833b07f531b62bd827c98d703541b84c4d835a029c6058c4d0c5e064c0a080ec989313146244c6980920302628c2c518a203b2633cc570cae1392632c20314f5318e0a78543052d29f653e82031641303e607816698c3122c1864c5f833e03fa62ec47118b7080c5fb8c5997f612ea626c1ad189913a6180837889c713a42a384e298af06ac62ac5650589314e0f3820a98a316442f24c4f8ace0b12626cc0b1897305c0b34c078ace0b1460384309893033c1b74c3b8292059a61bc095018d30be0b38c170861195e2f3865698532f642194c1f86760be45b34be188622f663188654978b180c2c54bc389920832309c1410b3d17be30985ee96eb302c2c780ee96b318e43144ac980b2016c0d24675899a0df2339c4cd09d519c608c84f9049919be007801b0265058e0d481628b4b10642d2466d88ce2f0a0c7c511031d19ae18e8c3a8cd32b0456446678abe30ba331c41b189119761b08c368ca706f45ac42f585ae0bd2328c2b916e911be165846e8c67080c61446278596307a311c2cd1789049601e8be081ef010c07b403f807e04922f4c1bf17b1082e15c820a8863106421842fb859a0bea17fc2cd05fd083615c820c868b0b3c1a242098572082216fc2cb05bd0b8e16582e287170b441c542fd859a0bf21c4c2d107110e3e168838e87f7106c1fd436f883e0dba2bbc5e90aed179e2f485e68b27)) (q (ReplayFast.packedGroup 6 0x2e6c18e8b7096f329945b0831716f115d602085749a0b34142d841d38902074a6f2c1990795378e0cc84bc86370c6c5b74dd7822a375a2bac5751b8d378601c850f1a7105ae14c826682d305a40c6816a9bbf098c1d68c9287b70f6c1f0888a9bbb0da41774dd5812237526edc0470105308e0ad829e94bf308c03b4a4994be29245204dd980ce0efc1864dd7853609326eac173017d36d60088db4900f0a0c4034dd387c6202a6e8c18b01892d1e18e8323168d2d662a18b589b9f008405f4dcd83ae09f2143c587050d36de01a80711846189a270c62f0c9a13826dac0190105165602f830a85bf165416f45ed88d217b21c7c039071d2cfe01c8b3e9ab3119c6ac4d3f88d234fa6b8c2591ae135062348d4099cb0974672418f87b2063a170c3a705c1311e6db8db4975f311c5d7458f8362163a649c477192532f607c8cbc93e700e44f94d9d807a367268cc03b1a31342e1568d0a992f035464b4c6f829e31ba6e5c1af1909199e20c86669b8f11dc6e34dbf827e36fa6e4c03305d1284e0208a128cbb0b2c32e4dc780820b7a6e2c47d08fe2bca61bc04b06ca30da170c47306420b826e1c3fd06a935ce2348d729963147c658430980ce0c221abc4a906ad3706241830a9b7f076c13e4a3b947636fc6db831d16a136fe6da8a3c947736f46da8a3a9b7b36dc5a14dbb96e60c545ce4db9946228543198a5897132e2412b826316792e265c48ada9b6f0c8c18b8b6e9b6b295c18a8a46884f109c06d81a48d831b0436184609b6706ac0d7877c9b631fbc430811d10652ebe5d788a09b5f133c230458f819a163c6054dad819e13141b84c938082324a65ac09303f1108e2118cb49b5713145924da9829636926d3c3d10cc6327c2164da5835a059a6d1c1ab1875368614188a09a570e542258d2a9b3f041467c4cd58abe33526cec25d0391366e47185fb8bf616d267ec46b04ba33f40048ce49b3306146574a11807a28426cbc3a50a0934fe020831f1a7d365621084250aa614d41f74d93808234fa6c8c09303ed363e1288d8d830a04ba2c1c5830bf934b62328d2c9b1709ac0e84d89804200440964ce78c7a13fa2f6c31f19ce17b416f4d8789de14126c2c25f107d360e289863891d723ac05387da9b0311fc24c4d2388d6348a6bfc0cf036235ee63a80ee8c83190432d4bd997b213926b4c039038d349e23b8d7a9a330d741714d0f80260e52649c2e318ee35ea630c09f095a0d5a62fc0411ad13066086813097d709ec13e823f171707742304b8781aa324a5bdc0d509923062592c56318162c165ec84e694cf349c03b4a1184c607224efc05f0611197e0348c608b2b17b424c4197832e317a2b8c4671a1d074e02b81d28a93080c092450f8b0e2faa286c29912410e3e2ca8bf685d7165c32f850685d311ac0e34161895a0d52016cc8d038d00360258047009a00b4008800f05d60ba40068571074a296c0078011005a15c40b083a5153905860078011005a15c41d28b9f001e00440168571073e0e940b0810508c6111c1688203038e16b42d7856b0ade0e3c286847d063a015430a82ff0ad214841d7808907e22e1a286c02d0406071c2d68bcf001e2e141a28b7306da0c2a1c7c02d08c6080c0e385b10c9216d42c085970b5a183c2b583a50892111c008800f06aa0d4c1b688e30a1a0fdc101810516e60c341d7838f0886143c12e811e8a1f02a425d450d889200441a9835508460e941cf8447005a003c037805313c62e645b9830d06e628420b0c44908c6111c5d48aab14ce09740b0428781120d7c0584161801e2fdc2d6860f176e0414016801105a2058458280530ad2021c0448b2517160d541fb8287040e074c2208481071e2dec1d7830c850f00440fb4161801e2fdc2d985d30b6a165c2d6860f020a00b416889df03be09a4143811f051606ac2b08161058a17842f286650bb614c42a485110a1a143c1c7863709460fea4efc207041e18cc592457195ae287c2318a6d0ae22b6456d844908c6111c568835506a6080c0e385ad0ad60db4471839d13be2b2a619c3f50a2e0fb24efc423061a0dcc4ef8ad514230ef42ad457195b20d7c2518203024731640e3400d805a0044007800d0ae228440918a6c936311fc02981d282472b642248463088e2b6c10181c70b6219242d682d109de048c56884a306be18dc25b848f1361048e2778203038e16b4307856b06aa0d4c1fb836d071a0e2400483af061a048c5654b8984b22aea1a2c08909460d12508c463144e28a450884ef04be2fdc2d9863d1ab1238e23e831d00aa0bf2311c4a50402238a30ac47d063a126a2b8c10519f90d161af834482470c74311400d8896111c0168013001e2b5c0918b9d08c613bc0068ba31546080c1318571024900362248463088e00b430a8a651552098c61984ef020a00b4008800f07160e341d783f7061a0d545bc8b8900aa0224006461588c6185454c4c339a32185a006c26309de04141688569001a196430b85ca8c2b13bc082820304c604942d685b30c1e18f42e5c38b0a0a0ebc29083f08b3312940e385cb11c5048e1e783810c2a0c341d78b57186616640918ba89867048c5554599820a048c2cc8b3f98662fda2ccc25104ae092c59f4123820a13bc1c586170b32098c09146158c2a2a3c5bc8b7b1afb080c61a4615820a0ec4438831b14ca) (q (ReplayFast.packedGroup 6 0x21aa46fc5bf129e08ac11388df10b626141588981191221da4bdc4b31535256e2598c28926f12fc1538c45130217742f189550b8a19342b0897712b6262c4e6893703ce2e1a46fc5bf129e08ac11384bf132225ec4358993054e237c46e8999123638fc4d644e1854e39042704993929e0fd246fce610abe237c6fe8495160926460da80fe92f7089c11585bf129e0fd46f884bf188a260473c895492ef1254273495592aa24e44e284b313a5081644f82050506242c2598976929f06dc07f45bf845608842df894f056225ea4c2c1b310ed25ee72a81351c8e39146e08a3b19960fd4733494f8b7e03ec115822705620a9c4c28ccb129e3a32270c86b09c225ec73088df132626442598910929f332c1fa84d30ab237c44c085e50c62168472380a3188a253c4dc830d06f230dc524887693732d5c0a183ff084d267642d83e310cd265e4ce89af0966247a4c9c97b11be12545ca49858562105a4c0cdf1130a158416249759b4221224a7cc4512ea3a122dfc22101f608ac11384131c8e101c66f82a71cb6395409a8dc1147639142df8991132624444cb84b3194516fe72285bf10da202c2598878925706ac3f845bf980a028c5c18b5314b22e6c6518323129e24ac4c085bf1371396e2ac84cf09a630046f78379018e37640098e5a8d5b1ab43664db780aa36da74ac55109f5332e6658877111e0f84450457588ee15d24bec97d10cd3a4e141884492e7052c0a489729c1b0434096499b83ce08224cac1bd03c525f61ef886091bf266c48e88df1c1a25f24bdc91b135a252c4ca897b092a079c58d44e190d61fbc43381ad09c13a462b18c289d1f2ebc43048d98dae36bc46c4e8d8fde21744338809109e06b4706c0ad1c19138643484e110b537ce23f8d289913159c6444de18cae31526d1c333066e37cc1f7488b9116223a45ec8d311e222c463188bc97d738cc5f54b8b9c66050c6f58e21171535de0fe8de0833306640d080fe930b37c46608c5513a525562f285e30c6219346bb8e8b13a5177e13d82790332078407f45c1874e34fa102c5e50b4218c42b089750866242c74680ad040a26140f38954840b177c2e085e50c621584219890b040a02b41418976928f08344a349758ac210cc7468da3050625d2746c283119d374e6e9881692170a0c4854e8b8aca1392744c2d505a60cc26f8ce6103561ff20aac1551be20a7a743c98902cd39ee1e78e7a9d0b23d46d1898c9be7120c6f94cb397d232cc65f4c2f836202a46174e8387b62922740c33b152539fe3388cd29cfb015c0ea4e7b9c3a333a73ccb990a562e52732c1b308652bbe2ac85571cca2bbc0ef4e7782320e623c9c7830f0a0a143c94e7596aa2dcc18b8a5a9bcb379425e4d1b8086020a60fc00f1a351b0e35e86bb0d6e1b0c60f86c49ce732340e247eb8fde0a0c3f546ad8d6a0a0c3564df18ab2155c0888df09587010401e8ac289b3115c22e84d89c730b5471c4e7189060c3a71cc2d71c7239be06d83789cdb2084431885f109e219415c8e589cd700cc6b84e6794aa2db402a8e669cd3212c14188689ccf29545cb8ad519a311c46724a4f949e2984520847119a139960328e4a9cc729545b6831d172939860d981ad0fdd22666df8cd690e721c443983d510f50f6e1ed889307a6226272fca55169e0c8c5ca4e5d89060c1a72ac4471ca90a5614a898e9cb705742134cd186b615d2667cccf19a138761e28e1c9cb314442a74e57850a20d26dbc4691b6d395622484d89313052c0a489889c73115471c4e4b8ab2155c7254e538122023c0d24e51809602fa5f7c5590aae390470b8bee9c9f12ac0fb4e4d8136069271fc4b31c7d392e62081de91170f644454e498ffa047441d4e0d9c1a30ea723c00f0032031a722c0491c87031c010812c984706fc0e0874118461cba5acc41916b22d7a2d2c14b0b49390625581f4995712ac6554e3f815a2a9271ec60318d5007600e830a925f114c22c84d88a9f107c63785430a9d24ae4958925067624ba70dce1b103538ee2ac85570aa238cc13e8cd7188238e622d84d89c6f05246184e3587d6337a719c1bd038209e2718c4ab1b21153e30f854e9c5f00cc5ff8dc89b5f134c6d74e2d802e00940634e2b8ab2155c5e3812c9c4f075c7134e29809204b2713c23f04f10f1616c82d5078938960e082d909f2118270dce1b10211a8e34f86a308c11c0637f870108c1388e0ba80c69c4308fc13d4e1f900a204408e87e49c3b04f41e54e1b87be205a70cc0ad1b4536966d2842c9c2f025c0fb4e15987a100a302cb95169e0c545b6437198de181464b413981aa04e417c851506e1384e40482851009384614c81f49c1f157c21948a9815222a2706cc170859382e11d8af09c132c6c1918b0a876704e41d945a38b4610c26d2cc171b49160e02a8cfb0b0601c2703ca990a562a72702ca1515320c8c5424e038aa214d21dac2a3055a09321b8c3b506e138065878315161536ee6dd8b549bff02b461d456d8afe15b261dc1ad187537f62b184329bf7158c21544e1892a13825a2c0e1066529265a28a4899c7338c03744e187c613826fcc47d1a5137de02082e29beb2f1c0a244e18ac613842194a678066299a6f9c30109b137c608a81a49bdf036c0488095084e37641bc4ded8066372418e805517fd37ae0a1827c9bd3006c0414de794b2) (ReplayFast.packedGroup 6 0xc340318bd28b870134177418d83ce1594263818d041606440c985c2831b171c2e285d70bba0a5c0c68c548c17182c2e448c188ee0e8c6cf48bf957e0c5456548bd875a054a45cc0311ab922d60c38d649167146c71048af8a36389a170c4c918d500d601a82e0915b00cc60143d988e227ca1e8c51f1bd5035e1ec80d713820f444df42f780720bda455c1871c89222e5d7888b1125035e1ec83df01ad0f664db89bb07b226ca452cb97183a22ca3f6c5850fda07f454d433186622aa2189c31316860c645a84313863e0c4c5b7487380be37021cdc66915820ea41cd8ae0900f33c42844401813a10040ae47f988ee01046a944f9874a2a1a270c4e109f11fd65c78b6b063a294a3f6c5851639195e0db8c268c97158c5ec8dfa8c4f158c5f084e48b0b07fc632458388d60c7402a858289f32c840fe8aa489b3315432b8e8a82a7349c23b804102a50f566938c771b8d0d261a48a1b14420e84514434986920eb41d18a5c869329141d28a3e860b07fc61a4205879a0fba06bc3d5137903262678c011cdd01c67048a3080a708840648081040a014c2ef840f199601c418240c984560884038820500a615441a48e89032e0324173836303c606f419a84d900d2392c66b80d701410cc60fe8b2281930cc4064836a89c307fc53e4349840a014c2ef840f19960884038820500a60c161ac80e9060a0d8c1288a97172e11c46bb834909b312ac15381f48693136458a430586b203a41b58cab116503262418305019101c610280bb016e02f4029840f06b203a42a88221045603e407980fb1c6238e42ef8585037a121444c8aef1c96006c03483351c3a39ec0388e8309f213840648349054e05722efc5510a6d161607c81e28b0700cc5ff81c889c311c42708557161a07fc53345578c4e00d452f44f996ba2ddc5d18db714c1138651981ff149d13662518c5a80a7380c02944a9840631621abc4f91ced0c161b9836a85ef021c0fe8d0285eb16140e14053840a103c02982b581020fd206cc471039101c61b28bc106f23952029c205081e0fd417b8199044208ac71c83ef075e0c44113835901d2154418282e705ca0c9c1e682b501ae036406d8e4f09b233840808391021e04641ab88991c96014c03842b5844208ac102835901d2154407f81b51ac60bd41bc82b5125e102c73b83990bbe0a9c080801b1c82392c029c05308ca12a450a8a31040200dc50f44a989522f242c144a988ca2a340178b0f0403129410080870c9602c2029c05314a2289c50c8a2f14960b3c044803700ae34945f2405380a6160c017803114e5014e5898acf16d22a4457a808700620b3c029856d1ab90ad61158221044e03a42a88379125e102c1cc8e770042006c2ef8e4f1c9601c65cd8071146a28e45168a17040209ac15a890680e312a402a8a99005e01c42be856b17ca2bf2254cb11151e0804211c2b510110c166d184a906d50bde110822b040a103c1fa8e3907de089c05e80b701e603ec05d87ed1c62028c1fa82f706d20cca17bc5590aae0fbc26c813d034a051c72a892f0b7e0fd41e782f7060a00ac0aa84230fea12fc27081671b4a166c4d08e3d12951fd62df8981188a17942ee85a10baa059c45e47ed840a103c07982210456133c180837906ca368a1edc3db10e516fe6f888d4840b380c10244e191c2236446e88d11172229c2af842b03ce18a42e28b86840b08ac1108e390562089c102897d040a0a9c115822713150a562b284b31bc21392102c2050342035c06c80db01ea13841108e4f054e08ac49780cb044e337c1f2840707260a54477885d097e21a42ae8e6c856b201c40d4295897e15440f181cd1c9609ec11882950fe60ad42ee8c57110d0ad62e285d5041a250c5f48952852b0ad414a80ad11490a560d582950ac20b146b785dd029605242e28946856b0ad42df85650ff2159425987ed0fea23040f38b1c8feb0ad43fa48a59032315c2f285dd0bb6171410688fd11fe31bc47d47f99156229445788ad1cb222d22dfc7f911ed1386110822b1caa089c6e084e10b7e261442d83f51cc516fe1fa8ccb05da2924622887689c33704110822b125e154466f840707e20f341cc80131c7622fa102c22b0442089c2df807d010203f448782b1040a12fc4c283f509c108161778e2b054e26046658df1097e3114133847910ee25540e08937040a08fc6d7490f8b7e03f407c808100fa078411582270aa20ac466f8e2b07e2101c6f582a704ce08c4487885d10121fbc056897b10d1243e4b9880b097e1fac0d5881b0ac20b142ee85e30baa19344bb893317d2243a4b9c9910fd602b44b98295835626247438d6f0b3615142b285d5052925ce2b08d6f050625ca4c8ce9311111fae3f588008b7f08ac11385bf054e0ac44c5897d85620a9c4be498b980e205c4c085e50b42221442b8e190ff925f646f8e8c92b7158c4ad48f389663a2a46fc97d10d52356730886691672a5c5cb8b1908e235da2dfc5bf045608840db8cdf07ca0ac407f8e47080e237c45988d491df269c4d5899713520e0c5c848d591aa39547388be3066523562678c0106f20c9c23c8daf1d2a08fc45fce4b03c522ce2ac85570ff733341ca47f98ac20ad447988bf116623bc46a841b0a86318c2888cda8feb1fd43fd87f31cb21fe246fc0150046031a2dfc5bf129e332c46f4985933a)))) (q (q (ReplayFast.packedGroup 6 0x2dda599c3cf16662da2112c2250d312dde36383df0d992da622f844d08b611543604b638dce10543a8470b86fe1c2a065c0cb06f12cfe16982d5065d2cce16a82d91bc60f1a598c0a71add2cbe65e84e09657146413c45cd84d6254c2e68bbb16092c8e08282f0964300e40448c86962b345c3304b1388e2128c66c81ca962311dc62f4b0d802e0d6401280c29493117c226845b08aa1a8a3a4c2d305aa292474486b68e0f131c262870706fe1d22582c4811cf92b9e57383a317412bd611486b495d30b5416b8e6e95c30b5c16c840287370f3c1cd4add819a2b3e0d880ec95230b5416b8a908ed70204199472b8362189a362c6c5133a1ac2309c6131b511a463958cd30ed51a0e3418cd30d211dee582842a8ef32b3c3bc85630ef52b3e2ae855f0eed2aee10f86b4878b145c1e24aa58a2e0f9c1e2437f89ae0b5416b80e506fd2a4626683768ec7326c6388b868e4f1c9c6698762951f121c28f8346946f05240568158928f2d3c5cc83ad15a9238e56d83a3172522a62438517068d21ce266887290971ffc08e883c8f571eac425486184ba0ea427f434f81be0d3a403c5af087e34da3d5c83d04fe21a2336c66d15ca0e9c574466d87520eb45d345fd800e07ba2fcca19153116a656283ab16c502c604480b08ad31fdc430434f869e2f4a27fc4771b25118e2668e70801b0bbc00682ec888b06b421843b18966189a1c7c3e719bd0e2e0d88e0e870f0ff41ab438580aa0b442b58569070e33ea1c0c05508fa0b440178465010e129422285a90bee15cc1c28cfa85ff122c57881de806f0d8401b8b2683ef22a43d54121813e12b40fb4037806e048455d83590b8504861c082cd006e0d7c1ac831115762cbc621846308962cf459c8d7908fa2cd4101812109de2cdc1968a371b92251c2d786370ade2fb2090c3b108fa14a41ce84ef0242002417f8ce70bf10e061ac835f006e0e0459c831115762cbc5968c43064e112c59e8b370a520f642d985af0c7a15bc336839d1af22cd21c0c5c315750486277846d076214a41c5860f0cb213fa01bc35f06b2048400980210bea112401b8381151d046e1318b3e806f0d64090801305de0c44403811b166e2cd459c839f006d046e1ac812100260bbc080880702360c9c59c8b89165a2a941018ded01520e3a090c5fd02422cd4082825d167d0486090835f11c517f6090880706be2a442fe8aa5967a0e9459a45fd987a2a941db85fd150e2cca552ca87166117f62fe831d150e2caa2fecc3d075e2a1c23285fc952304841af839f166a238e5438b2e8bfb2cac2fe8cfa8243201c1ac835f08b2112c2fa82ed0022238c090839f151f2cbc6e18b3491c70d7c1ac8b39165e2cdc1018dc906a60c9c2d6836d165a15ac47141219672201c1ac844b05da0c4401bc465006e080c6e485b514ce165c2c080a900e60024090480786b2046c5478a3706b21aec59c8b3708e22e2459e8bf70a52201a547ca370d762cdc1d58b3c950f0ff41cc4a7d9cfe2bc2528c0bf0fd9073e21b84f1020618dc2b481cf17a9188627b824e8c1302b46b7436f8676150c0a78c6f14a218840c8860906dd297e277810515b90dee5e3813085370a6c12740f1836e02541bd855909a637bc66f40eb81d606440784a5d867629462188c9f07f51fde52887f7102121561f581b88fef087c41382270f160abc3fb8a3505462152528c2291121293e0f980971c9928fe2638563160a153251cc5631922153251ac1a918f528865108a9c8d770cb465446b98d761ae40154a3383c20f42517caf107e128b64448285106d28a628f83f092a7041c4a94a2788d60712510cb5506c22e7a50ccb5106c22e6a50bcdf5034927ce3f68422939b2e5c5bf835f152d23660df88d89397146413d423d847a09da4e2c47113ca0f62143c2870b6926fe0d7878e8273132409c49bd894a12ea4dcc47f04d6126c31f8bb7086e07540048238936711d46848d3c871b04141d284ef0719187e2358dc9191a18522d3c0cd0b4d186630f861882b306b4625415782b2055a2f7c0430bdd26b6578835716ad26a62fa8c14934f05c4096415782ae00aa4d0c37706f215440d083cc933b056c201499981b60df24cbc04d1781264e00a8027025926461db83fd1b8611641c9498b80be346a4c4c5291395129e19584a68a67145c2994985803604b24c0c5b707b125f61958cba92f70624132812e8bf717ec17d497784c622b24b9c0451ac50d0e20f841b06850e2620d841d09de0e224aac0f91a3917be04a802a88df106c20e83a109de11bc2f783888683107c20d84a306810bee20f841d05f50d0e0448342829b16f404581f1029a15a24a9c4f30471252e2978325093d251e2d689468bfb17f42b585b7128f18fc6e484b31aa9182e06a860a92870afc28c855a82c3027c0b0490f80d2243a49bc5170a6924ce00a8023018524be5d681de915302ac454490f89160c2a47fc47519e513d627a855a91fb06a43c448fb81aa2f0a332cc330a6915362b18cdc8a63157466e862d0c5e199432685310a9a139a175c3c300ce0c3203bc517079501d603b800100e900fe239803f09e20baa477c3071cba2376243855a91b306f410e48bf898e22fa46ac1af058922fe2ae89768c17132464a860b0419115e45f8ad685e300f40e482f1023d007622b801c91a3033c6754063860e) (ReplayFast.packedGroup 6 0x4b4133401f819e35ea00bc2d505a6007c00b8083147508962e885ae82b313bc1d088fe81ab0fac29c402985461ad2012c6bf01aa009401483830d8903560ac845f089a116c22a82d505b203520acc0290d61009601486b108be113422d845505aa0b6401280d58d82334c15186ac804b0ebc01283ef078a0b645c640c7854608ba012c159004a0b4c16b8c14804b0d640128017018e00a406a8b0d05aa0b5c737840d030e0aa439b873305ae0b6419d8b8515a20e945be40d580521cd415486cd01aa1d9c2ae80290e6a1b7c16c82d7133a1d9415186b5044a1be206ac6f90d9a03542b082d905ae00a439a899d0eca089415486de844b052c30440d580521cd416c82d7133a1d941ac86b5045a1a3c06a82a90dbe02a45488e810ea903560128017018500a6112802901aa2b840a3840b080e0f1422f844d08b6115411582270ef21ad46b78c450ea202b4380422580520354206840b080e08ac36c86e70dd62ba436e84c5078a192c25986d08053035420680290d3908162b680728053009406a840b002e00a400f86b901aa101c36682050abe1b1a102c225040a0ab435a422581aa1afc20386cd078a1b1c2af81ad16be18ac2ce8e370d51081606a8ae1028e101c1e282050d3228dc33f420588be113422d8455185e2cc438040d581aa103c20982d305ae38b460a815883f72a145978a9482b3103c014801f004a005c35c40d58d9a03540fd87710dfa157c1e282d305ae08143a7836b082a028c371814902b108162af83c5040a1a540d882b708661c3c31a8abb0bce2352102c22d180e1ad20fdc20501aa07ec1128af4856f06c41c580ab194108961e2842f0c52187415b8c6f1522089215bc6cd05aa0b643a5818f0e9a334c1418722844b1b343aa818f0a2108160fd80d50ea20814366856115221d74637836f0c4a13242f3871111aa0892102c75115761c4454883710eb907ee06a86cd03f60d640a782d305ae0dac5b180a3193a0b5c169841506d6009400b86b5045a02fa0fdc6cd078a0b4c16b81fb082a1b7c51c862b0b3a0dac0518c3a83f7105434e83c503f6311455d41fb878a1b340c78a91051e009422d81fb0e92256c102822d0cf1081635386cd0abe0adc1e282d505b203342d2813705921c942648b590a160812164c3c50abe0adc2898b5909921af206ac6cd05aa0b5c16c8779070203543b387770ee6063c3b68cd30e5a0b241418abb0e2613244d0876085930b5416c818f0eda334c3968513056e0f145ac84150dd503561c083590ef20adc36683c5059210ac3b88729083203543ac837f15d21c3c34a84c7036215343b48a3f0c523a4424684910c7214fc2a08bf881ab12fc2e284c501aa0f1473286350bce06cc16240d595761c3c06a8c530df912fe1e2862916be1054371442b88561b1a1d9c383076510ae3bc86cd097e19e4574842b098a131c3aa8709031e2aec288c2830e4910ae3bc86cd05aa0b6421585250a22144c39345258a86106c15b83c50c722d6431486df1cca2922215c779097e19e42a1841b056e1b341e282d505b2063c21586290c72144c29284950a9e1c8466987468a9f0b4c16a876a8a4b0f143bd44bf829e150c20d82b70d9a0f140d8854d0c5212fc2888da70a4912fe25f86cc8a4b18e426284c70e161d5225fc3c50a9a18a420d84bf0a4a144c31c84c5098e1d5c1bf870c8a4b0f142a686290af218e42928b24897f0f142a686350c5206c416a82d9097e15e431c850b079a04dc2bb80cd019e153a2bcc4c5098e153e392837f0e0912fe1e2854d0c52144c31c84c5098e2da416a82d705b2268438443818ef20adc36682d505b2153c1c0874b0ea21d4c383874f0d12063c20c854318161a443a643818d9a0b5416b82d90cce2ddc1c087670eee1dcc0c789a10ed90e063338b7706fe1de41c086c70a86106c1bf8779056e1b341e282d505ae10ac3188579097e18ea2bcc5110a261c142bc868287030adc36683c505a60b5416b82d90eca1dc438787290d2a106421580cd147e131c0d8858f0c5218bc31385c50c7205041af8361041614fc0778b4107022d2a333c779078a0b4c52e8abb0cce13141b787710e1e1a540d88cb90b1e189c0518c0c94bb1de41e28a5d06de1dc43b98695085606cc65c862f0c4e050459f495b988a1ad2333c77306e21c4a2a7cae916ee199c2a7895b098a1324389495b8ef20f141b787710ee637ec317864d19321bf2394c2d505b2144428987288ccf107c3bc82b70d9a0f1416a82d90e961d443a987070e9e063c2a1874d0d2237ea2a7cae916ee107c3bc82b70d9a0b5416c8abb0a9e1d2c3a887530e0e1d3c0c781b30a861d34333869199a618a46c187228a9f2aec5748b770ef20f1452e836f0ee21dcc0d9895b0df90dbe1b782b70d9a1a442a74a5d8a9613143bb87730366053c52e4b778ef20adc36683c50eaa1d743b087590832063c2a187250856144c318863b098e1c245b4c28315752cfe1af8c9a965f0e8454e4a49855e1ad251cc55f16bd1da60d88a388e431c8424a872c8d230b5416c85110a261a42362c2d705b21b12392c2d505b21c9466987568d070b5416c86828e0b0b5416c870519a61c323a4c3c514921d240128b2e8e531da46698728897f12fc1bb4b338aca139a1e2c3c516661adc1e986be96670f3c59f43c596d22ccc35f83cf078a)) (q (ReplayFast.packedGroup 6 0x33122a5c26d199915061368ac8899709b4265453d84da310229bc26d178d1496136855a834b09b40d2451388ce1904282445587ce14ca212cbf700723402210c4810c6d09b66ca85530a6e1084212826c886316bc2b78d5487f313bc696438b84060d842ba412b84ca04aa19fc1ff13790cf6135895285ab11d412c8d6c807f096c01f429f9aea11dc63b8df684db222c5004261807a34a20cac011004204c20bfca2d10b9051e6108880826f003c6af413387be2d7a072c2ef05da003c223830a819f0f7444240bf82fe2f72013c26114bd005600a8676804b16b406c40158266009407282b90382008c0de81bf002a033401386ed019e1c6415182af07161c5c36980bf029206a405382d514f227640ca813704da09dc38a40cf819e1594339871e819f0b0c37681c1037e23542ee85d5019e1b4c159829f028e2cc2067c6ed01ca0334154871718c61c742058c830e35009e15881c1004e0054067432f83ce03342e485e50416151c46a42d581ca079c2e485d9052f082c2a58c80826704cc11482970d660a14365429785aa0a5a0a6c30d147504ce0a680e50d3e079c12f8132852f1acc13f86aa829b0394103822f05461aba099c1c1037e094c58440c7819a144a012c025018e04cc14b8c0702990a5e0d885630c0618a4218414d804a04cc22a80c7036203942638c491b5a0cbc64b85250c4e039414b833d067e0b3c0668c0b0a26163c6d58629005e0154232847d0c3a12ec5fc86470a7a05341c283f8852f06c42b18c2d052e1722292c0c7026606c401285630a9a0392197c133004a115462480c7036203942b184c7065e172432a8c2d19da139c23285410a4a153664884308a830d7c2c74525937a2ef4046445581ca1cfc15782a30dee1b6c51a8730865f06c42b182978c6210c2099c0c701ca1a2c0998687055e0a8c156867b0cfa1a1434081e7170e17242d084550d1904ce60380c781ca0a5c01280c702660abc15186e50d9e1b540a784070dc104ce072813300490a5e063802501ca19ec34b82af05521534342867d031a150c20486928267136c19740c7818e04cc34586970d0a19f40a480e503ce2e1c2e385d7052e150c203869282670094063854f03520394066854101da162c2e28c2d02661bcc0f3872e8267057c156838b026614922a0c0a70a81153e07280cd0aca33ac28a854181521bfc20786f48a4b07045c440c7804a136c0728207018d00962b385410a9e149401181bf002a15b4012857914a21b3a2bcc1b101ca15e42d180a7190a05042f18cc1184515e62bc857a804b039437f87390dca029c01281a9190a1dbc2c6814b0b3a059a2d1c6f1004a1bea2bcc1b101ca029c3098c848acf150429286970d0a0a8c60386868a8315042a7852501ca19ec34586970cfa06b40a481e7170e17242e386310bae32042a284308a83153c29280e50a821d6c37f86e503ce06a40538b8718e232122a0c0e5019a153c2a082290af21b6c39f86f70ace14522bcc5790af7301c379457981ca079c3b18b87014e171462786d68a9f153c2b6c2290a81153e29280e50a9a301c3ad82a90e721bfc0f38b870b8e10342eb8c630edd1536072873f05521cbc37981e7170e171c20685d718c61d022a0c5250a821ba43af877501ca0abc15487450e761c0c66081e716f5150634d81a90ebe03941038703014e32142c585c5170e079c063873a8a4b104c0df8023002a02fc3f6869e8a2b029c6284295898a0a52071c0e30055144e0d88b748a230abc117449f88ea097c58a8d58876306b41d8449d809a33da21cc49f08721272241c48311b9056e0ad801e802f005c2f74157802e055a0a8c01702a1142e00b8c6c89e7005c5f544d7802e2e2a268c017113112fe00b8dae8923005c670448d802e335a242c01709a1118600b857a827b005c09e445f802e2ec2015c0170055117600b846088b7145c1f4853888ab06b471b444d898e2cca17fc06905fd10ce2358d4e8767084c1d9429b822a0a6a215c46b1b3906ce0d989be847b04ec11e434f899e0d3a06ec017040e039406e43c5835a168a064c0c913310ece2558bee875f1214577439b835632fa1c5c0e50e2e079c376414f829e181a1c0c0db17a50dfe20983ee8267009c00a813286df06b4615432f840e08ba16cc08103c50b560e081bd1655039635280e5044219da072c2d905aa1a940728223043e1d1439f86f301d2008c0df8015065e12cc52884150e790cbe262872a85b3301c16ac2d50d4a03943ad82230eea087c11087430d2e1bfc0d784c511a2080c26c42d5881e0b5216bc32d03c50b5635282d50442039422e844f1266008c1a9801513510b563528221126606fc3f686f481cb039426b88d882b71864331402582b6009211bc1d5088208da169c3b70cbd0b2623f846b0935032e560866907362b9a014cb9309e62cf2012c1c1037e0a7a00fc5150765005e01280e9003e0c4400b4025805219e42038025154a007c18882d505ae103c57486c280531b1c01483c5188900a622f844d08b611543518af50d921ad4113867915761a9c01486b1146a0abc34e401f803e153c35b401f8d6e0b4c16a833305921b1c035867901961b240d883c515221af400f856715e9032e0d883c505aa0b5c2b1854d0c5e007c0a086bd019603ba164c02505a60b541f5832e845b24dc1f6853a819f) (q (ReplayFast.packedGroup 6 0x14c672f8531063e0c9451e453196a20c8452b40e3892a14c206fc0df01c51d665ce8b550646296a0bec1110af505c60be817103490dc64d2894912f20dc44cf475788ea34340e5475596a22e3c1d08b9c85970b2c1688b4c8d332104427886502b6218a2d3c8491136215c0ad889488031f143e187df02b61f7210ec2410439045e08b840089f30ae42d340c382f2030a21ac4350d3213e4545473b8e7a1cec3d780a911611d4e3ea80a711d11d46296852f15551d3e48d890b1271026e02a8cd0812f025c04d474d83fe2ada3a5c7ed0dcd1d265fd84828e8f004c6e74745894631720fbc1f70f9d009e2958467004d1a0e4498569050a20e20fbc68303ed0e8e5c883a315b11456444882510ba1fcc2b080cd0a29152e622854a88bf117c42d4731894a1cc23a1c85b1cae21ea3a0ca23075a298a34fc69f14e11cfe0c38c688e77311439d473990761ce4433473d815602b43cf8c450f2d1cee45380a90f511ce614288a08e6f06a43c74735836206b43be473390fa0b8441243df90fe22141ef88888e6311c44f281ca89eb13d41c9472f80d2142a396c00f06190a3668281c6844b0a3411281c88e571cac05680ab0f391cae47380a70fa509f6487827c8613129437b4307830a031213ec3d1060e0c24243827c8e532e5c0ff8b188e4f003c4c245d18ba2341a284c1891b1109d67148d89021604243238cae84330b1c68f8e410432149413a868a8a070444127443d8a1210f4281472581261c8e1098e4e8e4312fc1c0471f898e3a4238ec11104991c6e54c831515191c661b08a068e2f2cb4593831516711c56551820317451af635e836a8a2f145c02985248e272a641018b9a8e23268c4a689ab06e225fa130c26115b11c3e1d58b928e1b11d45d4470b823a1fca231c46309d51c265d482031555051e0a38884820f041c01c8d708e032f5c07044d382ae100a1e4c3590ae9044608883c8872b370c22c8a8685930ff41ca402d859211ac016434793be0d1c26983808dd31c04090468980821a2203bc0770dd11c1e663867e8e0b1464246470395e20e1c6694701998e12e237fcb5b15c60eb45d24689807200f453544fb8aa213ec25f4027874a009a00ec01d0d110cfe238833e807f0eb401f44d78a3e135a2afc04b1bb904ce2af81328dfb0ff41b1844906aa008437dc44b073101ee03f807b01020054015453d839a14f237cc2cf16411bde10189c4891b38cc246426188fe098233fc3590cfd1bd660e8b9684f709ec0de82768a1738cc28546f392ea219a378c8670a9720ec13f884888bf20d413f8842879304540d240cf819e21fa09ec13d07910f3603e845f027a152c1e6408986be02221ebc86d07ae2202376ce1310351bae1fa89fc817301246a840b5816a02e401546e9902e202c1eb88128cfb012c1b4867c8dcf249c62289128dcb099413b46e39ba6206a370cd0503951b7e4888c45124514f64f1853c8dbb05cc3234679859e2c4a2c7c021013a19e20a8c1510b1d143e1cb80ca85370a6c28746db8a6e04b236cca8503fa2c2a33cc5410cf11b5e0198ce28ab3156427546d583fe080c53f46d38a6e38a2368cb7116a60c545cd46cf88922f02013c031004d1b3612f84fe8d970f441f846c983fe28c2363c203151916360f9868f0b191b16578882e8d8721ec421828310b51b064448e9310b91afe12e825f15b509ee22e827a8d7b101463042498532092422c8cb48d7300840f946b78fce047440e46b58a3e1342345c68b0b191ace2958b548913122429a851903bd1ac65ee8093054a07ca347c0190d1d1abe42588908d5b2a8c2958aa68d57029c46646a98a7a156a353c29915e11a962298c3c8d4729845ae832317451a7e1d68aa68d3b19941fa40d791ca035c4dd89b719aa26d234dcb9f0a562e6a1dcc3b907251a661d183ad154110d65358a75074229ba0c1c183086a06ea28dc18b17b90c5e28d8ac5144a0c5c566451b8a360c8c18a8a1c8a37286c18e8abc88bb147428d845c8d2f116412746958c7a3562349c66d16b91a465468a85062a2a62347c02102891a362a7817b02de19e2345c29d0349143e28781a485bf00ec16f4689827a0c22343ce0116351a165bc8b4714860c545254683815a02ac3cc468197a6243c51d467f8972305233ec0911c4506060e689e3034a11842ad4175830205d40d2467b86da12e233cc145034919de1d6826309fd19a629586678866323421c446988fa0b7e23482de818715b4061464781f603cc0d246418f161e0c08e877c8c7711ac2388aa88c0b1ea43d382830f61143e0888144892339a4451442588ea2842058c0390a1e02c21e3c13d078d02c601c80b0850f00e4101828707b10d2e1018424849713dc125408981121092050c15706960282189c3130c0903fe24880fe8c4b131c4cd4621874a296a242c32705a5087624280dd81ba087230cc20f0241184e12a833c8c13019403081a48c0f0c8c27f45d980aa0c742ec45ef88ce2ed22ecc03100e5175e07e81a48ba30f441cb416d82da0692266c4cd17a62f5c70b409b813606922e3c5190a69169613188bc8b4725ac1518962890711c40e2426d84da120a2c7c26d142d0dee136837a8b1b09b4527457b84da18822bcc26d0ff515b61368e5289eb09b427a456784da23ba2adc26d125d154e136894289ef09b427b454f84da) (ReplayFast.packedGroup 6 0x153a2a0c19d0a81132e0ce84ca8a6f067429b4525833a14920d2c19d03490c6e192831a8dd70c7c4304681835621722e5c83704fe21122aac87f0e1620da120c24110d90ea61d383a915b50536188814c8437331c090821a867b13bc1d281050b950aee39587ad0fc906764f181cd03c6067415d8ca90aaa14d4207819d19961baa160c997089630fa0d1c2630d0106766ab89d505760cb40ce85550a6a068a0cec2bb033a12f41968a0a857f24ec3e7425b86c6096a15dca03129a278c0e681e313de09441608719007611fc2f689fd180616b421b825113de0a7c3fc8311057e0aec6a3869d0d82104419e89f904cd0cf665b80450679253615f82bb1a8e20ba160c2c113b52376081811e8c2b14ac30a481d876e2072458c35f17e920c61fe8160903b0b24010899088430b34210474d8e9a2b62283c831103a079c40244a7844e0aca1cac4c704190b5667a8447094d09d61b48dd082372a6404d8359173a046c56b804d16de310c2e186fd064e1c4c5c78b95073a0b542d9863d04e90b562368d6884eb062470682d5006d046e04d83591afa046c5b78b95171e0c9c37e82ec823735f41d5809b171e0ff41ab811b020600da12dc6fd0bea00440098394814311c430788dc813702845c0835b16a20d640258a0304ea2e542af86bb06220c9c04d8ad7030e38a412d81090a0d026e52b809b16dd09d65ce847106b231e4188827515ae22c41d5894d14ae1a0601e842519f21a042da494d86b231e40408dd084eb061c5018274929309a40ef47cb881a0d5a283c64701810e36131846d09de0e941c6860f0cb2141a050c7cb1531008e01180a085a30b446a549178582245a061c2c101850d1e04083468e6f06b439b416d82f20b040b6476b85b61daa10ec1c1043904f64c9813c87470d841d140a1803202823b3c4750ecd1d862338760928b0b0413a494384fa32c24a0c04d176524ee0d481ab0f091fee3fd8b9e927300cc01e8a1e92670c945264031874a00c247cc1b118ea23e2498c1b9045d24be133816b1a0d12a6251835f0951249e691860091a3017c1158d1a912b094c59e47d9942a225454c47cb86be2e02382c32314a517f60708278827f04fc13b45598b7a17f219ec9e31ac604bc09682510202156459e833d141d156602089e3074223444f542c18ab20b0450543cb830e0da472241a3834615544fe888b19960ca41e543798e0a28ba119c53f046632b21bbc7d9180e1f2a10dc37704360de2492c20f03c5140e56583a516e5093e0888503049e09cc2b6491584ca2452491c1290db5246e01c81fd1a711a3e0d58808812f1a3c04b491989de365a48bc18704e9245608681c101fe05ec5dc491385fe197a486c90d0855110e01c825f11ca110c62e491188ea00cc6a7490d97fa01d2018c03104c626ca485c04700be0ca40414909951e09e2218c46b1b920c7421845d781ea175a1b2c3650269241e6da8d9892070f3c4d6888a91ff20744108285105913a606f84e891f306cc076424f8056076c127428d88e20a32396c2ed05de111c39641d983b208ba477c22f11d308540f148e784fa334a059c039016635a2472c47504be34340e448dd8cb234f23d6c7ad12490fe616883f8833723740cd46d3830e1b4a1becdb503c5066e1f2830103360df246ec3010aa20f946f248d9894a07c246aca6903fe29ca226cde108991d9623a87648a0b16cc31e850519de13bc59a48d184d635c217ac909192a23e2012cbb7004902be01c82f5015d22f60198d3280cf0efc03344d9898e1362458cad704c62e7244cc89906d5229e0498ca69087210c54c489b86160f94187489982421fb2421c843173505165cf82031539019e0338144912b0c74546486588fe0752431c20315fd21262878266895311c425483d884db09b4186484381122e02420c39704cd206e0de80690055204e5b88a590b062e6a3fdc1ff163d1f7e4988c4512291b5632f81e28d2f0a6434b8e10860b2e6c5ce8b8f15ae0c1458d43318daa0cc2386c4c7076103660e480d90e191f765cd81ff1635092e0ff8a80836706cc12588668fab19fc3f647d3922e241c48c815b12190af654e826314d9092e0d88784848f091c12540c3818a012406140e7811e039a00dc00f00360af23e7cdb30fdd14f629e81de8bdb14bc2f646818b02002403944ab88d639cc24d433783c20cda00bcc1f002d096e08589a68113080c044421b8956086a0e7c25b039d13061888680830306f40c043038982130c31b42bd86060af210ec24304391f166e681a119911f0e06f8bd28f5b02a43d647af83ae08ba3d4c0a712051e9e05587948437086c70b479f9276240c4b6896f0ed21eea3cec1d707a11e665828b428ef707845a245ef8a5617ba3bcc83f0eef39e4359c52d0a5e2e72279c6b316a1117622e84f28eeb07740f1477386661dc669081e28edf29c455383a5153d1db601e803914d9187e5298b6b0c3e2e3a3afc90f17ae1d7a1e3c10f078d1dae5f3845687c7004c6f442bd81be0df2123c2bd048d090644283e3111104f66c48d63027901ee120807a8ecf13c412c87659a1a07120cdc19b0979005e00a80c1002d1d8e55f8ad70646287a0a8c941128a25640ad8956825304a40a844e58aba1392380c70106651d86294850082e305c4393475f8cbe2d5c690475d876e0e5a3adc3b701c1))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac3f242b7856e21c21b8c7f30f4e1f921b6c16f02f606921a2c92311aa07f455c43438d760c3602580e517c62f7c0c58e43018a03a4115830d0d7e0e34409430d889e03ec079804b054e078c127826681cb0c340728b91064e0032186c327076e1cb2072c32719520c9c63c800d01ca0db4176844705de003c18683b717260ef42e18bab152a0d0c5be83730a490d0e10183450c0216dc493854915bd0d060ff8730852f0a5c21187eb09221c34379427b84be2252126c84714761fd417782ed0dfa0ffc009844b1c2903be06680ef178a3252124ca6d157e0d8456c413b9c4a09ea05fc299196a024c1248459068609346eb8719002604ec32380be856f10643f842a9809214dc40d4213835e20220dac8fb101d06ce578830f090e17f20c7cb8d17320e9456a417798fe14d20a1c2b102850546441801f1101050e15781430b8e104c378840d0a760f3c49b82a9188a1a642b4401b881a050c2e3822105620aa40bb8081132a14ec1e78e03126e1054157841302a2006c1c441518f561bc40a88c4510ba0dc425987d282a3054432585a7111d054626384c502a2209a0bbc4130d3a14ec0a1c415055e104c0a181b305520ac439c817f0f261bb40558177044623fc64281410bc6330446f80ab036632142c585c5019a0d0415b854718a625fa0bbc2af0562104c0a18739083a08bc3ce840d083e104c15782b10e7231140bb82b105520abc0a1841d0f5e09e41178671082605fc376879301561e7434183ef031606243b74177855e0ac437682a9083a104c0c4818b031d050e15882af0442104c39c817f0dda06d420e82a9081a062c0c48177120631140c78525042613841f78143084e1cac388418f92061a0c39c851f07de1f3c12e886b12c2259c0c78968883f301c747413f83b604fa05ac6dd027602d220ec2af056220ba14bc82d103e20820f3c14903ce0a5a20dc47f1071106608e8834879714ec44941a388ce068a1c9c529007a098c2128d290b66110431e85708723128c091417180b2016c0b8401980321cba1c6c837100a12cc41e43898aa614f40f140e780c2039a1aec35d06420c7c532435d96c20c9452140f79b6a010c68d8dd501ee15021adc8010fde0a143f44343842207ca1a0c0cd11f1084e1098e4085f7249468f4017802e13e2171c01717a1066e00b8576830f005c31c40c980b632ea03bc3cf00ee1b8a060c12f08260abc36283ee81430f3c29d8cca807f07fc6e4403580aa339200bc343141a277400b803513f600fc4f883ad072500fe506834313ba005c025836905de281401f835d13c100fe20f83ab13fe1aec19389d713ea366c4bb403587420e944f883cb13c1005e1a189dd1412283400b89f1006a27ec1c486110bee185c2db83690096106c1778311071a281417d89e113ea061c1948e0d13ae34c44f440358686277400b89f106d2012c20f841b083a106412d85f505de113c01a89c913a2273c1c884e8806b005c4f8834313ba0da40258a0505de283420f841d006a271c1f28455131227fa01acbdf06d2012c177819b12b230f406083ff022606dc2134017941a2824236834313ba106c02080a113f6005c17185eb179e0d044fb836712c5005e05089fb06b20d6c4fb83fd1062344c4f3845903fe306c4f085a5024a0c442da85f1002e00fc1ad89f71a2611641ac8d66802f0d6c4fb8d1308a20d641fe8c050192036c40e82eb13fe05d401a801713ad028620d8389071a02844f08259025627a201fc15f030e278401f87cb13d1005e1ac835b13ee03e400b435d8686245c4ee42c1864e0b021a1ca0d141211bc4fd834313fe080c2c489f106c20d744f0810f12b627dc1c382c913d20edc12c89f50bfe0f521aec46f13f6028c20d82db075a0d741fe888c868716244f883a7007611b41b082e30be616dc05183cf068627dc23789fb17ee096422d458988de27ec12d89f7083e0d1430085b70b120d7c23789fb0072080c2a48bf71a2225044f0446f88de27c44ad89f70bf627fc1ce83890c2e16dc2a48bf713c2094455945fb86c617ea4adc41f12b517ee35d8a05001a275c1888327116a17ec4fa446f807611ba4b1c3fd13852506128815f1281256e2368203177d11be1b0846e888714ac22148b5840637222ffc31514090d0e4ee89f113fe11cc1d3834286bb27744fb89f108e60eb41a1c35d068617fc68c445b870e27a21c9c8b513c10d061ad8340846f09ac129823681830e4c61e840901810f7e0a3845b07bd1c7638e8aec92b334ac1c9495781362e6a423ca3b0fea343c17747f5947600343fa48398a56350c219427f908e09fc41c494d87ca337a091c4710245085e10b822e927714ac47249238406235206ccc0301b11f3e572820314e11eb645680331a691cae389852b02891c7653b836115fd06760ce89228db7067436d4097833a025a2c7c19d0b1d093e0ce824e8da7067436945d7833a175a10cc19d043109b60ce826c8b1b06742c64129833a04a20b8c19d02e105f60ce817c89eb067427a4719833a1c72088c19d0221145e0ce851682eb06740ba43cd833a0f32345c19d0d150a6e0ce829a8dbb067436e468d833a1a32354c19d0d5118260ce86088c8f0674323437b833a0dea2bdc19d0af515e60ce85788adb06742b64567833a159a2adc19d0ab5109e0ce842689ef067427b454f833a) (ReplayFast.packedGroup 6 0x1e404f815f012e10442048db506a2056406e8c25030e305405940978626067404b83cf02b2057c0f782b1120907be6228d0b1201017602e81c7812e01e4117418797022d9c18a8b4880bb28ec0f0805d040e027c03c8a3b062206746128419039216b42da8bb70be2061c5b78b4315e62f2c0278cbb0e0e1dac6dd418783a62bf418a8aec81bb027c348405d8622017418980dd0f3a0fc20acc09f078d037604b809f07a50176188807914760f8c02e845702b2146470187c480bb32ec022805d1c0603720acc19d062201e451d83e3007a07842908207013e1a1c6128159039216b42de8bb703a62dbc5468dc503fa07ac0e8828f04d6380c2bd8716812f0674188807914760f8c04b85210586027c15681e1184a10640e485b30ba60a24134815904d61c5c701824682b32bf45768d4115e5025e03c8a3b0622025c0b88cba812f309422b8d9d0b6a17c412e8097055a20fa04bcdbb013e025c29585f8813f0c4451d807901ed02763378cba812f36ec3b584f280f30c4c51d831101f203d407e8079012e0dac04e81bf013e0fb461983cc813b03a451d80f907be025e04b8a3b043601e436880f9071e14846128419013a17e460a867f06a21fb434383fd038e36ec2d685b504be17c40c3815907f211f45a14187969a2a5416e865c813b28ec10d80f901d2027425c83d6813b28ec07c80790da20e3c29080e906260f3c0ce8843030e080c04e4187844e1b9a04bca3b00f21b4407c838f0a4203a40428097030e067612f8dba830f30541a58843013b0f545424097862228ec07c822b043601e420c8c2503c2088404286d101d20c4c1e78339013a12e42eb87ed0d0e0f5c40c81c7094a17e438e848f09ba137c2d685bd03de07c415c83ed07a20eec40b82cb1bf618dc314853f0c06061c13882f480f328ec10d80fd044e0e6c22a8079012e171c141409780f228ec10d82270736115407c80fd182a0f9c2e3809680f328ec10d8227073611541ff81e101f203f4110807900fa03d41fb848d182a109c1f381bf0b1a06740b543e7947603e41f3448d84360ffc203835087ff28ec07c821b0d7a0d641f3c0e907ad0f7e1ac83d7984a1a1c6bb869087ab3504546421b947603e410d87ed044e26640f083130622380c365842287a7108c1e3c6870db207f438d439b947603e41c7831306220fc41e383d306d61af41cd43d394661b021e3c31306220fc451d80f9182a19fc1cdc70313e50e3e18883f50625092e5cf820304950dee0f986a71a410dc63bb89b916010dbe23f847d15ed0a5e11582970d8104e60868cc281ab0dc406a8138861b0f545a9402180420f1a17ccdbf0919093e208812e843309541ff414786d20c32089c4670c29008e107821880230044011401b8226051a00cc22b0035003e0078018833b06741bd41c18382093a175c35f0e890a0e04c858e849b0ea434f422588d608920a8cd2f0855051e1e186a505d504e63d487ba81ab03541b8413386e61ec405687a281ab0dcc05687a4819f37fc60b836e80a704cc436814710ba014c44280cf1889014e406814710ba035444384130fe6315c2f2813908261fcc029814b080e220a029c14710ba035444384130fe6315c2f285a10d0221fc618883700a60f3c66f405380a6051c42e8151071e222414188450a3e14920a8c053028e217406a888708261fcc62b85e10c3621fc0998cdf080e0fc40a88553108904ce06a8887028e217409984130fe6315c2f285a10bb609344a684071102220c43f839b0cc620dc1538852849b20340a3885d01aa221c09984130fe6315c2f281398f12029c6074133910a04e444480d5110e051c42e81430fe6315c2f28631026621fa0a3c0d5110e089c3c482af0fe6203410f8825146a0a8c4294139828604e471a8885044e301c42e41398272214c3f980d5110e1e2412684070546220c42e880d0296159459841398272051a126c14710a62214151885d188a09061e7853a828f050c3f98885051e0354443880d189a1e242538885055a145c42e8147188904e620388830fe638d447e8789029203544438139106e0ab442e85651662203209cc87f0fe609443858cb3025e03ae12a8ada81ab08a407580d507be0bea075c0eb01aa221409c83cf0a660f5a09cc0d505f503ae06a888510ba090462240d581aa08ac3c48223101a104c28a40d581d631fc06a40eb88aa2204436867310fa03ac28c884510fe0f4c09c8223104903ae29c8455110221b4339887d05f208ac3c4824d04461ccc306880d07ce36f42c980eb014e13821f3c3e70ce6159a270c4130fe50bee4428c4510b90936270824d0a760f3c1a1832d07d6078c2e382a7055a0bec3a544e1849a1384196853a89c3093429d83cf09c22154113821f0452078c2448d450d7e1e7a270c4e1009a330c60c81091396109a270c6bf106d093629d86650a7603941f38ca9049a21b2262ca950c3e121e1018b9088df024c728446d88ea11c45cf445b8f322bb2142c869107a0a1445144278b96217220fc1bb03491076349866d158e0eac5b24419808200e454241e78b8a17540f3430b86160fa418743f78a32142a046c3f70119105649b865e881b15842ae891c87ff10dc5db826b17aa002443241a387560c940d143ef84be14ac6fc438d8eb60edc6908d4917ad05660208158871313ec3e143738152)) (q (ReplayFast.packedGroup 6 0xf3c4458189038e24c2004c40f188500161e7804d0012265c62183350312103c0024009837a0f3c0268009066a008417780a1082204b2004c449037a0f3c0268069001206e40c48e0d1ac6362457882ff0626249436181b908920134172830106a6134c39f87ed126a24a43f287b1123e24b419d80b280130f3c0028185001204c41528e1b0ca61fb2004c10d024e09c2002ce0d025a2bc417f810902160c4c474821f083d00060058001000a2bfc0028b01079e14ec57e852904be20fc1328aeb09e2078c004804d002e0e7457c81891ac5005e12f8afd093e144c1018dc5008629da004c00515fa0c94515831915e6017c1888b010a520f3c026853b04be20fc1328009021e265c1d2801b089e055c2eb890a8013097c1928a2b062214a457c839d004a00e400b8a76800b0f3c004846b009e0944132853b0eee078c0028b3d04d600a41b8831106322dcc484884c80532cf413584ed0052043c61e83d1109900161e7877704ca0944235804d000a13b427784f116762cd40878c3d01160c4418c82f3165a111c227859507860f0406f836d0279022e128847f095637cc0ff82030b722c1c541820701f21ac2002c3cf0eee1d8423f86590cc2196c5db85b70ade03640e28497000a00e45e68637040e07a425084b1163a364454d404f879e0214138400980121f743898093030a32f40f14009973a0f3c0278b3904ca0022027c189009e251454c404f973611d412c81c50b5a2edc27880a30072013c58d808b040e074c08d808d07222e02046c36300a5022e5cd812105d62e02027c039014607142d684a50842046c0914009973a14ec3bb8d848003002c0008b010116245c4cb85c306b22e7c2248a9d07b216b45db8437009e2c7c046828f053209ec59e826b046e002411a408d8a1207e2027c04f07b1022e16b8b988003002c000808584ca04e2000c00b009a00040c28d6300060a0c0f180438652005e07c890680070da41a140018016000424e800316722a0c59a852b0072005a001c271093a0954021852b107e2cac0018a7700720212021cafd15322e3c135810680070954295846709e226e413582190622173c2e18289049e152a000c00b04a2010c000803914ee2a0c54c826b000616ec432404388ea09440e485af0ade010c59c8aeb150617bc18885c306b2110c59d404384a211d40e485ad00860944042c475039216b421b8bb7010a2bf41358613160a2e3c1608b6e810b13c449d4043972a086457d402588ea14140e4400b96a600945428419040602140058b0b12420a640218b26810b2d2460a839080872d4c0128a8507b216b45db8b5100162c2c0908619040e2bb423f8d8a804b002c585802504a202fc1298b26804b002c585804316a228f445685ad176e00942568459089211443928b55010a022c48b8abe81172d5451e8b5103462d3c22c840b0a4a00c41dc8b4c810b062c0058b0b01261c945a881bf1ba202e472380e90e422afc2c181a316862d3c18783bd0a4900960058b0b1b2217a4012404380162c2c07c80430a3500961038186802f13bc472400b96a600940ff847100162a1420c85988017245c01284a503fe11c455f803d010a28f412e81cb0b5a16d42d985b10b7a165c2c085d30c92188c0f881ed000e002c068808b19ca01bc08f81a9002e03b42c585910b8a195425a88bf072a09bc1454085957e00f401284a503fe11c412e81cb0b5a16f431181f1150a002c0428cbd02be0bc2012c1ff08e20a3c012808d022e2d34683826916aa2afc09285b30ba6097c279828a822f2d5455f81250b6618f412f83cc809f16c4324833e804b2c9c0468abf007a07fc12b8025150a0a4c14784a513da2d54278818b04ce013c159408d804a245c542404f88e2072c2d682ad03fa1d5c3778303009d00965aa8025164e02344bd8abe809f148c293852b05c500960438039094a07fc238825909e2072c31985ad0b6e081c21b802505962d342d582d10c26254c23d804f12922bb2012c259011a2afc01c81ff08e2072c0c481cf021e16d42c38633040e0a4411880a3051e07bc0b281a70352246c1ac8c1507fa045c54382c9082e114c57884bd0ab625cc40e802483df00e40ff82590c6613c4252859f0c9a11c40e585b30c7a07f4280852b03dd073e0ff87e4811b11c40ff84a50072021c131863307a6081c09285ad179e028c0e78b27070e0d5c5a48c150119073e09285b70b6a16b43508263086e040c5ea826909e215cc2d581cf009e11ec0ef8aec87a704942d9863d04c6356c5a643cd89e624621e3c20314b10eee0568052874b1bec5e0439b890a078a1c7c4410a010d7e5ce8b8f074a2b5a1a5c31d0f590c5613382a11a0d0c4e0f182211a410bd62818b6a85072db459b8b8d17322bec12a85cc84e314ec3bb827b107d06764a3819d16aa0eac55f426d840e36e2123ca8d16e20d7c5b3421b87ba22420fec4710dc100960128b5283df131c2ae84e6804b28f45768b27006609ac129802508b5071e06d81b70da61b6c0228656833b0ea44a3418796a22bb44d88a3c82b3017c1364037950600dc59d40b3829602a46748d6f0b36151430e83fa812f078451d405d80ba331c33981c680bb017403c8a3b0622025c6da872309d5025e02e809702b2027c20c8687033a136c05987310da102ce03c80dd06e61dfa04bca3b0622) (q (ReplayFast.packedGroup 6 0x31fc04c832d045214d402b4099821e045c09183390016011c63f806b044608ac00a85390452015c19488030efe1bb4211821309a203bc04c8675101d048e005835909b600144ab846b00720ba42d7856f08723554297824701ca273208bc10f044600143f68713024207846098863000211fc091410f8446136c0028117021e1c4c0f0886308fe0b7c000812389b611ac101815115b1043e26d810f17361bdc25181211701043e235803905d216c42d786490ade360424c843f096e043a08bc4db000a1fb401c8117163a2c6c23582e9100e1bda08bc11706122e6a08bc46b1ad216c42d786490ade2fc46c0810f83c22bfa060c203172d00fe188805d10e613aa002c00508ee0b6c20c8a9d04be07242d7856f0b66174c01f8a991c0e170426a828b152e2a3413487711532381c08b403f807e2a5c00280c1021e0e9c54e410f800a2a5c50a83210d9a2a72060c03f152e001454c86eb14da011406081e114ed030600286eb14da14bc18f82db083237cc1298009150500fe0608521040e001423b82db083200fc5468a9909aa19ac31f8a15176e07840e98a76807f081c1108123142a001423b82db153238144928a7b15361fb4252803f117a15642d640c18182081c1108123043e001416d8a991c0a078c0eb86c3025a29b4140800505b62a6450a860703f6043c1db82c90e0104b650a800519fa0eb454e4123800a11dc0f0805f12fa2a6453b8a6d04ba367423f88c10b5a2a545db83b703a209ac09140c1840e001416d821f01820174092c0590e850306546800505b62a6419981e100fe29dc0e98bb70b5a10ac6b98a6d04a230640604117800a2a74239804104be10cc6a085ad0b662a3431e832b022e0b4c1db8a770432048e1cb8a82822f2a7400282db152a07ec6c34005800229b40028a97153a109415e83ab0b6618f4296843c800b2a1454c80050246094409c82bc800b2a74002827b022d048e54e8a99000a045e08b800114d90016188800114da10942d6860f150a098c23a85b30c7a0cf454a825b15262a6c16784a302461f6400283590d75048e24283b714ee0e5c23f8c8b15050016188800114da2a1454d84250b5a183c01e826308ea16cc31e833d152a096c54984a3059e2a343ec847d0c6e0e4427887ed15060a640024117807a045c54e8393152e2a14193803d180616cc31e85ad0c1e11ac19e8a9505aa0e6a064c05900ae208c40580cb10f6050c153885b1256113442880c90a5e150c6228875080e21da065c05710f1032642d8879031a214202cc6c303ae088402c81e301921b9202cc6c303ae048c11080cb03c6376c0238dbf027e01642a8823b19921b3c0fc40cb8d86075c457879d0d8608f443883f1187a032a091c6c303ae08841be40ab90461b0c3ce8429199e311442d405790b608ac3c381af024621b43618223104609a4339886f10161324066822b09b602ac642858b0b8a180c328820b05c2073402b848103aa07945db863f03c6358431d8d550661048e11581250f0e202c053812308221fc2091c85b024621dc6678c44824b216c3a1822b0d861e1c1118673104621bc63f8dcb019a1324405858b0b221714197865118a207342b082790476260a091c6730456216c3c386c30f3a208c1e881cd15e2250c47383cf10de23ec2e486310b2210bc6e5887706ae101443680ab1015047e054835a822f2a3454c83ef1539043618d8a470632295a085cd6b0386289c01c8a8882130cac29283bd02b1041e3e086ab1031040605488c681ff0e7c1ce8ada81db0c8c00540d181a2291450d83ab1481038637f83a90b51037e3ac83ad0ec503461d48740801b0d640358325001a0394123825b0fe900361ac89cd04b600345c640bf86c62e0a059cc1500a5028602783230e250236724888e81173784271404d84ce05ac35c869680871594206891e803711945ed828c800b07842e8400180160004010800500362e640268bc105de2e5c5ca87770a7611241ac825f107e099459b84f10086110c54b40438eca17a4394401b922e006a012c52b14ad006e00d8189132e111c02685c31c1a1c9c0978d8906f2077c10a821f0db6103c0dd401b83c2265c223804d04422454489801b0e4e04bc6c4837903bd006e0cc8197009a24540de817b01fe156c09389cb003500860058001002e0c9c1968ab304a20084559891704ca0944193832d0622013401280430fda083c0c48d89054e07ca027c3c71429010e23681c50b5a010c29584aa80872e6c52b8b6f167200cc16684f10c6e19e42528b810c322c6a014c71308fa1b1c5b84025804a1c4c3f6847d041e04845b88b6709522a32012c46d04a207142d68437004a0404158812c804b110423d826504a2009401b80290471009623d843f04ca0944012802984d200a40b7817b055618242ad8423042a0fa434640298e4e077c10a8221043e1b6c21183eb037500960128a591cd62cea012c4710e9212ea010ca5b16e60d2c5ce401b893a04bc6618d450a9e0dfc66982150a79005e00081e1001600040028b95172e119452a831117321ddc019825f122234a42d9863d071d00163598241000a0c441e781bd009a0bbc1ed8017021e00841b1875e802f0624096400984ca3062002c1e1079e090400283db066a222c0c48d890e4e0f6c070846300121124172801717ae101c1aa401781c2) (ReplayFast.packedGroup 6 0x94020c0810081009601c82270442295c0128a5b0132287c1c9814714a900960028a5914b6097c074802506b2022417b80651499009652d802514ae119401c805701ca291c23e849b1302191202bca5b004a14ec66f886b180e228201cc22700c600e402b880b04421dca031c03900ae0884031877308bd018e01c80570042018c03ec25100d31fe40054057810203e4002800b0442089c22f825100d21fe201cc03900ae002c128807d06b21fe203ec00b010203e40028221044e014c034c02106c2202c056807d00d20ac4495407d80fa0ac445d407d89b201a615888d680af00e4005805706b2304460480950172287c33b8a5a80c712cc52c405784a21fe201cc00b004200e452c805700c501960908a3080c7089c2e386ec80af12cc02787f91b1a097450f4039810220d403e86bf001209ea014c7ed024202ca010c22b103200a407c80050072227c0108409080a0eec3ff40218456206401480210072227c22a8897112203e400280fd01ea15e444e8383090d00e6115822710d200a4040887904363112014c03900520f3c66f822b10f2086c44f4039804200a41e78221066a078c2ef85531a4100a60108521045620640748029008e1f7401c83110872190c2c08074807308ac40c80290fda1f7402380390646157c0054039845621e2014c221005203cc07d81e30072019434540398442122401040298456206411081210042001401c80c1028a380c1c081e3005201a4245830a80531c4c23580291071011e3648a588043089c02b822b10320a1424880970042032c02382f304421fb409081bf000a0944074819911661c8413e809a808f03e409a804b06ca265405b82f90d6a154428e83f100c601b2010c09705b608ac248828505b2008402380fb01e6012c133823b047e070204dc2031025011e11588190e26011c0a24097801608ac24882851032088402b809b0196027c0de81e103ba076c04b8531014237640a680b5121e244c07d80f30c8e15b422e88b31c161c84088834d02b9027e11083d103c603e403c87ed02420d1a04dc08103c60c44005822b050a094404d8b9b1ae616bc2b7869b0871026e115881904420204199809f009e07fc079809b1461027e1158819066e0f3c04083330922076c0de8775001608841428057013e00143f6819906c20484459872106d6226c17d409f810208ac40c833303b606f4188822101f603cc05a809b0fba027c3a68049055204ac29b8d63012a0e240d9409f81d2243204dc09306f6229c3bd4057889208ac110805703ea0a9c1424057845620643ee87fb008f14ac4514041844e00fe0648742806b35fc407401b91c60e841d68ad2801b006c0068713003600341118c7f00ae1f7200dc229044608ac339800d173611c40bb880f0dda1dfc12884830b62192400d8803042603bc6a6860a803700345cd84db0672255c5fa400d8446010400280350136136c00d87ed00720a340208005006a011c235801b0fda35a42d7856f001600fc26d843f094a126451883110862003204dc041000a11ac00d87ed1ad216c4324803509b610ea020c9170082006c115809b0e9a1fec13a86770015026e020822b04ea37441e4800a8083006c020822b04e9010604d809f06222344020409b813e0c44115898b04be1d62020c00b008200d411584db00e20d041ac8dd0803731fc00d80578996364200dc03509b6001401f80470406002c00d812100ad01b60868e6280af011c26d846b006a00141018d690b621924458800b007e2934036843100ae2d9a036c93316fd015e10184db01ca0d6421d403580ae00d40008ad8806b026c52c806d01ba015c005846b006a045c57f409b80da015c0f080010d361afc1308afe80db015c23584db00022b6401e806d14b207845cf841b15fd01b602b846b00022b6412e80dd001601ac6f380b1000a026c03640b182360372036c0e506b20d8c5c180b100da02fc0828103021d02fe37c80be81bb2e5c02b846b09b6048c52c80dd1295048e5cb805708d6136c0f08aff0a5e11fc24b80dd8c8a16dc000808280af136c0238057172e0c7c430852f15b210e432285b71b1e35d202bc057008e08ac06e81e300be0cac68d40dd81ba0c8c0f08a5881bb010426d8b9f0d36199a02bcb7108fa0b6c02380a301ba0104235822b09b605442348ad906b20c1a01ac46b00ae00d45b84057864e015a08dc06b0646051c005411788fe136c0a8409b8e2600fc02782db000200141018ad904ba00bc26d846b08560d2c2da85af16e2165c2b7894b172e026c0538b2311ba043e5c8875d1675026e002820305b6000456c825d007e013c1a58b7109b611ac21585af0ade252c5cb83270b6a160411187ed024222e443186d5121e0dec1a784cc81330b6c000401b800a0f642d7856f0b6219242d6856b08e200e400d843b096a295c1ac811b013610fc252805505fa19ec58d4047808e0b6c01f800503c602641c58b9e808f0b6c01f800503c6011c04cc31100ba015e339890e808f00e426d838b0cd22e6a01fc005007e00040f0804710c61c4c235872b08fe136c24b86450b6e015c041cd9d15b1015e1018004808f015c01f831118fe002c1158047013236fc041409998fe14d41148422807f015c16d803e80af136c002810f022e015c16d8477143235ac2d7856f1b02078438e40578016)))) (q (q (ReplayFast.packedGroup 6 0x13d4054808d000a0da44a28158815302a446788d311e2056c47640a9988a1a62046c0a7023600fe60380628073007c15882ad079e031400280fd020a1fcc60380a7007d007e00682ad079e206401c8817085a158c31a85e7058a202200cc01904521fdc15782c3079e087c077801f119602dc2d18971120a28d449e401f879e0434216862b0c5e16740a087e9100a058c05a401987d20f3c0a185c7011a006401c86f1085a3114316862b0176259c462895f0c36167400f816912d202a42058426811b02346228db082f7103c17640ef9c3e212c72480ef0ed21ada021c4db008505de18887f482e30d141d6824a82df17e40058323181105ae00587590eaa0e84382416782e204d2084c10900b90596393813482671d44356409b82661fcc49480a70135056600d800a82af0ae4066819a820f104c0624007800e041a0aac0071bb50276003809c8267001c0994151800e11ba06ac00701a9053600388ea81ef001c07b40e7800e039a0a3c007042d051600382ba827f001c15f413d800e09d209cc0070f5d04de0038376826b001c65d4131800e3942096c00711dd04ae003890a8253001c0ec4123800e1442061c007018504860038736802b005422e411b800e100208bc0150251045600381f6821f001c3a3410d800e1cd2082c0070ea5040e003873a81fb001c39e40fb800e04da07cc0070c0903d60038c3881e7001c0c140f1800e146a077c0070c8103a6003879281bb001c6e840db800e36d2069c01508c1031600380c48197001c11740c1800e1e2a05fc0070f2102f600387b48177001c3db40b9800e1ee205bc0070f7d02d600387828057005401540b3800e1dfa058c0070f8d02be00387b28143001c3f0409f800e1f6a04dc0070fad025e00387c0812b001c3e8408b800e1e02044c0070f75020e00387948103001c3c74079800e1e5a03ac0070f4101c6003877c80df001c3d14065800e1f8a031c0070f09015e00387cc809f001c3cd403f800e1f22014c0070f790096003878c802b001c00a4021801a21e200cc27f0ad1003e12483ad1441001e01481e30442001c61280e90032003c0128a67000e3094014822103c600fc010400f80f2003c690403f81f603cc0058359016e02ec01f831100f2122c489881b022a060201fc0e90aae0092010c02100a612cc003800b005203a452c8b9b0646245c4868ad88033006401481e3039a089c1108007184a002c0028a13007e013c20786570faa014a027c0070052078c0278019044e088401085bf00ae208443384c70c4d015e003802903c6013c00c82210042015c26c87e6809f00140058361009e014a02bc0210aca00a40038a13000a078c110800b015a06ac62b80530bca103c318804f09b2022c6338829098617b45af404f8b0a18641b5403f804203a440188090fca00fc2638c7d18aa0d841008ca50bb900fe34787e48073050c2df40078442001c01c803f0fda200a01fc039000e00a40f181cd044e1fb44048143004200a43f28c0718ae205c2ee86570b8a06d201cc0070442026401c803f009b050c61b40398052200c3a680470fba00e4020c32502361ca201fc0a3000e00a40f181cd01320084263803f0bca17742d085c5041a06440c980d30082050c0b387e4808300a449c80e90e9a011c3ee806f0afe16bc215403f8042131c0258007044e00a40f18099008217242e286310c9e00fa020c021098e03ec07981cd005224e407488fb041a06440698041008e1f74312806f08d631542bf885f109e16bc1c08e6f02aa020c40d84b3016e014a020c02118aa202201fc227004200fc404814318ae1f9201fc227004200fc0208c5511e6014c05e840f0b7d01060a187ee807f001c3ee80fb044e00a40f182210042315c33e8609091221ac2ae852f16be1ca4433840f0685001e01481e3039a089c11080990042079430c8041098e08242e285dd0c9e00fc0148939000a013400380e915b20a1c56840078042131c0038b9b09ca3a2c12e8224800f001401080e904ba11c410186d71012001c62b80ae809b00a40748a1f14b2293412e8088808300a40f18227044202644018821008206640cb80050e26013c010804d064a1254622882d105206dc1d985530d510136235880301d201d42bf85af0406020a020c02903c6088401fc04b01e603ec0498d9119fe114414e8180807303a44868024801f0c4403c800f082a00a40f1400f862200a429883f5062200a42988a2900520c4403c827d01b6253c0788221194e01c40078e330eb2078c36a847904be244c29284cf097e135c122850680530204014822d007e00a4040803900f222a429a403f80d60092014c06b004a03e41108041007e002c014880d05ba204201fc40f03c200640208081044e00fc03c80f9044201342118899052d013611080f90082020407483d1199e0fcc1a38121114901060268039044e00642df80f9010208ac02087390dda0a1400281e104420f4447f8ccf04061c7a020c251009a09a402b8039044e00642df804101f20b6c040802100021db400281e107a2333c5ca8afb091e124c24a81c90b5a16cc5db85d303a20a2462284d90406205a026c22701f220bc211822105b600040264057856a00e6040840f1951009601280810072089c11080f905b6000402b80630b8e117c026c04d0fd9018e040880a80af) (ReplayFast.packedGroup 6 0x11c02680f717ae00c4036804b0422024c0a8801d02e9011e10f80210a420492020c00f1a2a0086010800f045900fe1ae86a2807703b45cd40318fba011c02087ec8043008c07b81430042001400780f5180e015c4704021843e003c01882af004202840378563055a0a8c00380b1029201ec04f4021801e0abc4168031004223d451a82a313190086010800f055e20b4018876907ba06c41518987029a31ca018c0ef02020abc03280cd0076034c567858b03ce0a8c0ac4021801e050c01180210a76059435f8018804700540f14021938202540d880210ac6302c6488951043e02540d880210ac6302c64880aa802b005410780a90546008a00ac7ed0316245c0188003018a0d640f08015025a051c01f84c100a100c600a80a903c204b40a3803f0a7600c409e84c1066e0162018c53b027220ba00ac1e1014600fc10f80c705460b1c0278053033e068403080e7011e122402a81dd00c60dd42678031026201741998479002a04ec53e8403001e0fc428780d68063031c0184063855e031c02784f7021e0ed202ac2a31a760ebc155810f0af5014e063804f058e0a8c10f8053034a09cc1d7817c80a7031c02782c702220a8c048817302ba102c062404f84ce2e24003403f803e0d9c30c87ec80630aac017401f803e014a017c6bf000d009e0138b9e8053007c0298025001e046c0d881830816301c07e80e9055e0a8c156810502b6001c097818101d632ca00fc143003e00960078081007e03040078081017e050c038856300520094222862b0b3a052c0908c31055a001a014c00f0166050c03880bf0102102c02983b1180e131c031821f0115001e007800680270abc3f24007900a00a4018804f00260a8c01880bd000e00bc067883a8053004c151883b000e158c0178c4d017a00a40a48543088a18a42ea8c8100a9013e2058088806320ec0038c4d005d001e017883b0026087c09b8097019a057c00381ad190a162c15181e702c500be0178013055e05a2017c013009e004c15780130546230c0178031119100be00982a3118601cc20580d518e600ba039c013107606c40274055843e02ba027c2af010500c60a7802f843e22da009c83b180e20ca007c40f009e00bc341802f001e013c209812f080e004c1ab8779025e2e22017c00f0a75004e0c7812f01fe1c3c569400f8026013c209812f00f2014c062800f0015004e009804f082604bc0298003000a101c017835712b22e241f28072805f000c002804f082604bc0178bab01ca004c03c805306be0bd403f80310c42287a018c2cd00aa00c445a80cb040616b41c280a51c5d01fe1668005098a2e445298b9309fa032a018cad9173e00c45c8401380f2014c017831105ba002c0bd82ef01ca112c0098177080e0e6203cc107082605140024075886a0e8c005402f805e013c209812f007900be027841312aa00bc0dc853b000a021c0bf402f8826101c027809d12aa001403a802f15b22b5c2218ada80eb1aec06d809d12aa3054124835106aa0adc2678108809f103c20980c5080e0ab4029804f000a0dcc059404f827e031402780a917ae05843f6404f800a02b41b98079009e0a5403a407b823a0f1202bc057021a313448f403d805a1ddc35f802d062201ec01e807f01c213fc5ad407f95861afc6948df301b211040f085b315621a54581403d80f600b4188832917322e545b68ad5007a0fba03dc07b014e00b4236853b00fe1afc41f82ad03c20ca456d83110152081c5658aaf0b720fba03fc0a715ad01ee0538adb0d7e00b429d883f04ce11b4188807f00f613fc562407b907e0c4469f8ac703c22ab423f8df309561a242dc81ff040e01ec55a407f805a11e435f853b107e099c560884900fe07841e885d1062a24bc10e80a8814f1afc0168311007a02e405380e11be6078455840a787560c4419480a7173902e601683ca814f02e41c981e106dd00ee06980a700c900b6016832d00760dac01d802d065a0c441ac800b0aea1fe412887ed156614345c4403b922e01fc0168359065a0c44005857501e2055a016c0dd00a60784196832b0016001401d831102d60d8434d85f9005a1c720abc157001505ae1ac816b01ba1fb20b5c3590dd230540498bf282af1fe412e874c828305ac14f40c7855e2512013cad917222e6c0138a5880a31afc034402f881e1552006c563088a18bc32681410c5217542e28635029606c426380cd02ae0e546168add018e33b4592805108fe11940174007801a001a0c1c00d1121060600686ae828f00340a34139801a04e2096c00d025904a600681288247003409140bf801a02fa0b4c00d1199058e006896482b7003442c4159801a263a09bc00d127d047e006882a8237003444f4097801a025a03ac00d00e9043600689ae820b00343ff4101801a2572032c00d00c903f6006889c81df00344e940e9801a21a2069c00d11ed032e101847d08ca22d421884af0b5902ee0698276817300f42978c8e816f094400c853a816b03140ba83bf0da9021e08f80e880f7024c03d8cfe80e7040405c402f894a021c0178073040a15f42de863704662362054c00d0195007e1b98359003d0236006881880730c8437a401f818a001200cc22d079e006415682b1003e00e409b800d1122223c6228c4d11b500e600c801f054e0ac415683e9079e171c70180390816)) (q (ReplayFast.packedGroup 5 0x40f1868502de122c4898dd9042a05b44a240138022001400382510002078c00a830d000a004401d4005802e0d6400488ab0026001200bc0130022005a009c0190022004a002c01100160e2c00240198002078c00a80090022000c48b80190bf2288401b852b0ecd0066003801104a201a400081e3000e0044128831100ba0b4c0a0800a802f01f4003401181320022007c001007d0026001804e800f2acc01740038006001c00480850d7d000e00180010a76078c156800d802a00c2001c2ad001a00040f1826504a202a4094800f054a341c0008009124a000c0f18015040e000400280270c662adc58f8c35162d003e0008009124a081c0968003079e09440f1801508da07142da858104ca005c193800f000a040c37382e70fbe006408c8357002200aa00cc003000a00046dc802706be0bd431985d9156d005e0008925040e0004004800303c60054128846d038a16b42de8265002e0a3c121801908460004096845501e60a6a00cc3cf002a000436f8db9000a07ac58d8ab7163e0c7461a8b0f071a2c5a00bc00900060f3c13282510002341c0078019019203e4002802700360c141b98442801b00040f182ad027100264bd8009001a004e0008530801b0034004c00b001200040f180150aea0d6406e400d8012002c00080230d7e001c06f8c9306b203141558001025a0c4400080df188e0a7c1ac80b480131afc006800b0026005c01c800909fd005e0ce829e802700040688c09053d00360008023001a002c3fc8153182a0e1c03a400d800e002c006800101be17e414f400d8002008c191816f00022c441a48841076e39d46ef8316801309341c5841c800300040098045003a005c0f0800d000e0a0400481950175007600b802d0a75005e0b38013805e000600f835904a2000418887f9005a005c0094001802604d402f835904a2000416d801c802700f400780128043002c00ec05d0ff1004e0098ca90026002c15880c5000a02dc08a809b028a0b741f082ad003a1b9a009c2ad003a02a4009806b0256055402d8cc700ee02dc0468043016600d440b401b811a03e43a78c4501c6247a009c0db04a2013c07b801b043e0a840f9835900160a7c0b88012803703dc027801d00270d64005836b16220e1c00d400d843e003c023800d00260abc01087fc802700a401280470082158c2a6400d8052009400f8311102e1a84009840b001a2052023c8030246003c012811f105231343f340418362009200ec01d015100c609c8422804320a40148025146a0a8c42b401d8082008400e80310e2a14ac5cf8203026500c600e80210a5e14b4384401d81ee010402385310082) (q (ReplayFast.packedGroup 3 0x5400382510022042c2da85f1000a30246e3800a8013002400081e3000e094400280031226083c1364009802200140008c09000e09440104005802200040f1800900460014007833710150026006800900260d64003800103c6005c0248e430556049c061813900cd005e00382510022003400b801306b2001400c84ff182a288440e83a117210066001800103c60054003825116522d845b284f10a561d92006c0170012004c1ac80070002078c00a80190092390c155817901f604e4096811710160fa400640198066001c1288011184a07242d7856f002600142fc8a2102262dc200bc0090022004c00283110006) (ReplayFast.packedGroup 0 0x2000c48b804e80030024188800103c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19556 : (runProg 6 (evenMask 217) (s19556,get4 s19556 0) p19556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h28 h40 h76 h82 h84 h86 h88 h92 h94 h104 h106 h110 h116 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u125 := (R u126 (R u110 (R u94 Z3213 94) 110) 126)
  have u128 := (R u126 (R u110 (R u94 Z3219 94) 110) 126)
  have u122 := (R u126 (R u110 (R u94 Z3222 94) 110) 126)
  have u118 := (R u126 (R u110 (R u94 Z3223 94) 110) 126)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s19556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4919 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1086,(R (R Z6636 u40 40) u104 104),Z1086,Z1086⟩,Z2339,Z3670⟩,⟨⟨(R u84 Z186 84),(R (R Z5023 u12 12) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u28 Z1398 28),(R Z6945 u122 122),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u49 Z2610 49),Z3994⟩,⟨⟨Z406,(R Z5329 u86 86),Z406,Z406⟩,⟨Z1796,(R (R (R Z7382 u40 40) u104 104) u122 122),Z1796,Z1796⟩,(R Z2987 u62 62),(R Z4300 u86 86)⟩,⟨⟨(R u110 Z712 110),(R Z5665 u106 106),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z2083,(R (R (R Z7800 u40 40) u104 104) u116 116),Z2083,Z2083⟩,Z3357,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4955 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z6742,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,(R u127 (R u79 Z2437 79) 127),Z3738⟩,⟨⟨Z244,(R (R Z5052 u12 12) u76 76),Z244,Z244⟩,⟨(R u94 Z1527 94),(R Z7026 u122 122),(R u94 Z1527 94),(R u94 Z1527 94)⟩,Z2700,(R (R (R Z4059 u12 12) u76 76) u86 86)⟩,⟨⟨(R Z481 u12 12),(R Z5373 u86 86),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1833,(R Z7481 u118 118),Z1833,Z1833⟩,Z3071,Z4432⟩,⟨⟨(R u79 Z751 79),Z5728,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2144,(R Z7836 u122 122),Z2144,Z2144⟩,Z3456,Z4765⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4980 u12 12) u76 76),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1267,Z6843,Z1267,Z1267⟩,(R u49 Z2515 49),Z3794⟩,⟨⟨Z295,Z5100,Z295,Z295⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7131,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z2808 63),(R (R Z4098 u12 12) u76 76)⟩,⟨⟨(R u79 Z556 79),Z5435,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1892,Z7733,Z1892,Z1892⟩,(R u63 Z3139 63),Z4534⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5784,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2229,Z3528,Z4823⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5005 u12 12) u76 76) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z1304 28),(R Z6876 u118 118),(R u28 Z1304 28),(R u28 Z1304 28)⟩,(R u113 Z2540 113),Z3849⟩,⟨⟨(R u79 Z343 79),Z5146,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1736,(R Z7162 u122 122),Z1736,Z1736⟩,(R Z2880 u40 40),Z4170⟩,⟨⟨Z676,Z5521,Z676,Z676⟩,⟨Z1943,(R (R Z7766 u116 116) u118 118),Z1943,Z1943⟩,(R u63 Z3271 63),Z4640⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R (R Z6143 u40 40) u104 104),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,Z2256,Z3616,Z4899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4941 u12 12) u76 76) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1151 u24 24),(R (R (R Z6647 u40 40) u104 104) u118 118),(R Z1151 u24 24),(R Z1151 u24 24)⟩,(R u110 Z2378 110),Z3684⟩,⟨⟨(R u1 Z201 1),(R (R Z5027 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z6998 u116 116),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,(R u113 Z2635 113),Z4016⟩,⟨⟨(R u65 Z434 65),(R Z5344 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1813,(R Z7422 u122 122),Z1813,Z1813⟩,(R Z2991 u62 62),Z4340⟩,⟨⟨(R u110 (R u94 Z716 94) 110),Z5700,(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨Z2104,(R (R Z7815 u116 116) u118 118),Z2104,Z2104⟩,Z3380,(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4962 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z6747 u122 122),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,Z2454,Z3758⟩,⟨⟨Z262,(R Z5078 u86 86),Z262,Z262⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z7034 u116 116) u118 118),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u113 Z2738 113),(R (R Z4068 u12 12) u76 76)⟩,⟨⟨Z502,(R Z5388 u86 86),Z502,Z502⟩,⟨Z1848,(R Z7595 u118 118),Z1848,Z1848⟩,Z3085,Z4452⟩,⟨⟨(R u15 Z760 15),Z5741,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2151,(R (R (R Z7852 u116 116) u118 118) u122 122),Z2151,Z2151⟩,Z3465,(R Z4788 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4987 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1283,Z6851,Z1283,Z1283⟩,(R u113 Z2526 113),Z3813⟩,⟨⟨(R Z299 u86 86),Z5110,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1659,(R Z7136 u122 122),Z1659,Z1659⟩,(R u63 Z2826 63),(R (R Z4112 u12 12) u76 76)⟩,⟨⟨(R u15 Z621 15),(R Z5457 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1899,(R (R Z7741 u40 40) u104 104),Z1899,Z1899⟩,(R u63 Z3237 63),Z4592⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z5819 u106 106),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,Z2238,Z3542,Z4850⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5009 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1341,Z6886,Z1341,Z1341⟩,(R u49 Z2544 49),Z3866⟩,⟨⟨Z353,Z5161,Z353,Z353⟩,⟨Z1754,(R (R Z7172 u118 118) u122 122),Z1754,Z1754⟩,(R (R Z2885 u24 24) u40 40),Z4178⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z5537,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u110 Z1968 110),(R Z7774 u118 118),(R u110 Z1968 110),(R u110 Z1968 110)⟩,Z3317,Z4676⟩,⟨⟨Z1027,(R (R Z6423 u40 40) u104 104),Z1027,Z1027⟩,Z2276,Z3620,(R (R Z4907 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4945 u12 12) u76 76) u86 86) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1158 88),Z6713,(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u110 Z2389 110),Z3699⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5039 u12 12) u76 76) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1464,(R Z7007 u118 118),Z1464,Z1464⟩,Z2658,Z4028⟩,⟨⟨(R u65 Z446 65),(R Z5363 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1818,(R Z7458 u116 116),Z1818,Z1818⟩,(R u63 Z3024 63),Z4356⟩,⟨⟨(R u15 Z728 15),Z5708,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2122,(R (R (R Z7821 u40 40) u104 104) u118 118),Z2122,Z2122⟩,Z3397,(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4967 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1235,(R (R Z6786 u40 40) u104 104),Z1235,Z1235⟩,(R (R Z2478 u40 40) u46 46),Z3762⟩,⟨⟨Z270,(R Z5084 u86 86),Z270,Z270⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7063,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2757,(R (R Z4076 u12 12) u76 76)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5399 u86 86) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1866 u104 104),Z7607,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3092,Z4482⟩,⟨⟨(R u15 Z767 15),(R Z5754 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2191,Z3491,(R Z4797 u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4992 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1288,(R Z6861 u118 118),Z1288,Z1288⟩,(R u113 Z2530 113),Z3829⟩,⟨⟨(R u15 Z314 15),Z5127,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7145 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2847 127),(R Z4128 u86 86)⟩,⟨⟨(R u79 Z645 79),Z5471,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1919,(R (R (R Z7751 u40 40) u104 104) u116 116),Z1919,Z1919⟩,(R u127 Z3257 127),Z4608⟩,⟨⟨(R (R Z939 u17 17) u20 20),(R Z5843 u106 106),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,Z2243,Z3582,Z4866⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5014 u12 12) u76 76) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u28 Z1350 28),Z6896,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R u49 (R u18 Z2548 18) 49),Z3881⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5183,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1761,(R Z7361 u122 122),Z1761,Z1761⟩,(R u49 Z2921 49),(R Z4266 u86 86)⟩,⟨⟨(R u110 Z704 110),Z5581,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z2002 u40 40),(R (R (R Z7780 u40 40) u104 104) u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3324,Z4696⟩,⟨⟨(R Z1048 u17 17),(R (R Z6543 u40 40) u104 104),(R Z1048 u17 17),(R Z1048 u17 17)⟩,(R (R Z2292 u76 76) u106 106),Z3639,(R (R Z4911 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4949 u12 12) u76 76) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,(R Z6729 u118 118),Z1167,Z1167⟩,(R u63 (R u15 Z2411 15) 63),Z3718⟩,⟨⟨(R u65 Z233 65),(R (R Z5045 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1478 94),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R Z2670 u20 20),Z4036⟩,⟨⟨(R u65 Z452 65),(R Z5368 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1826,(R (R Z7469 u40 40) u104 104),Z1826,Z1826⟩,(R u127 Z3051 127),Z4378⟩,⟨⟨(R u79 Z743 79),Z5721,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2134 u106 106),(R (R (R Z7826 u40 40) u104 104) u122 122),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3420,Z4758⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R (R Z4972 u12 12) u76 76) u106 106),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1259 u17 17),(R Z6815 u116 116),(R Z1259 u17 17),(R Z1259 u17 17)⟩,(R u49 Z2509 49),Z3767⟩,⟨⟨Z284,Z5091,Z284,Z284⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7080 u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2777 u62 62),(R (R Z4086 u12 12) u76 76)⟩,⟨⟨(R u15 Z531 15),(R Z5413 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1871,(R (R (R Z7615 u40 40) u104 104) u116 116),Z1871,Z1871⟩,(R (R (R Z3122 u92 92) u116 116) u128 128),Z4498⟩,⟨⟨(R u79 Z794 79),(R Z5771 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2218,Z3498,Z4816⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4999 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z1297 18),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u18 Z1297 18),(R u18 Z1297 18)⟩,(R u113 Z2534 113),Z3842⟩,⟨⟨(R u79 Z331 79),Z5140,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2855,Z4156⟩,⟨⟨(R u79 Z659 79),Z5483,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1924,(R Z7758 u122 122),Z1924,Z1924⟩,(R u127 Z3261 127),Z4632⟩,⟨⟨(R u84 Z949 84),Z6043,(R u84 Z949 84),(R u84 Z949 84)⟩,Z2248,Z3595,(R Z4885 u106 106)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5018 u12 12) u76 76),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1389 u92 92),Z6933,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R (R (R Z2593 u82 82) u116 116) u118 118) u122 122),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u88 Z391 88),(R Z5314 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1770,(R (R Z7377 u40 40) u104 104),Z1770,Z1770⟩,(R u113 Z2958 113),(R (R Z4288 u86 86) u106 106)⟩,⟨⟨Z708,(R Z5656 u106 106),Z708,Z708⟩,⟨(R Z2025 u104 104),(R (R Z7794 u116 116) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3335,Z4716⟩,⟨⟨(R Z1074 u86 86),(R (R Z6630 u40 40) u104 104),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R Z2318 u46 46),Z3647,(R (R Z4915 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4937 u12 12) u76 76) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z1095 18),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u18 Z1095 18),(R u18 Z1095 18)⟩,(R Z2347 u125 125),Z3680⟩,⟨⟨(R Z189 u76 76),(R (R Z5024 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u28 Z1401 28),(R (R Z6964 u40 40) u104 104),(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u113 Z2632 113),Z4000⟩,⟨⟨(R u1 Z414 1),(R Z5331 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1798,(R Z7391 u122 122),Z1798,Z1798⟩,(R Z2988 u62 62),(R Z4302 u86 86)⟩,⟨⟨(R u110 (R u94 Z713 94) 110),Z5670,(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨Z2084,(R (R (R Z7801 u40 40) u104 104) u118 118),Z2084,Z2084⟩,Z3359,(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4956 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z6743,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3739⟩,⟨⟨Z247,(R (R Z5054 u12 12) u76 76),Z247,Z247⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z7028 u116 116),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,(R u49 Z2706 49),(R (R (R Z4060 u12 12) u76 76) u86 86)⟩,⟨⟨(R Z483 u12 12),(R Z5378 u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1834,(R (R Z7486 u116 116) u118 118),Z1834,Z1834⟩,(R u28 Z3075 28),Z4436⟩,⟨⟨(R u79 Z752 79),Z5730,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2145,(R (R Z7846 u116 116) u118 118),Z2145,Z2145⟩,Z3458,Z4766⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4981 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1268,(R Z6846 u118 118),Z1268,Z1268⟩,(R u49 Z2518 49),Z3799⟩,⟨⟨(R Z296 u86 86),Z5103,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1606,Z7132,Z1606,Z1606⟩,(R u63 Z2811 63),(R (R Z4100 u12 12) u76 76)⟩,⟨⟨(R u79 Z557 79),Z5445,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1893,(R (R Z7734 u40 40) u104 104),Z1893,Z1893⟩,(R u63 Z3140 63),Z4538⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R Z5797 u106 106),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,Z2230,Z3531,Z4834⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5006 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u18 Z1308 18),(R Z6877 u122 122),(R u18 Z1308 18),(R u18 Z1308 18)⟩,Z2541,Z3854⟩,⟨⟨(R u79 Z344 79),Z5148,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1737,(R Z7164 u116 116),Z1737,Z1737⟩,(R (R Z2882 u24 24) u40 40),Z4172⟩,⟨⟨(R Z693 u46 46),Z5528,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u110 Z1955 110),(R (R Z7767 u116 116) u122 122),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u63 Z3272 63),(R Z4652 u106 106)⟩,⟨⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R Z6266 u40 40) u104 104),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,Z2259,Z3617,Z4901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4942 u12 12) u76 76) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z6650 u40 40) u104 104) u122 122),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u126 (R u110 Z2382 110) 126),Z3686⟩,⟨⟨(R u1 Z211 1),(R (R (R Z5036 u12 12) u76 76) u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),(R Z7000 u122 122),(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,(R u113 Z2636 113),Z4018⟩,⟨⟨(R u65 Z437 65),(R Z5348 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1814,(R (R Z7446 u40 40) u104 104),Z1814,Z1814⟩,Z3018,(R Z4344 u106 106)⟩,⟨⟨(R u110 (R u94 Z717 94) 110),Z5702,(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨Z2107,(R (R Z7816 u116 116) u122 122),Z2107,Z2107⟩,Z3392,(R (R (R Z4744 u12 12) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4963 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z6772 u40 40) u104 104),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,(R (R Z2475 u40 40) u46 46),Z3759⟩,⟨⟨Z263,(R Z5080 u86 86),Z263,Z263⟩,⟨(R u94 Z1538 94),(R (R Z7035 u116 116) u122 122),(R u94 Z1538 94),(R u94 Z1538 94)⟩,(R u113 Z2739 113),(R (R Z4070 u12 12) u76 76)⟩,⟨⟨(R Z506 u76 76),(R (R Z5390 u86 86) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1853,Z7597,Z1853,Z1853⟩,(R u28 Z3086 28),Z4456⟩,⟨⟨(R u15 Z761 15),Z5745,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2152,Z3467,(R Z4789 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4988 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1285,(R Z6854 u118 118),Z1285,Z1285⟩,(R u113 Z2527 113),Z3817⟩,⟨⟨Z300,Z5111,Z300,Z300⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7138 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2834 127),(R (R Z4114 u12 12) u76 76)⟩,⟨⟨(R u15 Z622 15),Z5460,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1906,Z7742,Z1906,Z1906⟩,(R u63 Z3238 63),(R Z4596 u106 106)⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z5821 u106 106),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,Z2240,Z3553,(R Z4852 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5010 u12 12) u76 76),Z141,Z141⟩,⟨(R u28 Z1343 28),Z6891,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u49 (R u18 Z2545 18) 49),Z3868⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5176 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1757,(R (R Z7325 u40 40) u104 104),Z1757,Z1757⟩,(R (R (R (R Z2906 u104 104) u116 116) u118 118) u128 128),Z4180⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z5538,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z7776 u40 40) u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3318,Z4680⟩,⟨⟨(R Z1044 u17 17),Z6426,(R Z1044 u17 17),(R Z1044 u17 17)⟩,Z2285,Z3632,(R (R Z4908 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4946 u12 12) u76 76) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1159 88),Z6721,(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u126 (R u110 Z2390 110) 126),Z3703⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5040 u12 12) u76 76) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1465,(R (R Z7009 u40 40) u104 104),Z1465,Z1465⟩,Z2659,Z4030⟩,⟨⟨(R u65 Z447 65),(R Z5364 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1820,(R Z7459 u118 118),Z1820,Z1820⟩,(R u63 Z3025 63),Z4360⟩,⟨⟨(R u15 Z732 15),(R Z5710 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2130 u106 106),(R (R (R Z7822 u40 40) u104 104) u122 122),(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3399,(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4968 u12 12) u76 76),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1254,Z6788,Z1254,Z1254⟩,(R Z2479 u40 40),Z3763⟩,⟨⟨Z272,(R Z5085 u86 86),Z272,Z272⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z7067 u122 122),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,Z2769,(R (R Z4078 u12 12) u76 76)⟩,⟨⟨(R Z510 u106 106),(R Z5409 u86 86),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z7609 u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),Z4484⟩,⟨⟨(R u15 Z768 15),(R Z5768 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2212,Z3493,Z4799⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4993 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 (R u18 Z1290 18) 28),(R (R Z6863 u40 40) u104 104),(R u28 (R u18 Z1290 18) 28),(R u28 (R u18 Z1290 18) 28)⟩,(R u113 Z2531 113),Z3830⟩,⟨⟨(R u15 Z317 15),Z5134,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7152 u40 40) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2849 127),Z4134⟩,⟨⟨(R u79 Z646 79),Z5476,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1920,(R (R (R Z7752 u40 40) u104 104) u118 118),Z1920,Z1920⟩,(R u127 Z3258 127),Z4612⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z5869,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,Z2244,Z3585,(R Z4869 u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5015 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1381,(R Z6899 u118 118),Z1381,Z1381⟩,(R u49 Z2549 49),Z3882⟩,⟨⟨(R u88 Z382 88),Z5184,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1762 u106 106),(R (R Z7363 u40 40) u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u49 Z2932 49),(R Z4270 u86 86)⟩,⟨⟨(R u94 Z705 94),Z5593,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2015,(R (R (R Z7781 u40 40) u104 104) u122 122),Z2015,Z2015⟩,Z3325,Z4700⟩,⟨⟨(R Z1070 u86 86),(R (R Z6574 u40 40) u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R Z2293 u76 76),Z3641,(R (R Z4912 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4950 u12 12) u76 76) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1171,Z6738,Z1171,Z1171⟩,(R u63 (R u15 Z2417 15) 63),Z3719⟩,⟨⟨(R u65 Z237 65),(R (R Z5047 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1479 94),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R Z2671 u20 20),Z4038⟩,⟨⟨Z459,(R Z5369 u86 86),Z459,Z459⟩,⟨Z1827,(R (R (R Z7471 u40 40) u104 104) u116 116),Z1827,Z1827⟩,(R u127 Z3057 127),Z4386⟩,⟨⟨(R u79 Z744 79),Z5722,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2138,(R (R (R (R Z7830 u40 40) u104 104) u116 116) u118 118),Z2138,Z2138⟩,Z3451,Z4760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4975 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1262,Z6839,Z1262,Z1262⟩,(R u49 Z2510 49),Z3773⟩,⟨⟨Z286,Z5092,Z286,Z286⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7100 u40 40) u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R Z2778 u62 62),(R (R Z4088 u12 12) u76 76)⟩,⟨⟨(R u79 Z550 79),Z5422,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1873,(R (R (R Z7616 u40 40) u104 104) u118 118),Z1873,Z1873⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z4502⟩,⟨⟨(R Z810 u76 76),(R Z5772 u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,Z2219,Z3500,Z4817⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5002 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1298,(R (R (R Z6868 u40 40) u104 104) u122 122),Z1298,Z1298⟩,(R u113 Z2535 113),Z3843⟩,⟨⟨(R u79 Z335 79),(R Z5141 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1712,(R (R (R Z7157 u40 40) u104 104) u122 122),Z1712,Z1712⟩,Z2859,Z4158⟩,⟨⟨(R u79 Z660 79),Z5503,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1930,(R Z7760 u116 116),Z1930,Z1930⟩,(R (R u127 (R Z3263 u125 125) 127) u128 128),Z4634⟩,⟨⟨(R u84 Z951 84),(R (R Z6074 u40 40) u104 104),(R u84 Z951 84),(R u84 Z951 84)⟩,Z2250,Z3613,(R Z4887 u106 106)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5019 u12 12) u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1390 u92 92),(R (R Z6939 u40 40) u104 104),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2594,Z3978⟩,⟨⟨(R u88 Z393 88),(R Z5315 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1786,(R (R Z7378 u40 40) u104 104),Z1786,Z1786⟩,(R (R Z2961 u122 122) u125 125),(R Z4294 u86 86)⟩,⟨⟨(R u94 Z709 94),Z5659,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z2027 u104 104),(R (R Z7795 u116 116) u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3341,Z4724⟩,⟨⟨Z1075,(R (R Z6631 u40 40) u104 104),Z1075,Z1075⟩,(R Z2319 u46 46),Z3649,(R (R Z4916 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4938 u12 12) u76 76) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R (R Z6643 u40 40) u104 104) u116 116),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,(R u110 Z2376 110),Z3682⟩,⟨⟨Z194,(R (R Z5025 u12 12) u76 76),Z194,Z194⟩,⟨(R u28 Z1407 28),(R (R Z6994 u40 40) u104 104),(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u113 Z2633 113),Z4002⟩,⟨⟨(R u1 Z415 1),(R Z5336 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1800,(R (R Z7396 u116 116) u122 122),Z1800,Z1800⟩,Z2989,Z4320⟩,⟨⟨(R u94 Z714 94),Z5676,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2087,(R (R (R Z7802 u40 40) u104 104) u122 122),Z2087,Z2087⟩,Z3375,(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4957 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1218 88),(R Z6745 u116 116),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u127 (R u79 Z2446 79) 127),Z3741⟩,⟨⟨Z251,(R Z5076 u86 86),Z251,Z251⟩,⟨(R u94 Z1532 94),(R Z7029 u118 118),(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R u49 Z2707 49),(R (R Z4062 u12 12) u76 76)⟩,⟨⟨Z484,(R (R Z5383 u86 86) u106 106),Z484,Z484⟩,⟨Z1838,(R (R Z7487 u116 116) u122 122),Z1838,Z1838⟩,(R u28 Z3080 28),Z4440⟩,⟨⟨(R u79 Z757 79),(R Z5733 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2146,(R (R Z7847 u116 116) u122 122),Z2146,Z2146⟩,Z3460,(R Z4785 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4982 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1274,(R Z6847 u122 122),Z1274,Z1274⟩,(R u49 (R Z2524 u17 17) 49),Z3800⟩,⟨⟨(R Z297 u86 86),Z5104,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z7134 u116 116),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u63 Z2814 63),(R (R Z4104 u12 12) u76 76)⟩,⟨⟨(R Z562 u76 76),Z5446,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1894,Z7736,Z1894,Z1894⟩,(R u63 Z3232 63),Z4542⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u20 20),Z5812,(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,Z2236,Z3536,Z4845⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5007 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1320 94),(R (R Z6881 u116 116) u118 118),(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u49 Z2542 49),Z3860⟩,⟨⟨(R u79 Z346 79),(R Z5150 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1750,(R Z7165 u118 118),Z1750,Z1750⟩,(R (R Z2883 u24 24) u40 40),Z4174⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z5529,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1957,(R (R Z7768 u118 118) u122 122),Z1957,Z1957⟩,(R u63 Z3273 63),(R Z4656 u106 106)⟩,⟨⟨Z1023,(R (R Z6322 u40 40) u104 104),Z1023,Z1023⟩,Z2273,Z3618,(R (R (R Z4905 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R (R Z4943 u12 12) u76 76) u86 86),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z1154 u24 24),(R (R (R Z6651 u40 40) u104 104) u122 122),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u126 (R u110 Z2384 110) 126),Z3688⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5037 u12 12) u76 76) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),(R (R Z7002 u40 40) u104 104),(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,Z2652,(R Z4022 u106 106)⟩,⟨⟨(R u65 Z440 65),(R Z5352 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1815,Z7448,Z1815,Z1815⟩,(R u63 Z3019 63),Z4348⟩,⟨⟨(R u15 Z726 15),Z5703,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2108,(R (R Z7818 u40 40) u104 104),Z2108,Z2108⟩,Z3393,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4964 u12 12) u76 76),Z35,Z35⟩,⟨(R u88 Z1228 88),(R Z6776 u116 116),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R (R Z2476 u40 40) u46 46),Z3760⟩,⟨⟨Z267,(R Z5082 u86 86),Z267,Z267⟩,⟨(R u126 (R u94 Z1539 94) 126),Z7058,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,(R u113 Z2745 113),(R (R Z4072 u12 12) u76 76)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5395 u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1859,(R (R Z7598 u40 40) u104 104),Z1859,Z1859⟩,(R u28 Z3087 28),Z4460⟩,⟨⟨(R u15 Z762 15),Z5747,(R u15 Z762 15),(R u15 Z762 15)⟩,Z2156,Z3488,(R (R Z4792 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4989 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1286,(R (R Z6856 u40 40) u104 104),Z1286,Z1286⟩,(R u113 Z2528 113),Z3823⟩,⟨⟨(R u15 Z308 15),Z5112,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7142 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2840 127),(R (R Z4116 u12 12) u76 76)⟩,⟨⟨(R u15 Z630 15),Z5462,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1911,(R (R Z7748 u40 40) u104 104),Z1911,Z1911⟩,(R u63 Z3241 63),Z4600⟩,⟨⟨Z917,Z5832,Z917,Z917⟩,Z2241,Z3555,Z4857⟩⟩,⟨⟨⟨Z148,(R (R Z5012 u12 12) u76 76),Z148,Z148⟩,⟨(R u28 Z1344 28),(R (R Z6894 u40 40) u104 104),(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R u49 Z2546 49),Z3875⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5179,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1759 u106 106),(R (R Z7355 u40 40) u104 104),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2912,(R Z4258 u86 86)⟩,⟨⟨Z702,Z5555,Z702,Z702⟩,⟨Z1977,(R (R Z7777 u40 40) u104 104),Z1977,Z1977⟩,Z3319,Z4684⟩,⟨⟨(R Z1045 u17 17),(R (R Z6541 u40 40) u104 104),(R Z1045 u17 17),(R Z1045 u17 17)⟩,(R (R Z2290 u76 76) u106 106),Z3633,(R (R Z4909 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4947 u12 12) u76 76) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1161 88),(R (R Z6724 u40 40) u104 104),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u126 (R u110 Z2394 110) 126),Z3704⟩,⟨⟨(R u65 Z227 65),(R (R Z5043 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1470 u30 30),(R (R Z7016 u40 40) u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2664,Z4032⟩,⟨⟨(R u65 Z449 65),(R (R Z5366 u86 86) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1821,Z7463,Z1821,Z1821⟩,(R u63 Z3037 63),Z4370⟩,⟨⟨(R u15 Z741 15),Z5713,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2131 u106 106),(R (R (R Z7824 u40 40) u104 104) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3417,Z4754⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4969 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1256 u17 17),(R Z6790 u116 116),(R Z1256 u17 17),(R Z1256 u17 17)⟩,(R u110 Z2493 110),Z3764⟩,⟨⟨Z275,(R Z5086 u86 86),Z275,Z275⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7072,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2775 u62 62),(R (R Z4080 u12 12) u76 76)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5410 u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z7612 u40 40) u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z4488 u106 106)⟩,⟨⟨(R u79 Z786 79),(R Z5769 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2214,Z3495,Z4814⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u28 Z1292 28),(R (R Z6864 u40 40) u104 104),(R u28 Z1292 28),(R u28 Z1292 28)⟩,(R u113 Z2532 113),Z3831⟩,⟨⟨(R u15 Z320 15),Z5135,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7153 u40 40) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2850 127),Z4142⟩,⟨⟨(R u79 Z656 79),Z5477,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1922,(R (R (R Z7753 u40 40) u104 104) u122 122),Z1922,Z1922⟩,(R u127 Z3259 127),(R Z4624 u106 106)⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R Z6002 u40 40) u104 104),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,Z2245,Z3589,Z4872⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5016 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1387,(R Z6900 u122 122),Z1387,Z1387⟩,(R u49 (R u18 Z2550 18) 49),Z3885⟩,⟨⟨(R u88 Z385 88),Z5188,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1763 u106 106),(R Z7368 u118 118),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2952 113),(R Z4278 u86 86)⟩,⟨⟨(R u110 Z706 110),Z5594,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z2022,(R Z7788 u116 116),Z2022,Z2022⟩,Z3326,Z4710⟩,⟨⟨(R Z1071 u86 86),(R (R Z6575 u40 40) u104 104),(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R (R Z2294 u76 76) u106 106),Z3642,(R (R Z4913 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4952 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,Z6739,Z1181,Z1181⟩,(R u63 (R u15 Z2420 15) 63),Z3733⟩,⟨⟨(R u65 Z238 65),(R (R Z5048 u12 12) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1481 94),(R (R (R Z7021 u40 40) u104 104) u122 122),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R Z2672 u20 20),(R (R Z4052 u12 12) u76 76)⟩,⟨⟨Z478,(R Z5370 u86 86),Z478,Z478⟩,⟨Z1828,(R (R (R Z7472 u40 40) u104 104) u118 118),Z1828,Z1828⟩,(R u127 Z3062 127),Z4402⟩,⟨⟨(R u79 Z745 79),Z5723,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2139,(R (R (R (R Z7831 u40 40) u104 104) u116 116) u122 122),Z2139,Z2139⟩,Z3452,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4976 u12 12) u76 76),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1264,(R (R Z6841 u40 40) u104 104),Z1264,Z1264⟩,(R u49 Z2511 49),Z3774⟩,⟨⟨Z288,Z5098,Z288,Z288⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7128,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2779 u62 62),(R (R Z4092 u12 12) u76 76)⟩,⟨⟨(R u79 Z551 79),Z5427,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1885,(R (R (R Z7617 u40 40) u104 104) u122 122),Z1885,Z1885⟩,(R u63 Z3136 63),Z4518⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5775,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2223,Z3517,Z4821⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5003 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 (R u18 Z1302 18) 28),(R Z6873 u122 122),(R u28 (R u18 Z1302 18) 28),(R u28 (R u18 Z1302 18) 28)⟩,(R u113 Z2536 113),Z3847⟩,⟨⟨(R u79 Z340 79),Z5144,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1723,Z7158,Z1723,Z1723⟩,Z2860,Z4160⟩,⟨⟨Z669,Z5506,Z669,Z669⟩,⟨Z1931,(R Z7761 u118 118),Z1931,Z1931⟩,(R u63 Z3269 63),Z4636⟩,⟨⟨(R u84 Z952 84),(R (R Z6075 u40 40) u104 104),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2253,Z3614,Z4890⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5021 u12 12) u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1392 u92 92),Z6941,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u49 Z2597 49),(R Z3986 u86 86)⟩,⟨⟨(R u88 Z396 88),(R Z5319 u86 86),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1788,(R (R (R Z7380 u40 40) u104 104) u116 116),Z1788,Z1788⟩,Z2968,(R Z4296 u86 86)⟩,⟨⟨(R u110 Z710 110),Z5660,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z2028 u104 104),(R (R Z7797 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3351,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R u18 Z1082 18),(R (R Z6634 u40 40) u104 104),(R u18 Z1082 18),(R u18 Z1082 18)⟩,(R u110 Z2326 110),Z3651,(R (R Z4917 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4939 u12 12) u76 76) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1129,(R (R (R Z6646 u40 40) u104 104) u118 118),Z1129,Z1129⟩,(R u126 (R u110 Z2377 110) 126),Z3683⟩,⟨⟨(R u1 Z200 1),(R (R Z5026 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),Z6995,(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,(R u113 Z2634 113),Z4006⟩,⟨⟨(R u1 Z426 1),(R Z5341 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1812,(R (R Z7416 u40 40) u104 104),Z1812,Z1812⟩,(R Z2990 u62 62),Z4336⟩,⟨⟨(R u110 Z715 110),(R Z5691 u106 106),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z2099,(R Z7811 u122 122),Z2099,Z2099⟩,Z3378,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4959 u12 12) u76 76) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z6746 u118 118),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3756⟩,⟨⟨Z261,(R Z5077 u86 86),Z261,Z261⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z7030 u122 122),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R u49 Z2719 49),(R (R Z4064 u12 12) u76 76)⟩,⟨⟨Z491,(R Z5386 u86 86),Z491,Z491⟩,⟨Z1846,(R (R Z7590 u40 40) u104 104),Z1846,Z1846⟩,(R u28 Z3084 28),(R Z4444 u106 106)⟩,⟨⟨Z758,(R Z5736 u106 106),Z758,Z758⟩,⟨Z2150,(R (R Z7848 u118 118) u122 122),Z2150,Z2150⟩,Z3464,(R Z4786 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4984 u12 12) u76 76) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1282,(R (R Z6849 u40 40) u104 104),Z1282,Z1282⟩,(R u113 Z2525 113),Z3810⟩,⟨⟨(R Z298 u86 86),Z5105,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z7135 u118 118),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,(R u63 Z2815 63),(R (R Z4108 u12 12) u76 76)⟩,⟨⟨Z618,Z5449,Z618,Z618⟩,⟨Z1896,(R Z7739 u118 118),Z1896,Z1896⟩,(R u63 Z3234 63),Z4568⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R Z5817 u106 106),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,Z2237,Z3538,Z4847⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5008 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R Z6882 u116 116) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,(R u49 Z2543 49),Z3861⟩,⟨⟨Z349,(R Z5158 u106 106),Z349,Z349⟩,⟨Z1751,(R Z7166 u122 122),Z1751,Z1751⟩,(R (R Z2884 u24 24) u40 40),Z4176⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z5536,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u110 Z1959 110),(R (R Z7769 u40 40) u104 104),(R u110 Z1959 110),(R u110 Z1959 110)⟩,(R u63 Z3274 63),(R Z4664 u106 106)⟩,⟨⟨Z1025,(R (R Z6323 u40 40) u104 104),Z1025,Z1025⟩,Z2274,Z3619,(R (R Z4906 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4944 u12 12) u76 76) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1156 88),(R Z6670 u122 122),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u126 (R u110 Z2388 110) 126),Z3697⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5038 u12 12) u76 76) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1447,(R Z7006 u116 116),Z1447,Z1447⟩,Z2653,(R Z4024 u106 106)⟩,⟨⟨(R u65 Z441 65),(R Z5360 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1817,(R (R Z7454 u40 40) u104 104),Z1817,Z1817⟩,(R u63 Z3023 63),Z4352⟩,⟨⟨(R u15 Z727 15),Z5705,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2109,(R (R (R Z7820 u40 40) u104 104) u116 116),Z2109,Z2109⟩,Z3395,(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4966 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z6777 u118 118),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R Z2477 u46 46),Z3761⟩,⟨⟨Z268,(R Z5083 u86 86),Z268,Z268⟩,⟨(R u126 (R u94 Z1542 94) 126),(R (R Z7061 u40 40) u104 104),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,Z2756,(R (R Z4074 u12 12) u76 76)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5398 u86 86) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z7605 u40 40) u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u28 Z3091 28),Z4470⟩,⟨⟨(R u15 Z766 15),Z5750,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2189,Z3489,(R Z4795 u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z4991 u12 12) u76 76),Z88,Z88⟩,⟨Z1287,Z6858,Z1287,Z1287⟩,(R u113 Z2529 113),Z3826⟩,⟨⟨(R u15 Z309 15),Z5123,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7143 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2846 127),(R Z4126 u86 86)⟩,⟨⟨(R u15 Z634 15),(R Z5466 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1913,(R (R Z7749 u40 40) u104 104),Z1913,Z1913⟩,(R u63 Z3247 63),Z4604⟩,⟨⟨Z937,(R Z5839 u106 106),Z937,Z937⟩,Z2242,Z3581,Z4859⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5013 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u28 Z1349 28),Z6895,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u49 Z2547 49),Z3880⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5180,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1760 u106 106),Z7357,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u49 Z2920 49),(R Z4259 u86 86)⟩,⟨⟨(R u94 Z703 94),Z5556,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z2001 u40 40),(R (R (R Z7779 u40 40) u104 104) u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3320,Z4694⟩,⟨⟨(R Z1046 u17 17),(R (R Z6542 u40 40) u104 104),(R Z1046 u17 17),(R Z1046 u17 17)⟩,(R (R Z2291 u76 76) u106 106),Z3637,(R (R Z4910 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4948 u12 12) u76 76) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1162 88),(R Z6728 u116 116),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u110 (R Z2396 u106 106) 110),Z3706⟩,⟨⟨(R u65 Z232 65),(R (R Z5044 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1471 u30 30),(R (R Z7017 u40 40) u104 104),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R Z2669 u20 20),Z4034⟩,⟨⟨(R u65 Z450 65),(R Z5367 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1822,(R (R Z7468 u40 40) u104 104),Z1822,Z1822⟩,(R u127 Z3050 127),Z4374⟩,⟨⟨(R u79 Z742 79),Z5714,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2133 u106 106),(R (R (R Z7825 u40 40) u104 104) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3418,Z4757⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4970 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1257 u17 17),(R (R Z6811 u40 40) u104 104),(R Z1257 u17 17),(R Z1257 u17 17)⟩,(R (R Z2505 u104 104) u128 128),Z3765⟩,⟨⟨Z277,Z5088,Z277,Z277⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7075 u40 40) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2776,(R (R Z4084 u12 12) u76 76)⟩,⟨⟨Z512,(R Z5412 u86 86),Z512,Z512⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z7613 u40 40) u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),Z4496⟩,⟨⟨(R u79 Z793 79),(R Z5770 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2217,Z3496,Z4815⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4998 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z1296 18),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u18 Z1296 18),(R u18 Z1296 18)⟩,(R u113 Z2533 113),Z3832⟩,⟨⟨(R u79 Z328 79),Z5138,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2852 127),Z4146⟩,⟨⟨(R u79 Z657 79),Z5482,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1923,Z7754,Z1923,Z1923⟩,(R u127 Z3260 127),Z4628⟩,⟨⟨(R u84 Z948 84),(R (R Z6003 u40 40) u104 104),(R u84 Z948 84),(R u84 Z948 84)⟩,Z2247,Z3591,Z4874⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z5017 u12 12) u76 76),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1388 u92 92),(R (R Z6925 u40 40) u104 104),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u49 (R u18 Z2551 18) 49),(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z390,Z5190,Z390,Z390⟩,⟨Z1765,(R Z7369 u122 122),Z1765,Z1765⟩,(R u113 Z2953 113),(R Z4282 u86 86)⟩,⟨⟨(R u110 (R u94 Z707 94) 110),Z5621,(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨(R Z2024 u104 104),(R Z7789 u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3327,Z4712⟩,⟨⟨(R Z1072 u86 86),(R (R Z6603 u40 40) u104 104),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2295,Z3644,(R (R (R Z4914 u12 12) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4953 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z6741 u40 40) u104 104),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,(R u63 (R u15 Z2421 15) 63),Z3735⟩,⟨⟨(R u65 Z239 65),(R (R Z5051 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1499 u125 125),Z7022,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2673 u20 20),(R (R (R Z4058 u12 12) u76 76) u86 86)⟩,⟨⟨(R Z480 u12 12),(R Z5371 u86 86),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1832,(R (R (R Z7473 u40 40) u104 104) u122 122),Z1832,Z1832⟩,(R u127 Z3063 127),Z4410⟩,⟨⟨(R u79 Z748 79),(R Z5725 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2140,(R (R (R (R Z7832 u40 40) u104 104) u118 118) u122 122),Z2140,Z2140⟩,Z3455,Z4764⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4977 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1265,Z6842,Z1265,Z1265⟩,(R u49 Z2514 49),Z3793⟩,⟨⟨(R Z294 u86 86),Z5099,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7130 u40 40) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2806,(R (R (R Z4096 u12 12) u76 76) u106 106)⟩,⟨⟨(R u79 Z555 79),Z5428,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1886,(R (R Z7631 u116 116) u122 122),Z1886,Z1886⟩,(R u63 Z3137 63),Z4522⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5777,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2224,Z3527,Z4822⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5004 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 (R u18 Z1303 18) 28),(R Z6875 u116 116),(R u28 (R u18 Z1303 18) 28),(R u28 (R u18 Z1303 18) 28)⟩,(R u113 Z2537 113),Z3848⟩,⟨⟨(R u79 Z341 79),Z5145,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1735,(R Z7160 u116 116),Z1735,Z1735⟩,Z2870,(R Z4164 u106 106)⟩,⟨⟨Z671,Z5510,Z671,Z671⟩,⟨Z1934,(R Z7762 u122 122),Z1934,Z1934⟩,(R u63 Z3270 63),Z4638⟩,⟨⟨Z969,(R (R Z6142 u40 40) u104 104),Z969,Z969⟩,Z2254,Z3615,Z4894⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z5022 u12 12) u76 76) u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u28 Z1395 28),(R Z6943 u116 116),(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u49 Z2598 49),(R Z3988 u86 86)⟩,⟨⟨(R Z401 u104 104),(R Z5322 u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1789,(R (R (R Z7381 u40 40) u104 104) u118 118),Z1789,Z1789⟩,(R Z2986 u62 62),(R Z4298 u86 86)⟩,⟨⟨(R u94 Z711 94),Z5661,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z2029,(R (R Z7798 u40 40) u104 104),Z2029,Z2029⟩,Z3352,(R (R (R Z4735 u12 12) u76 76) u86 86)⟩,⟨⟨(R u18 Z1083 18),(R (R Z6635 u40 40) u104 104),(R u18 Z1083 18),(R u18 Z1083 18)⟩,(R u110 Z2328 110),Z3661,(R (R Z4918 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19556 ok19556)
