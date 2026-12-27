import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s24986 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 878297594512916496) (lf 286739) (lf 286739)) (node (lf 270365) (lf 1116976278525280280) (lf 270365) (lf 270365)) (node (lf 102157552558725185994768402) (lf 129757338239014) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255135803) (lf 1062952876085444628) (lf 8255135803) (lf 8255135803))) (node (node (lf 13624270987) (lf 1135002774548742190) (lf 13624270987) (lf 13624270987)) (node (lf 16174669969) (lf 900822184887795764) (lf 16174669969) (lf 16174669969)) (node (lf 138553297944732) (lf 122609640210514) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067577) (lf 1062958370958917668) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013756563) (lf 131952334995532) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029082) (lf 113255335444556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925227) (lf 107764756545544) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 909824988243640370) (lf 3162407) (lf 3162407))) (node (node (lf 10537361547) (lf 8855274904083629555728) (lf 10537361547) (lf 10537361547)) (node (lf 8486466154191170060422) (lf 122605478920212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846332147) (lf 8707664920497642422284) (lf 16846332147) (lf 16846332147)) (node (lf 3490133) (lf 134155183489128) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7158066364012550996100) (lf 1080971122617221136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 7600842270470639566876) (lf 352291) (lf 352291)) (node (lf 1531287650685304852) (lf 1004411580500721714) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1711438235534573676) (lf 8707809040083765051412) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 85771571798154) (lf 837769597188259894) (lf 85771571798154) (lf 85771571798154)) (node (lf 102816619585683) (lf 5637767220) (lf 102816619585683) (lf 102816619585683)) (node (lf 106994141370981130044981282) (lf 666609712007053320) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 1062947375842476070) (lf 3162371) (lf 3162371))) (node (node (lf 46732801187861) (lf 138551552344148) (lf 46732801187861) (lf 46732801187861)) (node (lf 516143) (lf 14965792806) (lf 516143) (lf 516143)) (node (lf 62129722712141) (lf 120960372588552) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424565) (lf 120959836586058) (lf 3424565) (lf 3424565))) (node (node (lf 86322065875085) (lf 1116971880478769168) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979639883) (lf 105013293416468) (lf 58829979639883) (lf 58829979639883)) (node (lf 112434676557187077582389300) (lf 8707754992490189996044) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3440993))) (node (node (node (lf 1105927) (lf 878297595318222876) (lf 1105927) (lf 1105927)) (node (lf 3154468875) (lf 85767544733724) (lf 3154468875) (lf 3154468875)) (node (lf 14430052505) (lf 14967079100) (lf 14430052505) (lf 14430052505)) (node (lf 139104664395965) (lf 801734195516096548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13892706443) (lf 1080971125435793466) (lf 13892706443) (lf 13892706443)) (node (lf 11437512784544503578646) (lf 7600923351756606799930) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7852597349) (lf 882786895388639240) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 882808892466692138) (lf 3293449) (lf 3293449))) (node (node (lf 5838675991) (lf 7084234350616960499728) (lf 5838675991) (lf 5838675991)) (node (lf 680003) (lf 122609103093768) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 990873291277369356) (lf 1957999) (lf 1957999)) (node (lf 3473729) (lf 7748542345840383574084) (lf 3473729) (lf 3473729))) (node (node (lf 6936696433977169445004) (lf 6715398552731947221016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1495254455082893324) (lf 107764957872164) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7986798647) (lf 765693303332306964) (lf 7986798647) (lf 7986798647)) (lf 3285391))) (node (node (node (lf 9740205138888510980100) (lf 95668450787374) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315169293) (lf 819750795330633774) (lf 7315169293) (lf 7315169293)) (node (lf 138003542139091) (lf 1098986074036666436) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 108864268189732) (lf 2105595) (lf 2105595))) (node (node (lf 10805715085) (lf 981890282822516800) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 8855365002464456196160) (lf 1531963) (lf 1531963)) (node (lf 7047274567) (lf 129749620129800) (lf 7047274567) (lf 7047274567)) (node (lf 3522841) (lf 9003074050948594499626) (lf 3522841) (lf 3522841))) (node (node (lf 1261025489527685128) (lf 9150287701274697891856) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1630279) (lf 105015978065932) (lf 1630279) (lf 1630279)) (node (lf 62129856946281) (lf 801717702841647116) (lf 62129856946281) (lf 62129856946281)) (node (lf 3244363) (lf 1098987168515031110) (lf 3244363) (lf 3244363))) (node (node (lf 1319063) (lf 8043600154838469885976) (lf 1319063) (lf 1319063)) (node (lf 16174882961) (lf 122606955348006) (lf 16174882961) (lf 16174882961)) (node (lf 1693423836756623476) (lf 1098959680723795988) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 837759150552727568) (lf 1204357) (lf 1204357)) (node (lf 4362346513) (lf 1080947480969510936) (lf 4362346513) (lf 4362346513)) (node (lf 133605361344659) (lf 105015978311722) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980598971) (lf 990899680093700116) (lf 16980598971) (lf 16980598971))) (node (node (lf 1155085) (lf 105564055535668) (lf 1155085) (lf 1155085)) (node (lf 16174817425) (lf 900825483422728244) (lf 16174817425) (lf 16174817425)) (node (lf 1827031) (lf 1099000918718709842) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 1098989367538040868) (lf 8658034801) (lf 8658034801))) (node (node (lf 1220629) (lf 113262784577614) (lf 1220629) (lf 1220629)) (node (lf 139101174472891) (lf 1080981565829988428) (lf 139101174472891) (lf 139101174472891)) (node (lf 7181262891) (lf 14765490184) (lf 7181262891) (lf 7181262891)) (node (lf 3326247) (lf 1062947375842918450) (lf 3326247) (lf 3326247))) (node (node (lf 14698111123) (lf 864770298393133072) (lf 14698111123) (lf 14698111123)) (node (lf 40136939708425) (lf 1004400583371014164) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577880243) (lf 120958896668684) (lf 16577880243) (lf 16577880243)) (lf 3473751))) (node (node (node (lf 2483101701) (lf 783709901133471768) (lf 2483101701) (lf 2483101701)) (node (lf 3557072901) (lf 864776894657495068) (lf 3557072901) (lf 3557072901)) (node (lf 1540295949585793046) (lf 122610311905330) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 139105067245757) (lf 1062930883168501780) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1140973579) (lf 981891933365026870) (lf 1140973579) (lf 1140973579)) (node (lf 1089971177395601554) (lf 119852807913524) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1876163) (lf 103363488350216) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 891820483057057830) (lf 3227907) (lf 3227907))) (node (node (lf 83418980840616371454885892) (lf 1080983770423492698) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564847) (lf 122604941836296) (lf 1564847) (lf 1564847)) (node (lf 68727060930637) (lf 134155183489032) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424567) (lf 1062964973397704786) (lf 3424567) (lf 3424567))) (node (node (lf 121506572230797) (lf 8043744265628499492880) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233316286277107722) (lf 1062972117538930708) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104933028083) (lf 909804097522712588) (lf 139104933028083) (lf 139104933028083)) (lf 3539297))) (node (node (node (lf 4764803079) (lf 878304192388087836) (lf 4764803079) (lf 4764803079)) (node (lf 58827026554891) (lf 7896134290838605381660) (lf 58827026554891) (lf 58827026554891)) (node (lf 16644751512) (lf 134153237921908) (lf 16644751512) (lf 16644751512)) (node (lf 9445872513900345000124) (lf 120957687906340) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7600842263877932630150) (lf 900825489529700416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16577388695) (lf 900825483691229248) (lf 16577388695) (lf 16577388695)) (node (lf 7315693637) (lf 81370839941128) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 1062952877561839658) (lf 3375377) (lf 3375377))) (node (node (lf 12282175639) (lf 8043465042451602014224) (lf 12282175639) (lf 12282175639)) (node (lf 1728707) (lf 14966128648) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 76968364376076) (lf 7584210991) (lf 7584210991)) (node (lf 3178821) (lf 945863680867319876) (lf 3178821) (lf 3178821))) (node (node (lf 8117414155484147122316) (lf 783709903683698712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1504262753983447054) (lf 111063492804644) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16712130775) (lf 891794094777729044) (lf 16712130775) (lf 16712130775)) (lf 3482023))) (node (node (node (lf 1006739467) (lf 878304193596047406) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 864786791604420654) (lf 1433647) (lf 1433647)) (node (lf 138003407855819) (lf 122608834904134) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 12617318436) (lf 2105535) (lf 2105535))) (node (node (lf 1812111379) (lf 1135012670153392192) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957843482) (lf 1080969471202066496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040911047) (lf 891806189405683720) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 103366039240754) (lf 3490077) (lf 3490077))) (node (node (lf 1253527) (lf 783705505100316688) (lf 1253527) (lf 1253527)) (node (lf 98531217785703672605851654) (lf 945860934504169484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1657395039200723048) (lf 1062926485121449996) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3391821) (lf 120959835897930) (lf 3391821) (lf 3391821))) (node (node (lf 1269911) (lf 837753099212242968) (lf 1269911) (lf 1269911)) (node (lf 16107765904) (lf 14966816806) (lf 16107765904) (lf 16107765904)) (node (lf 16712130805) (lf 8707628896098669903892) (lf 16712130805) (lf 16712130805)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 107212048007184) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 9150548914451132366872) (lf 10805813393) (lf 10805813393)) (node (lf 1089990970752647314) (lf 122610311839786) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846250171) (lf 891794097059708948) (lf 16846250171) (lf 16846250171))) (node (node (lf 42333143965709) (lf 13086851124) (lf 42333143965709) (lf 42333143965709)) (node (lf 30240126951443) (lf 963875879145439284) (lf 30240126951443) (lf 30240126951443)) (node (lf 23623368736) (lf 134155184103540) (lf 23623368736) (lf 23623368736)) (node (lf 8657969217) (lf 14764802084) (lf 8657969217) (lf 8657969217))) (node (node (lf 46731190509587) (lf 1080977173353726030) (lf 46731190509587) (lf 46731190509587)) (node (lf 138551351550138) (lf 8855401038958056620110) (lf 138551351550138) (lf 138551351550138)) (node (lf 15906726059) (lf 909834881834975240) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 909834889485434948) (lf 3359023) (lf 3359023))) (node (node (lf 1286173) (lf 8043645186436697161744) (lf 1286173) (lf 1286173)) (node (lf 13490512069) (lf 1004410478975811604) (lf 13490512069) (lf 13490512069)) (node (lf 2007157) (lf 7305793435686459179020) (lf 2007157) (lf 2007157)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 837753097467224088) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 837755298235498524) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430134423) (lf 1098983324385181746) (lf 14430134423) (lf 14430134423)) (node (lf 141304224719085) (lf 97859890626596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3154239499) (lf 864793393975787578) (lf 3154239499) (lf 3154239499)) (node (lf 64324987412517) (lf 1135039055815114804) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990891) (lf 945832893064773640) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 1098987168514752550) (lf 3318163) (lf 3318163))) (node (node (lf 702645114753925252) (lf 1135039058432458864) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1441222253865320480) (lf 14965571592) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 8389501005) (lf 666609713080860684) (lf 8389501005) (lf 8389501005)) (node (lf 3359035) (lf 134155184078964) (lf 3359035) (lf 3359035))) (node (node (lf 121506840682645) (lf 6420169582758764707864) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053955576127045770) (lf 12818104356) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138555110105330) (lf 8707809035685718540300) (lf 138555110105330) (lf 138555110105330)) (lf 3260771))) (node (node (node (lf 13355901063) (lf 107212853313564) (lf 13355901063) (lf 13355901063)) (node (lf 837765199679471754) (lf 819750793317351470) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1794139) (lf 1004413780731969604) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 882803388063301668) (lf 1056891) (lf 1056891))) (node (node (lf 10035172900632860393480) (lf 105558217089088) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12953510041) (lf 927847081589702720) (lf 12953510041) (lf 12953510041)) (node (lf 6778560549) (lf 93461307228168) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 8707746001783609655338) (lf 3522833) (lf 3522833))) (node (node (lf 12282159239) (lf 6420169578360718196752) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115941660810297348) (lf 134155384815624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194319) (lf 882782497342259212) (lf 16175194319) (lf 16175194319)) (node (lf 3293509) (lf 1062957271447568452) (lf 3293509) (lf 3293509))) (node (node (lf 270351) (lf 864774695634239512) (lf 270351) (lf 270351)) (node (lf 16040714439) (lf 14765514788) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 81370840072212) (lf 16577781975) (lf 16577781975)) (lf 3277173))) (node (node (node (lf 5033287691) (lf 927848737299611694) (lf 5033287691) (lf 5033287691)) (node (lf 11745452175) (lf 927837185985052718) (lf 11745452175) (lf 11745452175)) (node (lf 9224371956933029675210) (lf 1004418179181199434) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 909834881834975268) (lf 2056383) (lf 2056383))) (node (node (lf 5570256915) (lf 1080973874818842696) (lf 5570256915) (lf 5570256915)) (node (lf 103916399583387) (lf 9298239982621621616704) (lf 103916399583387) (lf 103916399583387)) (node (lf 66527500755017) (lf 882803388063301640) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473695) (lf 8707746006181656166450) (lf 3473695) (lf 3473695))) (node (node (lf 1319065) (lf 79170474770448) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 105012756545548) (lf 127007486189767) (lf 127007486189767)) (node (lf 1974509) (lf 7231889365801174908940) (lf 1974509) (lf 1974509)) (node (lf 3490127) (lf 9003074068540780544074) (lf 3490127) (lf 3490127))) (node (node (lf 1237135) (lf 7896071238244798824472) (lf 1237135) (lf 1237135)) (node (lf 47834460741651) (lf 122608834625574) (lf 47834460741651) (lf 47834460741651)) (node (lf 17249018101) (lf 7305712375291212873748) (lf 17249018101) (lf 17249018101)) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 963877532305375248) (lf 1335435) (lf 1335435)) (node (lf 864779649611399312) (lf 9298239960631389061144) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 64327135158293) (lf 1098983323848310826) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727732084845) (lf 8707773011286746021908) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86321394720901) (lf 119859854393396) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878470707) (lf 1135012667535654964) (lf 63225878470707) (lf 63225878470707)) (node (lf 876647) (lf 134153237332072) (lf 876647) (lf 876647)) (node (lf 17249050817) (lf 134148204068900) (lf 17249050817) (lf 17249050817))) (node (node (lf 46730922074117) (lf 119859854393428) (lf 46730922074117) (lf 46730922074117)) (node (lf 1564735) (lf 8855419057754612645974) (lf 1564735) (lf 1564735)) (node (lf 16846250155) (lf 1098986069003108360) (lf 16846250155) (lf 16846250155)) (node (lf 3162419) (lf 1098986073835339844) (lf 3162419) (lf 3162419))) (node (node (lf 1279039888305635348) (lf 8855337954478412857360) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 50033081294923) (lf 945860935041040404) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727597867061) (lf 9002893890470824935436) (lf 68727597867061) (lf 68727597867061)) (lf 3539291))) (node (node (node (lf 10000375941) (lf 1080947480969109528) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 7896071240443822080028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 135804116164807) (lf 122609104027722) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224653501) (lf 14764261412) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 9731956871) (lf 927848738104918074) (lf 9731956871) (lf 9731956871)) (node (lf 1387172460461588500) (lf 864791189650931766) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1990819) (lf 1098955282677071880) (lf 1990819) (lf 1990819)) (node (lf 3383707) (lf 1099008059235991590) (lf 3383707) (lf 3383707))) (node (node (lf 85772108734596) (lf 6420151563962208682000) (lf 85772108734596) (lf 85772108734596)) (node (lf 2105537) (lf 105015306240008) (lf 2105537) (lf 2105537)) (node (lf 131957302051044) (lf 846758103201513484) (lf 131957302051044) (lf 131957302051044)) (node (lf 3522875) (lf 7453376426261984362564) (lf 3522875) (lf 3522875))) (node (node (lf 103914386137229) (lf 7600761203478323494936) (lf 103914386137229) (lf 103914386137229)) (node (lf 42336231399437) (lf 105015306240036) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 1062926485121990668) (lf 2023543) (lf 2023543)) (lf 3211625))) (node (node (node (lf 40133852209157) (lf 1080953531236483100) (lf 40133852209157) (lf 40133852209157)) (node (lf 8633913991695749628042) (lf 1080959575597154350) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1558312547387064394) (lf 107764958167108) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1007727) (lf 97863514603556) (lf 1007727) (lf 1007727))) (node (node (lf 1224996691971768328) (lf 105564055699520) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 2040001) (lf 1080969471202000960) (lf 2040001) (lf 2040001)) (node (lf 134156258156740) (lf 108856349065224) (lf 134156258156740) (lf 134156258156740)) (node (lf 3293461) (lf 120957688414250) (lf 3293461) (lf 3293461))) (node (node (lf 1253401) (lf 702640711807500304) (lf 1253401) (lf 1253401)) (node (lf 109964384813188) (lf 122604942032908) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040911023) (lf 76972793561100) (lf 16040911023) (lf 16040911023)) (node (lf 3260743) (lf 990907380030652486) (lf 3260743) (lf 3260743))) (node (node (lf 516119) (lf 1134990677303001112) (lf 516119) (lf 516119)) (node (lf 8781650092016033906830) (lf 129749620351012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2039929) (lf 882786895388786708) (lf 2039929) (lf 2039929)) (lf 3424633))) (node (node (node (lf 10403029131) (lf 981891932828155950) (lf 10403029131) (lf 10403029131)) (node (lf 1581231) (lf 900819985864507444) (lf 1581231) (lf 1581231)) (node (lf 9224371956382669815962) (lf 1098989372571549770) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 1062957271447273508) (lf 1958111) (lf 1958111))) (node (node (lf 12013707411) (lf 5637767203) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109979) (lf 1080973869248512072) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282160193960349040712) (lf 120958224842760) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195173) (lf 990900781618610226) (lf 3195173) (lf 3195173))) (node (node (lf 3959644179) (lf 7084369458605781860368) (lf 3959644179) (lf 3959644179)) (node (lf 118211393151111) (lf 1099000914021089292) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852679219) (lf 846774595876175884) (lf 7852679219) (lf 7852679219)) (node (lf 3277139) (lf 1062964968028962898) (lf 3277139) (lf 3277139))) (node (node (lf 1318945) (lf 8855337958876459368472) (lf 1318945) (lf 1318945)) (node (lf 50033618214931) (lf 14765514790) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615707) (lf 891816090245054484) (lf 8389615707) (lf 8389615707)) (lf 3506559))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 89619861766160) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 1134990677303197720) (lf 2214797329) (lf 2214797329)) (node (lf 102158438002440724053245970) (lf 134153237332006) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599027) (lf 1098981673104474132) (lf 16980599027) (lf 16980599027))) (node (node (lf 11476885643) (lf 1135014320159031342) (lf 11476885643) (lf 11476885643)) (node (lf 1581201) (lf 102260219002932) (lf 1581201) (lf 1581201)) (node (lf 138553297944732) (lf 1062964973599031378) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067569) (lf 1098987168514752548) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161240211) (lf 131954482479180) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150619963546) (lf 117653516222540) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449976939) (lf 108864268189704) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 945853785262669874) (lf 3211559) (lf 3211559))) (node (node (lf 12550643867) (lf 9150422809263519252496) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 860280997248581652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662547) (lf 9002812825677532119052) (lf 16443662547) (lf 16443662547)) (node (lf 3359063) (lf 1099008066215379052) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1089541) (lf 1116982327450206224) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 8855220867485170778140) (lf 417827) (lf 417827)) (node (lf 1531287650685190164) (lf 909832140035276850) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1711438235534524524) (lf 120956212019220) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 85771370446980) (lf 107214598144054) (lf 85771370446980) (lf 85771370446980)) (node (lf 133603213631667) (lf 131948912148532) (lf 133603213631667) (lf 133603213631667)) (node (lf 1892581) (lf 76968229961736) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 107764756545574) (lf 3187075) (lf 3187075))) (node (node (lf 83417800140907063963435012) (lf 981902379597906006) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1581247) (lf 14967078975) (lf 1581247) (lf 1581247)) (node (lf 7584194667) (lf 1062964968028782600) (lf 7584194667) (lf 7584194667)) (node (lf 3522869) (lf 111063291723850) (lf 3522869) (lf 3522869))) (node (node (lf 103914386186389) (lf 7896134284241535614992) (lf 103914386186389) (lf 103914386186389)) (node (lf 50033081278475) (lf 122605479460884) (lf 50033081278475) (lf 50033081278475)) (node (lf 112434528969722038816768052) (lf 9002902897670079692812) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3473761))) (node (node (node (lf 1006706695) (lf 107212853116956) (lf 1006706695) (lf 1006706695)) (node (lf 7181033515) (lf 963856087936237596) (lf 7181033515) (lf 7181033515)) (node (lf 16711753881) (lf 14966816872) (lf 16711753881) (lf 16711753881)) (node (lf 139104127525053) (lf 103365501861924) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11745222791) (lf 1116994973108994106) (lf 11745222791) (lf 11745222791)) (node (lf 11437512784544503480342) (lf 9150449853951027707962) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7047258181) (lf 891794094777597960) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 891816091721449514) (lf 3326217) (lf 3326217))) (node (node (lf 3691175955) (lf 684626313297985552) (lf 3691175955) (lf 3691175955)) (node (lf 1614019) (lf 115461539381256) (lf 1614019) (lf 1614019)) (node (lf 7584211051) (lf 666609717644263436) (lf 7584211051) (lf 7584211051)) (node (lf 3506497) (lf 990902981849858116) (lf 3506497) (lf 3506497))) (node (node (lf 8117288054694580748428) (lf 7084333434206809341976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1495254455082844172) (lf 122608700391460) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7986667575) (lf 801722100888141844) (lf 7986667575) (lf 7986667575)) (lf 3375473))) (node (node (node (lf 9740205143286557491204) (lf 819750800632234030) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1351139264657915916) (lf 7379562416274619760686) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 121510733439131) (lf 1099000917779185732) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 111063291478052) (lf 2105591) (lf 2105591))) (node (node (lf 1187981) (lf 981891934036115520) (lf 1187981) (lf 1187981)) (node (lf 32439015923739) (lf 9150512907644345892928) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274535) (lf 134148203511816) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 882808893003563058) (lf 3391773) (lf 3391773))) (node (node (lf 1261025489527668744) (lf 9297861653864642740240) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 56630687899719) (lf 122608164110348) (lf 56630687899719) (lf 56630687899719)) (node (lf 70926084186217) (lf 103363488563212) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260747) (lf 990907380299087946) (lf 3260747) (lf 3260747))) (node (node (lf 1319055) (lf 8855256894083166552088) (lf 1319055) (lf 1319055)) (node (lf 16107815112) (lf 105015306240038) (lf 16107815112) (lf 16107815112)) (node (lf 1693419988264583272) (lf 6567806583544469602324) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 878304191582781456) (lf 1335429) (lf 1335429)) (node (lf 270353) (lf 1116976278525345816) (lf 270353) (lf 270353)) (node (lf 1089990970954113218) (lf 882810541734133802) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315739) (lf 882786897804951572) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140957195) (lf 105557613084724) (lf 1140957195) (lf 1140957195)) (node (lf 131954281660560) (lf 105558217064500) (lf 131954281660560) (lf 131954281660560)) (node (lf 1827023) (lf 14765514856) (lf 1827023) (lf 1827023)) (node (lf 1056889) (lf 120960372588580) (lf 1056889) (lf 1056889))) (node (node (lf 29138736029715) (lf 963883583041880142) (lf 29138736029715) (lf 29138736029715)) (node (lf 139100906021021) (lf 1117010363385823308) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040960235) (lf 12617318408) (lf 16040960235) (lf 16040960235)) (node (lf 3326251) (lf 1098976173398753330) (lf 3326251) (lf 3326251))) (node (node (lf 12550627467) (lf 7600923328666862616592) (lf 12550627467) (lf 12550627467)) (node (lf 57729259986953) (lf 105015978131476) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846315731) (lf 103363489103884) (lf 16846315731) (lf 16846315731)) (lf 3490135))) (node (node (node (lf 4630585349) (lf 783715955561054232) (lf 4630585349) (lf 4630585349)) (node (lf 6778429477) (lf 85767544537116) (lf 6778429477) (lf 6778429477)) (node (lf 12618104419007622332438) (lf 105015306682418) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139105067180253) (lf 1098959680724336660) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1140973575) (lf 1080963977066709046) (lf 1140973575) (lf 1140973575)) (node (lf 1089973376418857106) (lf 131948912214068) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1876131) (lf 882782497342062600) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 945863679390810150) (lf 3260675) (lf 3260675))) (node (node (lf 86321931657363) (lf 1117012567442522202) (lf 86321931657363) (lf 86321931657363)) (node (lf 1581121) (lf 105013292728328) (lf 1581121) (lf 1581121)) (node (lf 8389533805) (lf 129749620686856) (lf 8389533805) (lf 8389533805)) (node (lf 3473719) (lf 1098993770416734290) (lf 3473719) (lf 3473719))) (node (node (lf 121508719730843) (lf 9150666003643397701648) (lf 121508719730843) (lf 121508719730843)) (node (lf 99740291233317385788735498) (lf 1098983322371915796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104933028069) (lf 9002920912068589207564) (lf 139104933028069) (lf 139104933028069)) (lf 3162467))) (node (node (node (lf 2617368583) (lf 864780749122306076) (lf 2617368583) (lf 2617368583)) (node (lf 90068884532267569981440010) (lf 8855364982673246896156) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 136353804779672) (lf 134155385405556) (lf 136353804779672) (lf 136353804779672)) (node (lf 9445872513899808129212) (lf 93465468026916) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1187857) (lf 900827140743299136) (lf 1187857) (lf 1187857)) (node (lf 135801968418967) (lf 900825484228100160) (lf 135801968418967) (lf 135801968418967)) (node (lf 7315693605) (lf 1062930883167813640) (lf 7315693605) (lf 7315693605)) (node (lf 3440913) (lf 7305793452179133595690) (lf 3440913) (lf 3440913))) (node (node (lf 14429659287) (lf 8855121781696298680336) (lf 14429659287) (lf 14429659287)) (node (lf 1613893) (lf 129755190755336) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 765688905285795852) (lf 7449731119) (lf 7449731119)) (node (lf 3195205) (lf 120959433244740) (lf 3195205) (lf 3195205))) (node (node (lf 8117414157133615890572) (lf 7895990173451506008088) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893198023) (lf 122609103093796) (lf 13893198023) (lf 13893198023)) (node (lf 16712130743) (lf 909808493555646484) (lf 16712130743) (lf 16712130743)) (lf 3506545))) (node (node (node (lf 2885787659) (lf 864786796906020910) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 9150449847353957941294) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410684874907) (lf 1062958376529264710) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 129754989428772) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 1135014321366990912) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648939) (lf 1116998268757901376) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781959) (lf 93465468026888) (lf 16577781959) (lf 16577781959)) (node (lf 3522845) (lf 1098981675117740082) (lf 3522845) (lf 3522845))) (node (node (lf 10805780629) (lf 837748699420852240) (lf 10805780629) (lf 10805780629)) (node (lf 98531217821732469624815622) (lf 1004418175020449804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1657395039200706664) (lf 1098955282677284876) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3359055) (lf 1062970471895367754) (lf 3359055) (lf 3359055))) (node (node (lf 1269903) (lf 8855274908481676066840) (lf 1269903) (lf 1269903)) (node (lf 1728595) (lf 107764957872166) (lf 1728595) (lf 1728595)) (node (lf 16712130805) (lf 9002776801278559600660) (lf 16712130805) (lf 16712130805)) (lf 3441021)))) (node (node (node (node (lf 1335431) (lf 927831143100301328) (lf 1335431) (lf 1335431)) (node (lf 12953329821) (lf 8855419023669752184856) (lf 12953329821) (lf 12953329821)) (node (lf 8929206034056095482002) (lf 105014769811498) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 8707754996888236507156) (lf 16846119099) (lf 16846119099))) (node (node (lf 5167521805) (lf 113262784528436) (lf 5167521805) (lf 5167521805)) (node (lf 63225610018867) (lf 981890277923356724) (lf 63225610018867) (lf 63225610018867)) (node (lf 23623368736) (lf 134155385667700) (lf 23623368736) (lf 23623368736)) (node (lf 1056833) (lf 129757136912420) (lf 1056833) (lf 1056833))) (node (node (lf 46732801122323) (lf 1117005970372755534) (lf 46732801122323) (lf 46732801122323)) (node (lf 1135012671898730652) (lf 9150548944137946316878) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040943819) (lf 945863679390810120) (lf 16040943819) (lf 16040943819)) (node (lf 3408175) (lf 120959433932868) (lf 3408175) (lf 3408175))) (node (node (lf 15944730714125) (lf 8855301925681393827856) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646791) (lf 1004411578487455764) (lf 1646791) (lf 1646791)) (node (lf 66528306159669) (lf 990899679556829196) (lf 66528306159669) (lf 66528306159669)) (lf 3440987))) (node (node (node (lf 2483200005) (lf 837759151089598488) (lf 2483200005) (lf 2483200005)) (node (lf 56628540137479) (lf 8855274910680699322396) (lf 56628540137479) (lf 56628540137479)) (node (lf 16577650887) (lf 1099000916571226162) (lf 16577650887) (lf 16577650887)) (node (lf 141304224719069) (lf 12616777764) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5301723147) (lf 878307492936286266) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412501) (lf 1135043453861691444) (lf 64324987412501) (lf 64324987412501)) (node (lf 1925315) (lf 120955674394632) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 1062964968028782630) (lf 3326211) (lf 3326211))) (node (node (lf 85772108734610) (lf 1135039060579942512) (lf 85772108734610) (lf 85772108734610)) (node (lf 1581245) (lf 12818104328) (lf 1581245) (lf 1581245)) (node (lf 110016824881924623630630988) (lf 666609713215078412) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3391803) (lf 129754989428840) (lf 3391803) (lf 3391803))) (node (node (lf 103914654638221) (lf 6715317487938654404632) (lf 103914654638221) (lf 103914654638221)) (node (lf 1053962173196812426) (lf 14965588004) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136355885498596) (lf 120955675148300) (lf 136355885498596) (lf 136355885498596)) (lf 3309923))) (node (node (node (lf 108861718642823) (lf 927831143905607708) (lf 108861718642823) (lf 108861718642823)) (node (lf 1053944579064422562) (lf 864786790262145070) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 67626072694859) (lf 945863686705791044) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056887) (lf 891810587452260388) (lf 1056887) (lf 1056887))) (node (node (lf 1224988445433233416) (lf 107215269232704) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1499289) (lf 105558754033728) (lf 1499289) (lf 1499289)) (node (lf 16443613413) (lf 97859890610184) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 891806191687614506) (lf 3178773) (lf 3178773))) (node (node (lf 14429642887) (lf 702640710196887568) (lf 14429642887) (lf 14429642887)) (node (lf 97926681115943859833552900) (lf 860268902083624972) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175194287) (lf 891789696731217932) (lf 16175194287) (lf 16175194287)) (node (lf 3342661) (lf 1098986069003403332) (lf 3342661) (lf 3342661))) (node (node (lf 221207) (lf 83567984410648) (lf 221207) (lf 221207)) (node (lf 13893165199) (lf 14967078948) (lf 13893165199) (lf 13893165199)) (node (lf 16577781943) (lf 1062930883167944724) (lf 16577781943) (lf 16577781943)) (lf 3309941))) (node (node (node (lf 5033385995) (lf 107214061338670) (lf 5033385995) (lf 5033385995)) (node (lf 16040452267) (lf 1116988373153185838) (lf 16040452267) (lf 16040452267)) (node (lf 8191345281055680184474) (lf 122610312101962) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 945863679390810148) (lf 2023663) (lf 2023663))) (node (node (lf 5570453523) (lf 1117002671837872200) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393259) (lf 9298276011418640646208) (lf 138001394393259) (lf 138001394393259)) (node (lf 66528037642341) (lf 891810587452260360) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490079) (lf 9002893911361545863218) (lf 3490079) (lf 3490079))) (node (node (lf 1269787) (lf 1080943082922737680) (lf 1269787) (lf 1269787)) (node (lf 113812943986823) (lf 122604942589964) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105585) (lf 7305676342096147333132) (lf 2105585) (lf 2105585)) (node (lf 3162451) (lf 120960372768850) (lf 3162451) (lf 3162451))) (node (node (lf 1564823) (lf 8855301930079440338968) (lf 1564823) (lf 1564823)) (node (lf 63228026200147) (lf 122609103093798) (lf 63228026200147) (lf 63228026200147)) (node (lf 2040053) (lf 801722104512135188) (lf 2040053) (lf 2040053)) (lf 3383707)))) (node (node (node (node (lf 1597579) (lf 981874338628845584) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 783712100559470620) (lf 1335331) (lf 1335331)) (node (lf 64327135043605) (lf 105015978377266) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926889558125) (lf 9002920916466635718676) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 702640716170477700) (lf 131952334995508) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225878437907) (lf 109956800512052) (lf 63225878437907) (lf 63225878437907)) (node (lf 942183) (lf 134155384815720) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 1099008059235991588) (lf 17249018097) (lf 17249018097))) (node (node (lf 46732801155093) (lf 131952334995540) (lf 46732801155093) (lf 46732801155093)) (node (lf 532543) (lf 9150566962934502342742) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 1062958370958917640) (lf 15772246187) (lf 15772246187)) (node (lf 3277107) (lf 120959568150598) (lf 3277107) (lf 3277107))) (node (node (lf 1279039888305635340) (lf 927820693310636048) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 58829174317131) (lf 1004418175557320724) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528305913909) (lf 7748524300655548481548) (lf 66528305913909) (lf 66528305913909)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 1080947480969371672) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 8855301932278463594524) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 135804116066455) (lf 115461540249682) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224522429) (lf 6979633188) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745239183) (lf 102265520816186) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 8855337975369133785142) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 81366276538376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 846774597889441834) (lf 3178761) (lf 3178761))) (node (node (lf 1677910035) (lf 684626311687372816) (lf 1677910035) (lf 1677910035)) (node (lf 565315) (lf 14966816776) (lf 565315) (lf 565315)) (node (lf 138554573168874) (lf 7231790286609372577804) (lf 138554573168874) (lf 138554573168874)) (node (lf 3350935) (lf 990900782826569796) (lf 3350935) (lf 3350935))) (node (node (lf 121506572181645) (lf 702645110390882328) (lf 121506572181645) (lf 121506572181645)) (node (lf 59928551710733) (lf 122607492284452) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147507) (lf 1098955282677825548) (lf 8121147507) (lf 8121147507)) (lf 3309929))) (node (node (node (lf 40133852274697) (lf 1080971123422527516) (lf 40133852274697) (lf 40133852274697)) (node (lf 2885984269) (lf 1116988373152989230) (lf 2885984269) (lf 2885984269)) (node (lf 1558312547387064346) (lf 122608700686404) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1007679) (lf 1062947375842476068) (lf 1007679) (lf 1007679))) (node (node (lf 9731956877) (lf 105558753960000) (lf 9731956877) (lf 9731956877)) (node (lf 16711688345) (lf 1116998268757835840) (lf 16711688345) (lf 16711688345)) (node (lf 1892455) (lf 111055640756232) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 1062970469747884074) (lf 3326229) (lf 3326229))) (node (node (lf 13745439023113) (lf 7600761199080276983824) (lf 13745439023113) (lf 13745439023113)) (node (lf 1026930679425286276) (lf 122604942049292) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040714415) (lf 1062926485121433612) (lf 16040714415) (lf 16040714415)) (node (lf 3293511) (lf 1062970471626932294) (lf 3293511) (lf 3293511))) (node (node (lf 516111) (lf 7084369463003828371480) (lf 516111) (lf 516111)) (node (lf 16174932169) (lf 129755190755364) (lf 16174932169) (lf 16174932169)) (node (lf 66528440393833) (lf 945837291111497748) (lf 66528440393833) (lf 66528440393833)) (lf 3449251))) (node (node (node (lf 11476770955) (lf 1080971124630487086) (lf 11476770955) (lf 11476770955)) (node (lf 1433745) (lf 100061195714612) (lf 1433745) (lf 1433745)) (node (lf 139103053766813) (lf 1099000918181838922) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 1098986069003108388) (lf 1958079) (lf 1958079))) (node (node (lf 14161191059) (lf 13086916684) (lf 14161191059) (lf 14161191059)) (node (lf 138001260044443) (lf 1135017065582264392) (lf 138001260044443) (lf 138001260044443)) (node (lf 13282196222757368004680) (lf 97863514603528) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3260709) (lf 891810589734125618) (lf 3260709) (lf 3260709))) (node (node (lf 6107127827) (lf 819734302119346192) (lf 6107127827) (lf 6107127827)) (node (lf 8486466157489772093634) (lf 105013292859412) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255332403) (lf 7231925394598193938444) (lf 8255332403) (lf 8255332403)) (node (lf 3293523) (lf 1098993765584797778) (lf 3293523) (lf 3293523))) (node (node (lf 2214830105) (lf 83568521478168) (lf 2214830105) (lf 2214830105)) (node (lf 63227757748243) (lf 14967078950) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615675) (lf 909830488754569236) (lf 8389615675) (lf 8389615675)) (lf 3539327))))) (node (node (node (node (node (lf 1106053) (lf 819744752043212816) (lf 1106053) (lf 1106053)) (node (lf 4362346521) (lf 7896134288639582126104) (lf 4362346521) (lf 4362346521)) (node (lf 102158438020455122562727954) (lf 134155384815654) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599019) (lf 7305793440084505690132) (lf 16980599019) (lf 16980599019))) (node (node (lf 13624369291) (lf 102265520603188) (lf 13624369291) (lf 13624369291)) (node (lf 1974465) (lf 1080966172666970164) (lf 1974465) (lf 1974465)) (node (lf 16913244316) (lf 1062972121699680338) (lf 16913244316) (lf 16913244316)) (node (lf 1056893) (lf 111057654333476) (lf 1056893) (lf 1056893))) (node (node (lf 14161436819) (lf 136352529055820) (lf 14161436819) (lf 14161436819)) (node (lf 9224227823600260169882) (lf 119852807913548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742795) (lf 111063291478024) (lf 7315742795) (lf 7315742795)) (node (lf 3260711) (lf 120958225285170) (lf 3260711) (lf 3260711))) (node (node (lf 14698127515) (lf 9297996761853464100880) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 1004396185324437524) (lf 1646665) (lf 1646665)) (node (lf 16443662515) (lf 882808890453426188) (lf 16443662515) (lf 16443662515)) (node (lf 3408215) (lf 1099008059235991656) (lf 3408215) (lf 3408215)))) (node (node (node (lf 872488965) (lf 1116999919636250640) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 9150368772665060474908) (lf 1400995) (lf 1400995)) (node (lf 1761367) (lf 945860937054306354) (lf 1761367) (lf 1761367)) (node (lf 139105067245805) (lf 1062970468271489044) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85771571798148) (lf 927848737836482614) (lf 85771571798148) (lf 85771571798148)) (node (lf 837769598262853778) (lf 136347495530548) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1925349) (lf 76968364179464) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 129754989428774) (lf 3195139) (lf 3195139))) (node (node (lf 83418980732527781374738436) (lf 1080981571400237142) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564859) (lf 14966128703) (lf 1564859) (lf 1564859)) (node (lf 68726792478797) (lf 1098993765584617480) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359031) (lf 1098989372370223178) (lf 3359031) (lf 3359031))) (node (node (lf 121506572230805) (lf 1080943082922999824) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829174300683) (lf 1062930883168165908) (lf 58829174300683) (lf 58829174300683)) (node (lf 112434676543674628493180980) (lf 7748542315054057996300) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3490145))) (node (node (node (lf 1543577607) (lf 878301993364799516) (lf 1543577607) (lf 1543577607)) (node (lf 32438747488267) (lf 1080949679992700956) (lf 32438747488267) (lf 32438747488267)) (node (lf 16644751560) (lf 129755191410796) (lf 16644751560) (lf 16644751560)) (node (lf 9445872513900345131228) (lf 882798990016725028) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 13892706439) (lf 1116999922454822970) (lf 13892706439) (lf 13892706439)) (node (lf 12282388631) (lf 900822185156345914) (lf 12282388631) (lf 12282388631)) (node (lf 7047258149) (lf 945837291111350280) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 120958896914474) (lf 3244301) (lf 3244301))) (node (node (lf 5838659603) (lf 684626313834856464) (lf 5838659603) (lf 5838659603)) (node (lf 1630403) (lf 122609640030216) (lf 1630403) (lf 1630403)) (node (lf 7584211047) (lf 8707529812508821061644) (lf 7584211047) (lf 7584211047)) (node (lf 3522881) (lf 9002920942854914785348) (lf 3522881) (lf 3522881))) (node (node (lf 8117414157133615939732) (lf 7379481339386699038744) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1695823) (lf 108864469516324) (lf 1695823) (lf 1695823)) (node (lf 16712130803) (lf 103364025417748) (lf 16712130803) (lf 16712130803)) (lf 3408241))) (node (node (node (lf 9740205143287027277828) (lf 878301994572759086) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 164933992267788) (lf 864786791067549742) (lf 164933992267788) (lf 164933992267788)) (node (lf 138003542139083) (lf 120959568175174) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 115461338054692) (lf 2105583) (lf 2105583))) (node (node (lf 1319057) (lf 1080969474624847936) (lf 1319057) (lf 1319057)) (node (lf 11585104751532957909034) (lf 9298086860234290741312) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7986798663) (lf 103365501861896) (lf 7986798663) (lf 7986798663)) (node (lf 3440925) (lf 909830490767835186) (lf 3440925) (lf 3440925))) (node (node (lf 10268893333) (lf 783705503489703952) (lf 10268893333) (lf 10268893333)) (node (lf 47833655336967) (lf 882810539720867852) (lf 47833655336967) (lf 47833655336967)) (node (lf 1657386792662171752) (lf 882782497342275596) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3293515) (lf 8707809069770579001418) (lf 3293515) (lf 3293515))) (node (node (lf 1564833) (lf 9150404799263056248856) (lf 1564833) (lf 1564833)) (node (lf 13826064528) (lf 122607492284454) (lf 13826064528) (lf 13826064528)) (node (lf 1693423836756623464) (lf 846770198366470164) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 864780748316999696) (lf 1597573) (lf 1597573)) (node (lf 532513) (lf 1134990677303263256) (lf 532513) (lf 532513)) (node (lf 981902380672499858) (lf 945860936517435434) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315707) (lf 8707745989688981749780) (lf 16846315707) (lf 16846315707))) (node (node (lf 42333143932939) (lf 107215269134388) (lf 42333143932939) (lf 42333143932939)) (node (lf 1466419) (lf 927847081589604404) (lf 1466419) (lf 1466419)) (node (lf 2883712) (lf 14967079016) (lf 2883712) (lf 2883712)) (node (lf 8658034753) (lf 1062964968028782628) (lf 8658034753) (lf 8658034753))) (node (node (lf 46730922074131) (lf 981897981551394894) (lf 46730922074131) (lf 46730922074131)) (node (lf 139101174472861) (lf 1117024657037197388) (lf 139101174472861) (lf 139101174472861)) (node (lf 16846266603) (lf 129754989428744) (lf 16846266603) (lf 16846266603)) (node (lf 3391789) (lf 9003074055346641010738) (lf 3391789) (lf 3391789))) (node (node (lf 14698111115) (lf 864770298930003984) (lf 14698111115) (lf 14698111115)) (node (lf 57729259970569) (lf 122608164175892) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846315699) (lf 1062952875548573708) (lf 16846315699) (lf 16846315699)) (lf 3539287))) (node (node (node (lf 1409392645) (lf 783709902542848024) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 1080949679992504348) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14430134471) (lf 122607492726834) (lf 14430134471) (lf 14430134471)) (node (lf 139105067180221) (lf 9003074038853966594068) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3154255887) (lf 1080971125167358006) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 1117010363385823284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925351) (lf 891789696731021320) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 1098986069003108390) (lf 3285391) (lf 3285391))) (node (node (lf 86321931657349) (lf 1135026965952036954) (lf 86321931657349) (lf 86321931657349)) (node (lf 175926223028256) (lf 122605478772744) (lf 175926223028256) (lf 175926223028256)) (node (lf 7584194637) (lf 134148204068872) (lf 7584194637) (lf 7584194637)) (node (lf 3506487) (lf 14765490280) (lf 3506487) (lf 3506487))) (node (node (lf 88521223348365) (lf 9298239956233342550032) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173398212802) (lf 1099000914557960212) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135043461982863588) (lf 990907376138338316) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3195235))) (node (node (node (lf 4765048839) (lf 878307490923020316) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 9150666010240467468316) (lf 102816082649227) (lf 102816082649227)) (node (lf 136353804779672) (lf 1004411581708681284) (lf 136353804779672) (lf 136353804779672)) (node (lf 9335178535360133824700) (lf 1098971775351734308) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 9346855575561) (lf 105558217064483) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220161174) (lf 8855337980866691924032) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7852564549) (lf 1098959680723648520) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 990899681570095146) (lf 3457297) (lf 3457297))) (node (node (lf 12282159251) (lf 9150269686876188377104) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 129757338238984) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175194347) (lf 801717702841630732) (lf 16175194347) (lf 16175194347)) (node (lf 3227973) (lf 1062970471492714564) (lf 3227973) (lf 3227973))) (node (node (lf 270363) (lf 8855220865286147522584) (lf 270363) (lf 270363)) (node (lf 16040714443) (lf 115461539381284) (lf 16040714443) (lf 16040714443)) (node (lf 16577880279) (lf 945837291111481364) (lf 16577880279) (lf 16577880279)) (lf 3539313))) (node (node (node (lf 5033271307) (lf 878307492130979886) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 9298023799943902789678) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003407855771) (lf 1062972120894373958) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 134153036005412) (lf 2056431) (lf 2056431))) (node (node (lf 5570207763) (lf 109956263641123) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648923) (lf 8855401031261475225664) (lf 103916399648923) (lf 103916399648923)) (node (lf 135255904018630) (lf 1062942977795899400) (lf 135255904018630) (lf 135255904018630)) (node (lf 3359007) (lf 7305793456577180106802) (lf 3359007) (lf 3359007))) (node (node (lf 10805780629) (lf 864770297587728400) (lf 10805780629) (lf 10805780629)) (node (lf 98531217821735768159698950) (lf 120959097995276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194349) (lf 6567806579146423091212) (lf 16175194349) (lf 16175194349)) (node (lf 3408207) (lf 1098999268914397258) (lf 3408207) (lf 3408207))) (node (node (lf 1564827) (lf 864774696439644184) (lf 1564827) (lf 1564827)) (node (lf 50033618231379) (lf 122608700391462) (lf 50033618231379) (lf 50033618231379)) (node (lf 2040055) (lf 846774596413046804) (lf 2040055) (lf 2040055)) (lf 3506557)))) (node (node (node (node (lf 1597575) (lf 89619862028304) (lf 1597575) (lf 1597575)) (node (lf 10805780625) (lf 9298140881439586730008) (lf 10805780625) (lf 10805780625)) (node (lf 64327135158341) (lf 122606955855914) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298289549712696230074) (lf 9002902902068126203924) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5167620109) (lf 13086916660) (lf 5167620109) (lf 5167620109)) (node (lf 63225475784723) (lf 1080969471201902644) (lf 63225475784723) (lf 63225475784723)) (node (lf 23623368736) (lf 129755190755432) (lf 23623368736) (lf 23623368736)) (node (lf 17249050873) (lf 134155183489060) (lf 17249050873) (lf 17249050873))) (node (node (lf 29139004497941) (lf 1135020368882270286) (lf 29139004497941) (lf 29139004497941)) (node (lf 1135012671898730652) (lf 981902372551442516) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040943787) (lf 120959432949768) (lf 16040943787) (lf 16040943787)) (node (lf 3457327) (lf 107764756840516) (lf 3457327) (lf 3457327))) (node (node (lf 18143888187405) (lf 9150449830861283524624) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646789) (lf 909832138022010900) (lf 1646789) (lf 1646789)) (node (lf 68727329415221) (lf 882782499758440460) (lf 68727329415221) (lf 68727329415221)) (lf 3473755))) (node (node (node (lf 4630683653) (lf 89620398833688) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 864776895462899740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430036119) (lf 107764958855236) (lf 14430036119) (lf 14430036119)) (node (lf 141304224719037) (lf 107756703236132) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5301723143) (lf 102265520750650) (lf 5301723143) (lf 5301723143)) (node (lf 64324987297813) (lf 837769591886659638) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925283) (lf 76972793364488) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 1098993765584617510) (lf 3350935) (lf 3350935))) (node (node (lf 83572884127876) (lf 1135043458626453624) (lf 83572884127876) (lf 83572884127876)) (node (lf 17248559293) (lf 14965587976) (lf 17248559293) (lf 17248559293)) (node (lf 1135039063399416036) (lf 6272559594774731063308) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440955) (lf 134153036005480) (lf 3440955) (lf 3440955))) (node (node (lf 121506840682637) (lf 7084252369413516525592) (lf 121506840682637) (lf 121506840682637)) (node (lf 8634058124478159274122) (lf 105014769303588) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554908754148) (lf 1062970467734618124) (lf 138554908754148) (lf 138554908754148)) (lf 3342691))) (node (node (node (lf 13745036271623) (lf 107212853379100) (lf 13745036271623) (lf 13745036271623)) (node (lf 1053937981793255562) (lf 95662612316206) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033349713947) (lf 120959433957444) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056879) (lf 909824986230177828) (lf 1056879) (lf 1056879))) (node (node (lf 1224996691971784716) (lf 927847087293972544) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 2039991) (lf 963875879145537600) (lf 2039991) (lf 2039991)) (node (lf 15906676933) (lf 12616761352) (lf 15906676933) (lf 15906676933)) (node (lf 3195157) (lf 8707755008982864412714) (lf 3195157) (lf 3195157))) (node (node (lf 14429905047) (lf 6862891436130552741904) (lf 14429905047) (lf 14429905047)) (node (lf 125907571875973) (lf 1004384090159480844) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943791) (lf 909804095509135372) (lf 16040943791) (lf 16040943791)) (node (lf 3162439) (lf 9003074065242245660740) (lf 3162439) (lf 3162439))) (node (node (lf 221199) (lf 83568521281560) (lf 221199) (lf 221199)) (node (lf 16040714383) (lf 12818645028) (lf 16040714383) (lf 16040714383)) (node (lf 16577650871) (lf 1098959680723779604) (lf 16577650871) (lf 16577650871)) (lf 3252619))) (node (node (node (lf 5033517067) (lf 963877534318641198) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971407) (lf 1116988373153251374) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675162) (lf 122609103339594) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023647) (lf 120959432949796) (lf 2023647) (lf 2023647))) (node (node (lf 10134659219) (lf 1135017070347386952) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 109956800544840) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642313) (lf 909824986230177800) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522847) (lf 7453376416366379712562) (lf 3522847) (lf 3522847))) (node (node (lf 3959660571) (lf 1116971880478572560) (lf 3959660571) (lf 3959660571)) (node (lf 127008023060679) (lf 1062954524816015372) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990771) (lf 765688909446594572) (lf 1990771) (lf 1990771)) (node (lf 3195219) (lf 1062970472432238674) (lf 3195219) (lf 3195219))) (node (node (lf 1564815) (lf 9150449835259330035736) (lf 1564815) (lf 1564815)) (node (lf 50033483997203) (lf 115461539381286) (lf 50033483997203) (lf 50033483997203)) (node (lf 2105593) (lf 8707664924895688933396) (lf 2105593) (lf 2105593)) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 981891930814890000) (lf 1335443) (lf 1335443)) (node (lf 303139) (lf 7084333436405832597532) (lf 303139) (lf 303139)) (node (lf 1531287650685304900) (lf 122608164421682) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 14020102025499227619436) (lf 990907376675209236) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 702640716170477700) (lf 131954482479156) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031301390908245950482) (lf 1080973869248479284) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 843843) (lf 1099008064269221996) (lf 843843) (lf 843843)) (node (lf 17249018049) (lf 103365501861926) (lf 17249018049) (lf 17249018049))) (node (node (lf 29139004465157) (lf 131954482479188) (lf 29139004465157) (lf 29139004465157)) (node (lf 516155) (lf 9298276037806919712880) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 1098987168514752520) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309875) (lf 108864268468294) (lf 3309875) (lf 3309875))) (node (node (lf 1279038238836817932) (lf 79170474967056) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 58829979623499) (lf 120959098060820) (lf 58829979623499) (lf 58829979623499)) (node (lf 68727329169461) (lf 990900779068473356) (lf 68727329169461) (lf 68727329169461)) (lf 3375457))) (node (node (node (lf 13221666949) (lf 1080971123154092056) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 9150449837458353291292) (lf 1400875) (lf 1400875)) (node (lf 9076798001593970114710) (lf 122609640898642) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527069) (lf 129749620146212) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13892722831) (lf 107214866645050) (lf 13892722831) (lf 13892722831)) (node (lf 65424633258023) (lf 1080963973643862070) (lf 65424633258023) (lf 65424633258023)) (node (lf 1876069) (lf 801722100888010760) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 990889785965297706) (lf 3211529) (lf 3211529))) (node (node (lf 1677910023) (lf 6715299469142098378768) (lf 1677910023) (lf 1677910023)) (node (lf 581699) (lf 107764957872136) (lf 581699) (lf 581699)) (node (lf 138554371817700) (lf 7305577262904345001996) (lf 138554371817700) (lf 138554371817700)) (node (lf 3375425) (lf 8707755023276515573828) (lf 3375425) (lf 3375425))) (node (node (lf 121508719730837) (lf 8855139800492854706200) (lf 121508719730837) (lf 121508719730837)) (node (lf 59928551661581) (lf 12819333156) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147479) (lf 9003074034455920082956) (lf 8121147479) (lf 8121147479)) (lf 3342697))) (node (node (node (lf 9739988966106397196292) (lf 1116999920441557020) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315218469) (lf 1135002771930906670) (lf 7315218469) (lf 7315218469)) (node (lf 1558312547386998810) (lf 1062957277017636932) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 974959) (lf 1098976173398310948) (lf 974959) (lf 974959))) (node (node (lf 1187983) (lf 107215269298240) (lf 1187983) (lf 1187983)) (node (lf 2039961) (lf 1135012667535753280) (lf 2039961) (lf 2039961)) (node (lf 7449944167) (lf 14764245000) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 1098999266766913578) (lf 3424537) (lf 3424537))) (node (node (lf 18143619751945) (lf 702640712344371216) (lf 18143619751945) (lf 18143619751945)) (node (lf 1026930679425286276) (lf 860280996711710732) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855513644349823500462) (lf 1098955282677268492) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342663) (lf 1098999268645961798) (lf 3342663) (lf 3342663))) (node (node (lf 10551816850932691550222) (lf 7379517368183718068248) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 13893181585) (lf 129757338239012) (lf 13893181585) (lf 13893181585)) (node (lf 70926621122665) (lf 120956211478548) (lf 70926621122665) (lf 70926621122665)) (lf 3506553))) (node (node (node (lf 13624254603) (lf 1116988376039227438) (lf 13624254603) (lf 13624254603)) (node (lf 1974447) (lf 1080963973643681844) (lf 1974447) (lf 1974447)) (node (lf 16913244378) (lf 122610312167506) (lf 16913244378) (lf 16913244378)) (node (lf 9445859000902036996286) (lf 120959567183908) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12013723795) (lf 117660831105100) (lf 12013723795) (lf 12013723795)) (node (lf 7010609527555859234970) (lf 9150666034429723279432) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 13282196226605860044872) (lf 1062947375842476040) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3309861) (lf 9002902918560800620594) (lf 3309861) (lf 3309861))) (node (node (lf 6107389979) (lf 7084387473004291375120) (lf 6107389979) (lf 6107389979)) (node (lf 7896134315035445444742) (lf 122605478903828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7718199347) (lf 990889783952031756) (lf 7718199347) (lf 7718199347)) (node (lf 3342675) (lf 9003074072938827055186) (lf 3342675) (lf 3342675))) (node (node (lf 2214830097) (lf 981868287690899480) (lf 2214830097) (lf 2214830097)) (node (lf 63228026183699) (lf 12818645030) (lf 63228026183699) (lf 63228026183699)) (node (lf 8255332443) (lf 120958896734228) (lf 8255332443) (lf 8255332443)) (lf 89619861889040))))) (node (node (node (node (node (lf 1138821) (lf 878301992559493136) (lf 1138821) (lf 1138821)) (node (lf 270361) (lf 9298086838244058185752) (lf 270361) (lf 270361)) (node (lf 102158438020456222074355730) (lf 860285396771553322) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980599003) (lf 7453367392674450538516) (lf 16980599003) (lf 16980599003))) (node (node (lf 13624500363) (lf 105557411659811) (lf 13624500363) (lf 13624500363)) (node (lf 1974417) (lf 1116994970222805044) (lf 1974417) (lf 1974417)) (node (lf 1827035) (lf 1098993770618060882) (lf 1827035) (lf 1827035)) (node (lf 8658067521) (lf 1062960569982205988) (lf 8658067521) (lf 8658067521))) (node (node (lf 7748434236364146507923) (lf 138551552344140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115557187741) (lf 131948912214092) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315742763) (lf 115461338054664) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 1098999267303784498) (lf 3309863) (lf 3309863))) (node (node (lf 12550627475) (lf 7379562399781945344016) (lf 12550627475) (lf 12550627475)) (node (lf 57729259987013) (lf 860285395295158292) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577880275) (lf 945859285236727820) (lf 16577880275) (lf 16577880275)) (lf 3424599))) (node (node (node (lf 1409359877) (lf 1134996725959720976) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 9297942725255005323292) (lf 1466531) (lf 1466531)) (node (lf 1540295949585891350) (lf 120959098306610) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 139105067245789) (lf 1098999265290518548) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1171471) (lf 981884785264377910) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322978) (lf 138546787221556) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990885) (lf 765688905285599240) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 134153036005414) (lf 3219847) (lf 3219847))) (node (node (lf 83418980840614172431630340) (lf 1135024766928781398) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564855) (lf 105012755791880) (lf 1564855) (lf 1564855)) (node (lf 8389501035) (lf 129757136912392) (lf 8389501035) (lf 8389501035)) (node (lf 3408183) (lf 115461338234962) (lf 3408183) (lf 3408183))) (node (node (lf 103914386186381) (lf 1134986279256752144) (lf 103914386186381) (lf 103914386186381)) (node (lf 99740291179273090748661770) (lf 1062954525352886292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 112434676557187076642734132) (lf 990902978091761676) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 837759151358033948) (lf 2617319431) (lf 2617319431)) (node (lf 58827831894059) (lf 927827290783072284) (lf 58827831894059) (lf 58827831894059)) (node (lf 14362935448) (lf 129757338894444) (lf 14362935448) (lf 14362935448)) (node (lf 9445872513900345131196) (lf 891806189405683748) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13892968591) (lf 1135014320964337722) (lf 13892968591) (lf 13892968591)) (node (lf 16577388723) (lf 9298239979323086733370) (lf 16577388723) (lf 16577388723)) (node (lf 7852630117) (lf 120956211331080) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 103365502369834) (lf 3326221) (lf 3326221))) (node (node (lf 5838921751) (lf 7895891089861657165840) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 14967078920) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 9002677717688710758412) (lf 7584211023) (lf 7584211023)) (node (lf 3547567) (lf 990907379896434756) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615939724) (lf 783709903146827800) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1504262753983479822) (lf 122608834625572) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16712130791) (lf 882786895388770324) (lf 16712130791) (lf 16712130791)) (lf 3457393))) (node (node (node (lf 1138699) (lf 837765199141748782) (lf 1138699) (lf 1138699)) (node (lf 164933992218636) (lf 7600923345159537033262) (lf 164933992218636) (lf 164933992218636)) (node (lf 121510733373595) (lf 122610312069190) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 14765490212) (lf 2105567) (lf 2105567))) (node (node (lf 1204243) (lf 1080971125838446656) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 963875879145603136) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6912794663) (lf 882798990016725000) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 120958896980018) (lf 3473693) (lf 3473693))) (node (node (lf 10268893333) (lf 7084333429808762830864) (lf 10268893333) (lf 10268893333)) (node (lf 47834057990151) (lf 1004410478438940684) (lf 47834057990151) (lf 47834057990151)) (node (lf 1657395039200723052) (lf 891789696731234316) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3342667) (lf 9002956974950468698186) (lf 3342667) (lf 3342667))) (node (node (lf 1826977) (lf 9297978751853001097240) (lf 1826977) (lf 1826977)) (node (lf 16107815056) (lf 12819333158) (lf 16107815056) (lf 16107815056)) (node (lf 1693423836756607080) (lf 990885386442326036) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 878307490117713936) (lf 1138823) (lf 1138823)) (node (lf 10805813401) (lf 8855401009271242670104) (lf 10805813401) (lf 10805813401)) (node (lf 1089988771729391762) (lf 120959098241066) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846250203) (lf 9002893894868871446548) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946296333) (lf 10939367476) (lf 1946296333) (lf 1946296333)) (node (lf 32439284441139) (lf 105558753935412) (lf 32439284441139) (lf 32439284441139)) (node (lf 2883616) (lf 129757339156588) (lf 2883616) (lf 2883616)) (node (lf 1056881) (lf 1098993765584617508) (lf 1056881) (lf 1056881))) (node (node (lf 29139004465171) (lf 1080977171206242382) (lf 29139004465171) (lf 29139004465171)) (node (lf 105565801365660) (lf 963883575726997582) (lf 105565801365660) (lf 105565801365660)) (node (lf 15906726091) (lf 134153036005384) (lf 15906726091) (lf 15906726091)) (node (lf 3457325) (lf 891820490975920196) (lf 3457325) (lf 3457325))) (node (node (lf 14698373275) (lf 7896071233846752313360) (lf 14698373275) (lf 14698373275)) (node (lf 13490512069) (lf 882810540257738772) (lf 13490512069) (lf 13490512069)) (node (lf 16309182643) (lf 1098981672567603212) (lf 16309182643) (lf 16309182643)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 878297595049787416) (lf 2483134469) (lf 2483134469)) (node (lf 30239724199943) (lf 1116978477548339228) (lf 30239724199943) (lf 30239724199943)) (node (lf 16577650899) (lf 1062954527366152242) (lf 16577650899) (lf 16577650899)) (node (lf 139105067049149) (lf 93461307244580) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5301739535) (lf 1135014320695902262) (lf 5301739535) (lf 5301739535)) (node (lf 29140480991253) (lf 1117024657037197364) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990887) (lf 909804095508938760) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 120959567183910) (lf 3293443) (lf 3293443))) (node (node (lf 702645114753925252) (lf 1117024662070427760) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1441222253865320480) (lf 12818087944) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 8389501029) (lf 1099008059235991560) (lf 8389501029) (lf 8389501029)) (node (lf 3522871) (lf 129757137567852) (lf 3522871) (lf 3522871))) (node (node (lf 103914654638229) (lf 9298275985030361579536) (lf 103914654638229) (lf 103914654638229)) (node (lf 981897982089117834) (lf 4228169764) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135043461982863588) (lf 945832894541742092) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3228003))) (node (node (node (lf 13355835527) (lf 89620667269148) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 9298239962830412316700) (lf 129205167055019) (lf 129205167055019)) (node (lf 16644636824) (lf 909834889686761540) (lf 16644636824) (lf 16644636824)) (node (lf 9445872510601273245884) (lf 103366038798372) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 18143082815497) (lf 105564055633984) (lf 18143082815497) (lf 18143082815497)) (node (lf 1581239) (lf 9298059838636526469184) (lf 1581239) (lf 1581239)) (node (lf 7852564517) (lf 2550431752) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 882798992432857130) (lf 3490065) (lf 3490065))) (node (node (lf 14429642899) (lf 9297843639466133225488) (lf 14429642899) (lf 14429642899)) (node (lf 97926681079912863791333380) (lf 134153237331976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194343) (lf 103363488546828) (lf 16175194343) (lf 16175194343)) (node (lf 3260741) (lf 1098999268511744068) (lf 3260741) (lf 3260741))) (node (node (lf 270359) (lf 9150368770466037219352) (lf 270359) (lf 270359)) (node (lf 13893197967) (lf 122609640030244) (lf 13893197967) (lf 13893197967)) (node (lf 16577880247) (lf 120956211462164) (lf 16577880247) (lf 16577880247)) (lf 3178869))) (node (node (node (lf 2885804043) (lf 107214061273134) (lf 2885804043) (lf 2885804043)) (node (lf 11142328850567594819598) (lf 900815588086579246) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003407790235) (lf 1099000917913403462) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056415) (lf 891820483057057828) (lf 2056415) (lf 2056415))) (node (node (lf 3422773267) (lf 109956800512035) (lf 3422773267) (lf 3422773267)) (node (lf 138001394393267) (lf 9150666030031676768320) (lf 138001394393267) (lf 138001394393267)) (node (lf 66528037642343) (lf 103366038798344) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440927) (lf 882803390479368242) (lf 3440927) (lf 3440927))) (node (node (lf 1253525) (lf 79169937899536) (lf 1253525) (lf 1253525)) (node (lf 118211393167559) (lf 122610311593996) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974511) (lf 846770197829599244) (lf 1974511) (lf 1974511)) (node (lf 3457359) (lf 1062960569982451786) (lf 3457359) (lf 3457359))) (node (node (lf 1826971) (lf 864774696976515096) (lf 1826971) (lf 1826971)) (node (lf 63227757764691) (lf 108864469516326) (lf 63227757764691) (lf 63227757764691)) (node (lf 17249018101) (lf 7231925398996240449556) (lf 17249018101) (lf 17249018101)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 107212048072720) (lf 1204363) (lf 1204363)) (node (lf 12953329817) (lf 9150666008041444212760) (lf 12953329817) (lf 12953329817)) (node (lf 46734814781461) (lf 1062972119015325738) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 7748542319452104507412) (lf 2072701) (lf 2072701))) (node (node (lf 81000833945388945089052676) (lf 119857706909748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32439284424723) (lf 1116998268757737524) (lf 32439284424723) (lf 32439284424723)) (node (lf 843877) (lf 129757338239080) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 129749620686884) (lf 17249050865) (lf 17249050865))) (node (node (lf 46731190542357) (lf 119857706909780) (lf 46731190542357) (lf 46731190542357)) (node (lf 138551351550108) (lf 1117024657037197396) (lf 138551351550108) (lf 138551351550108)) (node (lf 16846250187) (lf 1062957271447273480) (lf 16846250187) (lf 16846250187)) (node (lf 3506479) (lf 1062957276816310340) (lf 3506479) (lf 3506479))) (node (node (lf 10477894764999764770828) (lf 9298023783451228373008) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1663051) (lf 1004413777510744084) (lf 1663051) (lf 1663051)) (node (lf 68727597867093) (lf 8707745985290935238668) (lf 68727597867093) (lf 68727597867093)) (lf 3490139))) (node (node (node (lf 4630814725) (lf 107212584878104) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 864776895999770652) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16577650839) (lf 122608701374532) (lf 16577650839) (lf 16577650839)) (node (lf 141304224653533) (lf 108856349081636) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5301985295) (lf 107214866579514) (lf 5301985295) (lf 5301985295)) (node (lf 1387172460461703188) (lf 864791189114060854) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1990851) (lf 1062926485121237000) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 129749620686886) (lf 3482023) (lf 3482023))) (node (node (lf 85771907383428) (lf 5756068777307456864272) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581217) (lf 105014769303560) (lf 1581217) (lf 1581217)) (node (lf 1135039063399416036) (lf 6567707499954620760076) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506491) (lf 1099008064067895404) (lf 3506491) (lf 3506491))) (node (node (lf 121508719763613) (lf 702645109854011416) (lf 121508719763613) (lf 121508719763613)) (node (lf 59928551710789) (lf 122606955348004) (lf 59928551710789) (lf 59928551710789)) (node (lf 138555110105316) (lf 1098999264753647628) (lf 138555110105316) (lf 138555110105316)) (lf 3178857))) (node (node (node (lf 13745036271621) (lf 963877533110681628) (lf 13745036271621) (lf 13745036271621)) (node (lf 1053944578863022218) (lf 95663149187118) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 67626072694811) (lf 122610312052804) (lf 67626072694811) (lf 67626072694811)) (node (lf 1007735) (lf 120958224842788) (lf 1007735) (lf 1007735))) (node (node (lf 1224996691971784712) (lf 927848738507571264) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1581209) (lf 981890277923455040) (lf 1581209) (lf 1581209)) (node (lf 16443547845) (lf 107756703219720) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 8707809052178392956970) (lf 3277077) (lf 3277077))) (node (node (lf 7896026202252887867526) (lf 7084252365015470014480) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 125357748953282) (lf 105012755988492) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040911055) (lf 120955674591244) (lf 16040911055) (lf 16040911055)) (node (lf 3211591) (lf 990902981984075846) (lf 3211591) (lf 3211591))) (node (node (lf 188431) (lf 1080947480969248792) (lf 188431) (lf 188431)) (node (lf 131405532717199) (lf 14966128676) (lf 131405532717199) (lf 131405532717199)) (node (lf 9150697582724241866934) (lf 103364025434132) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3375481))) (node (node (node (lf 9597722763) (lf 981880387217866798) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260750) (lf 864791188308672564) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029609626) (lf 1062960575552520266) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 107759119400996) (lf 2023615) (lf 2023615))) (node (node (lf 10403094675) (lf 113262784528460) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 981894675969966152) (lf 138001260109995) (lf 138001260109995)) (node (lf 108807751488355205487820872) (lf 945853783786012680) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178789) (lf 7748524321546269409330) (lf 3178789) (lf 3178789))) (node (node (lf 6107144219) (lf 1134986279256490000) (lf 6107144219) (lf 6107144219)) (node (lf 127008023109831) (lf 1098983321835044876) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852679251) (lf 9002776796880513089548) (lf 7852679251) (lf 7852679251)) (node (lf 3227987) (lf 1098999269451268178) (lf 3227987) (lf 3227987))) (node (node (lf 8191210140627507527822) (lf 9298023787849274884120) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 63227623530515) (lf 122609640030246) (lf 63227623530515) (lf 63227623530515)) (node (lf 2056315) (lf 882808890990297108) (lf 2056315) (lf 2056315)) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 1080953530431176720) (lf 1597587) (lf 1597587)) (node (lf 319523) (lf 783712102170083356) (lf 319523) (lf 319523)) (node (lf 1531270608053633044) (lf 882810542271004722) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1711438235534573684) (lf 945837292588253204) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 79174300680324) (lf 138551552344116) (lf 79174300680324) (lf 79174300680324)) (node (lf 92487031319405306755432466) (lf 1135017065582231604) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 843811) (lf 1099008066416705644) (lf 843811) (lf 843811)) (node (lf 1157563659344281792) (lf 1062942977795899430) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 46731190509573) (lf 136352529055828) (lf 46731190509573) (lf 46731190509573)) (node (lf 516151) (lf 122605479125012) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 1062960569982205960) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 1062958376327938118) (lf 3391797) (lf 3391797))) (node (node (lf 1279039888305586188) (lf 963849490866470928) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 50032947060747) (lf 122610311659540) (lf 50032947060747) (lf 50032947060747)) (node (lf 112434676557187077582389332) (lf 891789699013197836) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3408225))) (node (node (node (lf 107762072780933) (lf 783715955829489692) (lf 107762072780933) (lf 107762072780933)) (node (lf 3959808043) (lf 8855337961075482624028) (lf 3959808043) (lf 3959808043)) (node (lf 16711868617) (lf 14765514940) (lf 16711868617) (lf 16711868617)) (node (lf 139104664527037) (lf 134148203528228) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11745222795) (lf 1080966176089964602) (lf 11745222795) (lf 11745222795)) (node (lf 11437260579116744491030) (lf 864793388137316410) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7315726437) (lf 103364025286664) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 9002812842170206535722) (lf 3227913) (lf 3227913))) (node (node (lf 3691192343) (lf 6862873421732043227152) (lf 3691192343) (lf 3691192343)) (node (lf 614467) (lf 122608700391432) (lf 614467) (lf 614467)) (node (lf 138554573168868) (lf 7453151215494289850380) (lf 138554573168868) (lf 138554573168868)) (node (lf 3408193) (lf 9002902928456405270596) (lf 3408193) (lf 3408193))) (node (node (lf 121508719730829) (lf 783709901536215064) (lf 121508719730829) (lf 121508719730829)) (node (lf 1495254455082893380) (lf 14966816804) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 8121147447) (lf 81366410887188) (lf 8121147447) (lf 8121147447)) (lf 3244397))) (node (node (node (lf 79791760533807327459983364) (lf 1135014318951071772) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315218445) (lf 819750794793762862) (lf 7315218445) (lf 7315218445)) (node (lf 121510733439179) (lf 1062972120760156228) (lf 121510733439179) (lf 121510733439179)) (node (lf 14093889000144529899582) (lf 107764756545572) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10805715085) (lf 963877535526600768) (lf 10805715085) (lf 10805715085)) (node (lf 136352328237208) (lf 7896134310629814681664) (lf 136352328237208) (lf 136352328237208)) (node (lf 7986815079) (lf 6979616776) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 1062942977796407338) (lf 3490073) (lf 3490073))) (node (node (lf 1261025489527685140) (lf 8855139796094808195088) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 125357547602052) (lf 860285394758287372) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974385) (lf 765688905285812236) (lf 1974385) (lf 1974385)) (node (lf 3162443) (lf 1062958370959196230) (lf 3162443) (lf 3162443))) (node (node (lf 1319067) (lf 7896026202248525037592) (lf 1319067) (lf 1319067)) (node (lf 16174932113) (lf 134155384815652) (lf 16174932113) (lf 16174932113)) (node (lf 13872528070710259515496) (lf 1062930883167961108) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 3539321))) (node (node (node (lf 11476787339) (lf 1116999921649516590) (lf 11476787339) (lf 11476787339)) (node (lf 12953444497) (lf 864793387331960884) (lf 12953444497) (lf 12953444497)) (node (lf 14832844956) (lf 115461539561554) (lf 14832844956) (lf 14832844956)) (node (lf 2105473) (lf 108858631045156) (lf 2105473) (lf 2105473))) (node (node (lf 14161207443) (lf 119859854393420) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029098) (lf 9298239987019668127816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282196226605860028488) (lf 1098976173398310920) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326245) (lf 7748542335944778924082) (lf 3326245) (lf 3326245))) (node (node (lf 10537361555) (lf 837748701165731856) (lf 10537361555) (lf 10537361555)) (node (lf 8486430125394151096454) (lf 105013292875796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577896691) (lf 801717706465624076) (lf 16577896691) (lf 16577896691)) (node (lf 3424597) (lf 129757136912488) (lf 3424597) (lf 3424597))) (node (node (lf 4362346525) (lf 1080947480969445400) (lf 4362346525) (lf 4362346525)) (node (lf 102158438020456222141603906) (lf 14966128678) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332411) (lf 103364025974804) (lf 8255332411) (lf 8255332411)) (lf 734172510832263184))))))
set_option maxRecDepth 524288 in
private def p24986 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ed63fc865e8f671fdc32f47b18fe2197a250c7b109411ebe3d784a08f5b1eb425047ab8f56128237ac7b509411bce3d984a083bb1bcc0ee46f18de20772377c6f503b91bb637781dc8d671bb40ee40038d66000a357c6af00051aae35580028d531aa400146a58d4a000a350c6a1000541a601e8fa085cf0c7417342e9863a0ba21d4c33f075110161a08404a08f08948234fa986863ea2755c20d1d550bfe19282fe8273121c09c5025864a4092833c20b09253e1e3498f869fdf0d1c7f74ff78b1e3fda7eec3471fb93ed619d8fb49fab0c747ea4fc9867a3f22832c03b06bd0d6e1a1835aa0c700ec7d04f9988f63e62830c03d06b109de194827687b3122c1ec4251844a094212ac22504a9094e112825288e3121c238435786860d5a1dac34707690ebe1a383ae875b0d1c1d645b7844e16da166c3270599102e1a4840a860b0c9418242fd864a0bf212bc22504ad0a9611382a48553089c15444138692104a206c34908190e061a28380887b122421e42ad844e0ab2153c227054d0aae11382aa84b3089412c4383868a0e0a1bfc34506fd0dee1a2837a86fb0d141be43b1868e0ec21d9c347076510461a4841088f3121c23c4475890e11d2239c48708e511de24384769f230d1c7c850278692409a80ac22520293f3e1138fcea0bf00f43b2505d837a04ca82dc15f20b31e8436ec7db0db9415e0d181f6a0ab00d41a85053825240141a85051895e16ba3c5c7a70f151ca63ed8728a09f060c0e0504d8b46412e1a890498ea21f4a75ac0eb206137666ec8eb4a08f09c403f825481871b643e940bf818602fc010435186760d42755c6930921376e303847b0c91103e1a4840e9bb337646ed841b1d55376620c84151bb1411620c8f469e93106c20c8f48a0871a2c81d83ed0f1e1e443f987e90f3a1e140e7c491039e109a820c68b207f40d410087a903321bae3a386eaa07b0834816503b82fa18041f6845a85ff182417f5039811e3f8c0cb5023a04639d22a7c489088915362a7854d097540de3d087d98fb61f6281ac201092136ae1db83bd1b553dde7138f4f082e3dda819c6630cd61912818c33b006a049c8028350881f163c2074eb59bc23ad420b8eaca05f2eb4644841718c5103e082840ea05b1a4c2488fd7066140ae01c8fa686030c94180470b8e761c2a814c4890891409e243848908150a76111829ca04b182418050239b9e105c7454fd38d2e3f4a810c349081d407e270804909f64076031875f8f761b063cd86c08e231d7c388501b894208ec35a87b486070c941815019864a182418150178306071a80ac51b010e095a809c4c309f536d62ac85550975369e6d38d93076e36d2808c38d09860d42807c6830c3d40361dc8f4ca01700c426483528ea31e6c3a846d98f361b62804c4d30c7e16ba803c6410b6140163a986db8e761b6a694cd211a52105468a500382420662800c549064202b413647c58fce1fa43e24fff8d0a3e1a7fec5490a56159a197c687065d124e34784929ff70d14245848907051c663f087189ff33fe426784cb1ea93fe673c84c71cf53fde082841285830c7c1604ff580560d3c02f8ff38d7a1d2a7c3c31b1f0d3fc6015834e9fdf01f41d74fed8e7a3fae3f987109fd3124c0cb8fe78f3e1b8e3f486e29fcb1a3c2a383c90ad21d7c3b540a58c0a180c25d40a18142001c0524fe383aa03527f0c60708f6192a7efc17708b93f7603e83b29fb708347c38fd989263f5e3a187a58f4e1e927eac60102fa0b9a308c3250c223f4e2a6867c9fa3121c19286130cf93f3e2c781050551072e2bf84bb0b8e16ca0e4c1c903be072a7e6c2b3083603ac0944fcb898a08b27e4c4e7009a0daa7e3c0610fc71be435ec7e30d793f1601c8fc3837204da7e0c0491f7f056403144838322120a7dec0e3013d3eee10e86f70e921edc11683510b3613ea7dcc6970c893ede321853a8f7f1f543df4fb5899a00d420d835286bf12dc253835e9f67106407681289f6308040ee84910dda1fcc3ce4faf8df61b5e3e086d686b700ec1ad4fab828216f40b085e50dbf1b7c3d387dc8273181c23a4133827200240994fa780f6026a7d2c3470a36021c1d8470981ee03d40fb47019f561c02330c0cb1f4e3e94384464f8916156c1ec464d8c9a19843274f95844e3e52384c02b0052009c6e38023014a06e472f46b58d6a1c227d6c7070eb71e6c3ad435986860d623afc7f30f851d563f0875e8d471a8c3aa4fab8fc21eda7d4c4d506bd3e9e0128029005635447d2c34300460d661ca83588ef3052c0fb46ad8d5a1de23dcc4e106d11a9e35387b88e371ab438d47578d4e1d5a7d1c34306b10d761a1835c9f430d0c1af47038fc61c0a3b2c34309ae0d7a358c6b10ec93e7e3f087009f3b03647cdc7a30d9b1f24366453f842202640e1414f829e054c010453b8a7e129429d414d82a205340104f998c0e061423a4f97815a035a0edc1db03aa17ec17486210d731cc43f987e486630c6c19846b78a921a3c056820b09261e743d186b90d6e1e3c36687c708ba03541dd85668b6f03e415445b18b6e129c2d84f9581f216141544f9383c207a40e34f91830206141d94f8f83c607ac0e34f8d9af2353c1588d8e9f170fb447e4f89807204da016c02d1f1200940148d309f1300b465d802f194100b6013802d0066328a7c3c20d065d) (q (ReplayFast.packedGroup 6 0x1ccc39f510b80f64422872d0e5069d442628882549fdb3fb413650d38616434a883c183204944162c285b2a1d318048745103815e07f4880cfdb21ff3e6c06a50ad87020f6254bc68f04162a5a378c6f101a91b2e10590ad01ad058e0fe811500b61b2c0b150f5a1ea062415250fd808e08ea87dc05b02c143d67e790f5054d43e628c8256a1ef08047ed50f58b1a11d2879c76f0f453f561478fd4a1e3081c80f47238e461ea2877c0f90549407e248901f0c3d43b6397865ea0871a1482150e9847e400487482e8a1d7170c1604ff5811e3fd2874c7330e251bae0ba85fb0dd6066a873c16f026542162959084a17f42fc1d4417982f20b9a872c4fb21c71a9c3a550e18ce2192a86fc03b1f51437680f8490a1b713ac1c050d9894a12c42d950d7850e14ea86ac7870f4141ae83583c6832f045c0cb50bd9f3642ea84ac7910f3d2ace198819b0dd21d0a557c0af01a92a968578350952f151c0578ff48fcb14a4840456b8f061e7424a427f8ad609fc14487e484ff15ac13f820d05062a5a388c7110acd09fe552827f155d2ab60bf8181004109fe85e868f04fe15aa52dc52d20dd09fe24887a30f8e09fc52d8549150f14b42b34a2f830a071a378c6cd0de125d63c8876c8d971b2c06b456b945e25d45568aa501264254105856b015a035436486cd1fd61e8c24886550d0a09b4559823d047e2a1c869c183203143461058494955b0f9c1f490d1018e156c5528aaf0a5a25d4049868f0416419c3d0879f0f461e1c3b486cd0f8e0f0406a8567072e075c32e83d906c20dbc2148aaca0b3125482c8162a1a32abc34789750416296c867c495218b1524056879d0f463fac36687c72002431406a46b782fa180435b50cd8cc619ac32550cb873243262a583c68b13162433e50c78a9609b2862c25f0acd430e27d90c18d4e1be27c8cf9107b142fe35886f2a10302b42a48ff4a0d741ac06a4a2f92ea28bc55281fd21022abc14290bda05a2a5a840c09103fa420285dc0ad01a942e60ba85fb05d142de28882528ef312243bc50a38412024c387509584fa296a83dc23f05d115ae3f282850ad53f6602d80d68ad72abc347907b0ad60c3454b820d1fb2421a2b5cab3155e2a942b587e5a07a2a5a2b5c5290d1e41ec1838a870bf642548518621039a25d43f287310ad60ba2837d06f0acd42d624a905902c1428e347903920cd1fbe2a487eea0f728bc100907b155e0a14143827d152e25d452d808f0d26422a83dc68f145e428c83d8aa4a16700ec7d147ef8d221fba365c6dd0d9542c611690af8dfe1d4a7cec05b1f3942b67cd8494a15702b411f80d5200242a67f586c8a14f18041cc845ca14b02dc1e450a3945e2acc18b828304f20a144ba8a5b155e07f404780ad0a921a0c2958ff4a14307fc816509f8c2611e284ec201011e420683390810f46075436680d4a137170c0a38428a11702b4387507580720272387c3310e1e03523f7d08b20ea159a375c6210dd61fba84cc17d0c020ba284bc19b0dce035284ac6850a62410a849c4d506ad42460a0816088ef061423b508f8a8e0f1a840c20121014216341908520cd41c62fd87e70a9208fc3e18feb0e6241c4136508d831e184c23b50898dc21e622b5c23f211115962b586550ac9422e0ff9086a0f70804248902d0f3e2a5c371907aa11309fc52d50858f3e1e8c3e887c72109421e3488330a10b188432c85668e1f1b3c3a142678662099c3878740a10715041ec5081a0ce3f9c0cd507f8f4a1c5a83ec6cd01ad41ee1848a87012a41e60ba819aa0ef066c7f38490a0eb1d143e650738d421d22838c1d505d141be248906d8f4a1f2a835c76b0d9109be2a5826e8dcf1b343735043892240e6310901f8fa21e7a808c7510de540363d8879ca017082c0498f9d9f3a12427fec6af0de53fd606a85670da21f327f8c4cd20993fa605780d69fb71a142484fd3997610646714fcd8f4a12427e5c1050b1e0aaa7ddc4cd1f751fee0fe90388ff316f482147f78716407a3fac2011fd11fce19d8ff48fd31a2c24847e78d063ff23f0c31b1fb51f6e1dd900c8fab0ef480547c9805640423dcc6051fa50cbe18d832e8f4f0cec7f8479b867a1ee23cbc21d1f951d1e01a8fcc84db0c84136424b8442092a1d5c33f07550dae19e836a85870c7c161423b843e08ea11bc21f046d08e610f8238846b087c11a426f864209ba1d3c33f074d0afe18f82be85cb0c74172422d843a08b214fc223053d0cb618d832c869f0cec1a7435386760d4a201c34108050da619e836886db0cf41b643ff86820ffa203c341080d10061a084008ddf1d1c37747458e8e1d1239cc7470e711cbe3a3872e8e471d1c39146e18e8e1b82368c7470da107763d381dc8f031e9c3c046e98f4e1ba23b8c7a70ee11cee3d387968d9f1e9c36740038e76000a37fc73b0dfd1b1e39d86c68d871cec36146af8f361aba3bdc79b0ef51f1e3e487c68edf1f243b747158f921c52387c7c90e1d1dfe3ed877e8e431f6c39047878fb61e1a3e8c7e90fcd1e463f487908ed31fa43b447338fd21cca38fc7e90e3d1c363f4870c8f631fcc3d846b38fe61aca3c7c7f30f1d1e0e3f987828ed71fcc3b547318fe61cc2392c7f30e491f063e087d08ec31f543b046c58faa1b123d5c7e10f551a863f086a08ee71f843b9465f8ff6197a3f8c7f50cbd) (ReplayFast.packedGroup 6 0x3eca18cc28d063213442678c1e86332d0c606873b1f56313c62c873b181a2d0c7d58c4f16a62f9c18c8b68989f2f9c8448c7f189e0c6601b8318989f313c64c51a5801e027a8d1c017013942268448b8aa1df005c004809ea11302840df8b9c9f571cec01b8c0d16862f9c0718b6916a60c6462ccc4f16ed0c6615a8318989f0c941938b328e772d0c62c4319845a15dc20c80ed06820a5c10f83190dee1bf437d87730db21f0420184051f66049c2d185a50b7a05042fc817703f61a042f28fab0fba011c39d81dd0d4201c422e4c0d864a0c9c87742478462091c3d54c0b808e018a5a1c325064e43bc5a14b8f84061a248404b43971e2f9c192832716862e6460684151815303601b833b052e138c19383231656011c1c687c90ea61d2c36186a700c6450c8094c0b96662eaa5a1cb8f006e0cec14b84e317ce087c62787970dee1bf437d86d90ea21f04605841b1f6a1f245a1877301da15dc7d981270f56100c20285a503f605041ce85f91fbe42240b04c0b806e1e5c37e875106762f9c6058b69082e1f245934c0b806e1e5c37e875118162f8c19d8be7181a105c63cc7c9166d302e01b879717ce0c941938c0b1666321a605c6fd0db20a5c2718325064e03b420b81290322302c1568009002e314e071809c981715d42c28c0a989f0c941938329056a0a9415380170962161412c8b77183209748aa8c9c98170cec14b821f0dee1dcc3d584050a0e14242288c9d22ae31e25c7c28d064a0c9c60590ef183e0ad45c74c0b97ce314c1a08b65052e138c146821f064a0c9c19482a521de0a9c60f80e7002e2e3c2ba84b10066106412c879718161bdc3b987ab080a141c284845118ba455c62751a1864a0ca42889174a33f038c8a3519d8dfe1e5a8cdc38b22f54666030875f09f1465e5b2825b18152cf659e802b004a2d9259ecb3d00622c9a8cac4e109f1464e2c19020a32308b4857834e977303ac0768bb917ce2f328c7cff306a146360dd809ca31700ac1a88ff300c146263ad86f2a30f461c26284c31781461e62c84d117a946161c690128f131dbc3c4517789a645da8c1c4a3095a14e236fc6df02bd46062af84f8a2ff1f042d1517d8ae20f9a75ac41b1d6945ee0248062a2f3056422451778a6a16be25885ae98c300140088134954b2a941164c1f864a0c9c6308b33183d45d603d8258a0d700ac1c586fd0ea21e9c1de83b720d545ce065855f07cd41ae270838b00921bdc37e86f90d461b04353879b00c6018427c8203015e1584835517182b245be2ec8448a2db146c0438258a2d708b48acd159080545a601482b10f2d430686084f8a2cf00141ae51658a120e9a8b1c0091f414586350915f8dee08b28aec4ad07611cb67e6872ca18713148618796a2b71d5c3524bf581d60abc5fa51598ef61bf28abc50f1fb9455619483230ae2038c14551538dfe08b289fc5d9089d44e61e58fa4a0f3117c7ee4c03872a0d5a5fec1bf064a0c8c5fcc64106292fbe26b906297d7160c2d64be7864a0c9c082858f05592f8e1928329226d2ec61928329216d2dfe0dc830e966716141534a81864a0c8c1874297976244e45f18297055e2dfc1588c03064e0c8c0b78a798be60b7a189d13f04590a5e89c8be317fa13141898beb006e1e5c37e86f90db21b043a886a717de0a5c1c68b32852f0c94193832306a20d3c5448a7915020a5c83c8c0308362dfc5fc90e7037a2f9a83cc327064616442f9827f05be1a342df815902de17845998b7f0fba019409186e90412024483c4f8983763e225f7cbeb064e0c8c1c2915305be0564599806300922fba8a9cbfd0bb245245f7c39317dd45162c1863d0b690c4e5998313070a2ff42628327064600a43cb86fd0df21b0435391450bb20b7c0ac9152a28b0e1427d84e12289454e0318049228b0e3c5f7513780f609425fac1271f5e1e5a189cb3306460c9c89b82df17fa131489c8be300521e5c37b86fb0d461f042ec831317ea2ff48a9844686270c94191857d06ae135c60185a30b42106430b8be716fe0c4c5fc513797fa0b7459980290f2e1bdc37e86a30db245145fe82dd166605640b78b7f226e049c20c8bf5088a454e212842d17de45461c584e1229f01241b5514d824e452e7d7822ca2930e1c2709012a28b4514601514786520c8c145514597f2401c5f35139864a0c9c19182a7054a3f3c877858501ce2fd45bf8c0308320ad401984cf045a1bf437d86d90f82049c89c914382b245062ec82dea27f168c3e086faa27b15e42d1513b8c7e0c4289cc325064e0a9c2ba85850b46300a89bc325064e039c07582a517c50c4e0de8312a26b3e6c8685133863a17ec3d8470f84121c3a898c20d0416262a2c4c58d0b1144be81b85e6a19302dc864501f8bf21a14100901e8fc7018c3f1822ca25b081c895c15f0dba1e8424a5129831e184c23a51278d0a407a557c20b155d44962e181470585448e0a085bd084d44863948734a23f13441a8478b827e16fc16141cf8b7a3dac3ee87a50f16073a88ec52b0c45446e0aa843ca23317e48214f6b8b7a17826d3c17f03811f6e6d387db1e860ef47b540ff820603fc0fb51178d1642d610390b4a22b0c940c181f6a227060c181510d847e4432888c20d0e7a0cb2875c14721d5426611f9098a21f06bc384510d851e3aea39fc20d047e18040be832d05d2))) (q (ReplayFast.packedGroup 6 0x56c0ed86ad0162121472b40b18e3a088c14e80b1053d076e2018425089502c618f86810e0e076c271804704721aac0588fb083b70b0c393873304be0ba20cac57701da0d045ec8e5b05661ad414e829f0dea1f4c2d285a30d0217ec2ec85db15661df436d8fb3024e06540c9815b0c421fac3f6872903ba076c02582c28deb15dc07686d90ef6049c5c384028d6b15dc38e87190ef61f3c2d185d91565148625184bd167215dc07684a7094a0d0415482ab0d6a1d743be87bd08061014212845107020ecc5fa84e1071601241b484f911de2bd41cc86f50a423a1a5face611d020bac5e8c25f1c8d1ad615d86b5171638f412f8e3305d638ba5d0c403080a1094228838108fe39f2559c57701da2acc2014b8387760e2c57a4b398aee03b454dc2b516711b562bb80ed06821b545c18a9b167308b437b86fd0df61dcc36c87c116712a6e1a0857717062e842bb80ed0efa100c21283811aa60e2c54d4ba18d6a2e841544bab8c12191a5d0c2bb1a922e2e27190fc97070ad415482ab1ab6353c15d82eb1a92352c10f84e3008e141c80d46d58daa0acc15a8d4c8dab15dc0768b83024e1b4c36a86d70ee61af437d84030f2e10941c0919b1aa52e0e0ac857701da2e0c3b987cf227e168a200c0ed094e12f42518023001200142008d5d19722e2c6c1857d055e2fd411681590dee1be43b986a7080610941c0844b1b4617645cec4e1071613ea5c5cd5d1b7a0aac6c782eb04ba35da200c0ed094e12f401180090682100474d8d2f043a2e2c78682a905563cdc15d82eb1d723b84271804700d608ec5cac7030d492e2e07680230afa0abc5fa822d02b21bdc3b98b8388061094223440188020984671440181da129c25284a3004600240038005068209845c183bb1d120ecc1d886e508a20f1474184e1071601241b488ef0eba1d6436d80030d5a02342008125170f10940ac8446970703b457a838b1d060dfc1c083cb078a1094744806d0a0a0e9c3b186ad080615f472e82ab1cda0bac12f8e4c96570eec1d34363956a0d8c1cfcf851d3209846dd4363894a12f425180230012001c00283631d2e34ac6dc82b5170615dc0768023000e00142018405084a11441c083b31ebe3dbc024806d16d90d8e2bb80ed094e129425e84a306822cac6ac8cb5043a0ad45c38b6d1716100c202842508a20e041d98d9f1b520e7c57a8363088a1764282917f09412e2e15a8b82970f03b40248d9f070210948b54b83a2a61df25b6c2b5043a15dc07683410d42000c36987cf0efa2ce609385a30806056459c4b2b84c22cac1598e591cd20aac1758b5384be392a595c26119be15dc0768b2b08061df43b986db0f9e3ecc2d281910c2e12147484b2b84c215dc0768341084a0e0473f804916a62bd447c83631656101422883b31d0a01b42828ffc96571df43b986db0f9e049c2d1815916552d4e07683bb1d0a0ecc2288447080a05643be8b4f8db6049a59cc425165717642254ab59c5237441308d42956710942224a81877a0d3a53dc5d522351b9625284a307960dfc00783b0862b00bc0148caa848b0914116429996c22db41928323037a2fe2118c4d1006e08b2117cb8b045e08c2122c7190ded08c65b286e518a908be5c58b43063209145a9831506322d7c1178b5d01d60abc268803706760c94193832914f62a0c52b8299045a1bdc37f8230845f03ac1578315045d1bae359873c845f0a5c1928327065229ec541822f14ad0c5620d8b6d16ee091e2f99006848b0c941918245048e2e1c20d8c2717a230c2123c245048e0c5464586e5837e2a0218ac29709c60c545ce86e517fa2eaa372c4d1006e0cec14b821f0af20ac420a822d17321bdc3d585010a1241e45ca431589a200dc1938323055e03ac20d822d0dfa1b645408191037e048c648815914f10b8e0ff8ab2857b038c050424797c60c941918b830836303c5e88c18848b2f8c2688037067609146038b83055e091c11686fd0ea231e2123cbe318250916122824718562e1c61882b509a200dc19d822d0dfa1d443e48b38848b091c268803706760a5c10f8315048a03ac15e84e317ea08b437b86fd0df61c6436c87510f8204a43e481fb169e15e42d285a30f560a7c34085070dd50af61238245062a32642688037052e08b42bc80eb0dee1bf437d87190db21f0414e829f0e8e049c2d285a3057a0b8c0fd8681033617943ec86e4848b0c545d084d1006e42c455a422f848a08ba55ac33b0f922caa18ac2b1055e2eaa123c3250646091c18a825d062218fc5d3431580ea0a5c194825d062a0abc0758ab514ae08be26880370676087c1179160956b0c941938329156a08fc5304315864a0c8c89d8c2e848f091c6118b95055e03ac18a825d18ed0c562688037064a0c8c31f8314848f097460f8ba7185e134401b82af045a0cec1234315862a064461dd14b0251307e31f8c0c848f091c37b4bd1837e2fe25c5cb43063230d45b08b8b17c630225c5cb8b04ba31125c5c03709a2306c5c582af045a1bdc19d91a11812091c20b841b187630fc5e88c48848f0a5c10f8325064e0ca453d8a8314ae0a641234231852e087c1928329046208bc37a86a10a02019c12c4c0d89a6143c29e4bd189a64512037c5f30b61012e10f806f0096000a2d7c4a50b5d0c6618c8b4396ae2ef41928323061e06fc5e8473b8322) (q (ReplayFast.packedGroup 6 0x2c2a3f5c7af0416122c1f28489090e05bc1ca84431746316c3e78c7507322c5458d87e1891e1f4e20d868b225d1f3e243848b1fde1c145b983bd192d1ebe24583e50912121c4cf89a313520e643d78c748d7f122c1f3877b0f9e1224243848b0d7e1a3c1f1816f072a110c5d18c5b162a2c6c20d85e7206e123235fc0cb09160f8c1c28b490d7e2e8c01383950726316c634804900be1aec36186a30ea60dac24b83510d8b106c20b8c9b0eea320235fc7cf0d1e1afc24584871fde31d43e98399011204242448c8d03761b1452147d381120424244848b191a06ec52486c582ee1fd235fc77b09160f8c5a483850f9e1a3c065848916e61afc3f082d715bd1afe34785470ad21f2c3d284910d1e151c2b487cb0ee200940e882011fca0f1c024839900da017c04b86c50d7d1f3e244848709162c445848b19073231d41f187af9fde1c145b98c97077a0e5462d477da0da15a23bdcbd70912122c502877b141e151c34785690f9a1d147c389f10666310a3bdc285050e09f44f8894713961a4c1068331015e1d0c39e86cf1fd642ec12d90c68eef0014251835c8e371c6c5b140fb8912121c07d47758b06409a3b1c1c108fd03ee07d840c8eb312248b7904c8e770d247fb44818c8606f4240471d856a08b238dc6f516dd1c16243848b0a1e0eb237ac4870c8611f236bc6850c451b56309818f060515ee2bd85fb053d1b4e2cb87e90d6b40dc2f046ada1c613e2355c2e104ad188602682388b43096c676457d8afa0ac41598cba8afb32f415a8cd28a4b12c412b45218a2214f2284c5110a7112862b8853886c7146c1d943559806000601d803d00460024003800509ae13541aa808d000210641228d2f1fa6098465c4245800a001c0048023000210641b18dbd083212f46ae84a501da09746bb8d8f04ae0b8417582451b050d8e00280070012008c0008419073e03b4252834106c63a6c12f8e4d1cda095c12a82e105d609a472e8e3f044615f4271804704721c1c38286c10d5e1c6c045829f02360172241c55f07c50d8e00280070012008c0008419094a12f413080ed0046001c12d8f371dc2095c17082eb1e1a09162be82af048a0a7a000c001156902c6227839b0d3619f2000c0010161076e0b8816903ed000625384a5097a128c0ed800106c612941308dcb07620f1424183c50f6e1a8c2ed83cb1b91120e25e86e51b920e2c02485db173a1d742ec86c31f7e113a203c47d030a1212200c47d090a0ffe0c284788737113c2e4844686c738b46e98e1906c60ec437b83c50d46176c1e58e1280030d0403680011c5a374c10e83630dee0e6c2848de907fe37d407986a1008e377a1ffc2ab05d638021cdc3630df61f0437b87550e32389410e8577174a01b41a087ab09be137427084e31c260dfc1e283ab08a20fd422986a1008a11f430b839b1bea0654700439b85620a742d085dd21da0b0a1b1c40122d237d2000c3410a0a0eec1308dd50aee373c1b187630d621d84356839b1b920e0421285050682000437984e31b7d00060008223080e370c22881951b890e6e270838b11da1eba1b1c3bb0a0a01b41a0812707520f141f683f506fe3724270838b00920dac476915a83b712946a28d311a8e0e6c37b8f9f0941023625384a5097a128c0118009000e00141a08363011a02c40ed8d451a62351c10e857707361bdc35187731a72148469f85050f56138469e8381084a120c1ff8d3708a206546a0452187660ec422883c507fe176c21283811a79128612e8d3504aa09a4699839d89c6011c11c439b894e45a469c8d3704ba0e7469a41db894e129425e84a30682076c7168dd30aee08742508e130716012457a839b0d76024c030439b89c21a8c3d585db07360f141d88e1889430e042128483080237d2241c57701e645648b4440184b638046f4839d85d60aaa0edc4a5097a128c1a082611baa15dc0ed8dc906fe0e0437283c5084a372c28283bb024e2bd447c87630d621f0435686f307fe13c4228859f1b9e0d9630b847c83b715dc1a084e1071623bc57a83bb1b960ecc1d88451078a176c3ac87570f821ab43d683ff0a4a10942cf85d90889065623e847f06160aaa093c06d0a0a2caa058cccb19760984650408d894e129425e84a300460024003800501da10042bb808d016233846518cd5024e1df43b986db0f9e06541598cd305560bac12f8cd0832b15dc7d985a50322185c2428cdc824f0d042018405084a11441c083b319b2336c270806d0a0a0eec57a88f906ca3ff2058c57701da0d0410e82b5016232dc0938403080a10942288381076632b465784e10a0a128465987c10dae16947d986170905049e15a812681630ad40588127a33a1df2058c261056a08742bb80ed0682100c202842508a20e041d98d1b1a3e13840368b6d1a4e0d9457a839d09421b5c39d847e811b15dc07684a7097a128c36a8521153615dc07684bd09460d040ca812704460acc05886d90ef63ecc0c88ba10716012457a808d0d5d049e25284a3024e1dd43bb87570ec2076c1dd8e5507620f2c1e28e530bb713841c5804906d1076e2518af50716394c1bf86e5078a39540368505074d049e2018405084a11441c083b31ca62e0c72a40b18fa615dc2d185d901621b4c3b98ab281631f4c2bb85a30bb617640ca85a50c32185c07683411f66049c0c8819302b2) (ReplayFast.packedGroup 6 0x2e04116807b04ae095413482eb17120a4c11b4b41890e122c03e83b4967314142838b9714862e12595c385074e0d6c5c84b0996122df40208b5500962cac8318b9096572cac3e7c7cf172d2cae10e84c516320d0401b83b7069e1d243d585750e961a9c80985d90b652c9607183e6963f122424385770af22e6c39d8b88941f06ec5074b1b85520c124e9c5710a750106020870513a52c263ba8b9a93a72c244e980411486097c5db4b0ba1c6404a584c9d317b92c062718c009493005c09749d38082274c521826104b6305a4e9c705008102d61c687a6812f032c1c283e4808302d4020809713a6292462349d3812e274c0204ab58b7e1ec24e9c261090e274a524c4871491274e5248bbe816b025c0208b0f016a00bc58040b593a602d2240c4e309f102d6240804b161e2c2407d80b500962c2c0de864315692c2e3a586a716162fa4271918516752c2e2ec89fc89032c3c2438481186d2c2626284c317852c060188bc28d8f144412b40b5809602d43638c71082a31ea363c48907720d3c1c28b00816b2c2c05a456189c62eca05acc7118a22d0463d8341082a1f2204bc041172e02d42b08b910062012c26183b9070e0d3c3a687bf0ea61b1c0368089090e122c23f847d15ea064430b8ba9012e14148b985328ac30224025856116120eec57a8ba896130e545844667890e199c320847c9613122c1f183e505121dee81e8ac88ac30e2c59640b5972602d45c88561175213541c78489091617f68b3837c8ac309845be43fd8d420ff43d540b580822e5c3bd8b81043e0cfc0258b19098600c41dc83a7069e1d445848ba90a0a1bcc2ba902717360fcc0208b970ef62e0410f804b16320ee401884c306a61d4419f86f30bfa02d41d3c38d165902d65c0821f16320ee401884c306a61d4419f86f30e921d5403683a70e961a9c27c8b8116322c7c2b085630e961a9c3a48f9f09f616ec3da8771079202d405b82388ef72e4c0f381ef0112283c0e08b81043e01b419f804b1632121c3bd8b9b08fa1bd43208ba9175a12fc28283bb0aee42fa020c041173d2c662718b808eef1ddc1be4b058d4a1d5c2ed4b0389122c060b7844693fb05bc81448f989c62fca3f5c5d922911b2e05786ca87f3138c5f640418fd601040178bd28083324c07d8c7d0aee012c2608c7300da23e458c8b0f18ae10541dc8489090e122c5818b0516020d4c1fc83a100821d2247cc06d067e324c0258c8f077603ec63e84c10912121c8308c57168e10541c687a716062c1447c89fd0e912c6610e8bd2962318fc62049fd87f20d9e3508bfb008e2d1a020c755067e0e9c35087ab00820d9c4fe47eb97a6098412d8c8f18221fac62045218c7e148256fc5110a6d2ace347906e940f41b42b349fd89b63fec63349cb81f20aaa3f5c51109a618fc2b885368f9f121c2458fee8ccf2fbc0f381ef090e417c3b1404b8cce012c24481590cdf17cc22440c3809a139c1b4404b8912121c64d804b0fd6316c3e784cd139631d464b83b9191a2dcc337847f08fa06440dd8617174600d456f89a919020d247fb9027185a15d406149a98aee23b47d9404b8096316c3f5c66702b21afa3ccc03b1f5228123c9c48b072a038c1f246bf89121afa3bdc489090e10348138011095e3fea3b0c3e50ddb0a1c1f146a98d521d8409346bf872a111a025cc9b0cde1dec025457ba06e1792025c66702b2267c64d804b0aee13341a9874f0f8227f42cf404b8d7e326c26683530e9e1f043a487190ea6199c5928489090e32041a48ff7185a2acc2bc86db099a0cec159874701d616942d181fb02ee15ec14f829d08b604fc3c987990e521ce4377878b009642e2362c7870dd91afe2438b048ccf199c646466f883610545038ba28ccf121c23f847d1622199c62d87eb18ea0edc62181bd061a2e8c3628b148ccf1fac63a8b110a3e1afc3378667090e2c4c1af8c81191a26a41f68a0516e60eec23e847f0c8e0c3458ad03d15a528163378667090e11f423f81bf0c8d26a6646835f19022c4c64d8b110a3e26a4502841902de2e8a502c487140a2c121afc489090e1034813800906bd2c4e2f983950a9d2b7e15a8bd681870acc24390df15be11f423f8c5b0c2e064426685a501861d1a588cc97191a1bd462149d38c7a274a587c4d520d12c2e1dc83529613022457ac1e703de121c23f86f503812b7e24484870836106462d8c811f5200242064ab586660c5a559c0fb17452a6e5a78752949306f423f4a43890e122c043851b076928562c282aa941f121c23f4a0781f632024d4c9a913fb185c64689d3890e11f24d4c9a9191a1afc2448487140a27f44fd83ed1902409c20780fb0b0630b45d18c9b0566274a502c48708fa11fc64b866f0cce272c62d8a0318ea0eec5b981bf17de191a501c48709160ebc1d68007094a3e824e5c7cf076e31d2059c0b3016a1a824d4c48709161c1463a89a9142a281c1cc8a02935332343218c4293470bac188499f8bb240a24a3c489090e1cea477c2eb061d23b606185a48fd7121c2458fef1f4a1c145b98c1504be325a3f0c0b7218d1dee01b8bd68d7f1afc143877a8fa702dc2a58fec8f5f03b42bb8ffc8ef71dec3d7848b07ca082c3f0816f1746122424583950886123c62d8b0f0fa62c4a3f0c77b0fd605bc24487af0416122c1f28ba3072a110c62d8b030fc2)))) (q (q (ReplayFast.packedGroup 6 0x15e4075829e8d5b1ab41a74b4581d60a725a0c33b1f7526a620c89a8966b081c82c4b2b84063e72369c6810da52c86264906a96331a0c88e4b138d0a43c2580c2092115177610585dc8937130c24d4aa5816e432a502c17d214d280e10490ba933f13444cf4315806e0c523eac33b0fa91f2619d87c893ab121c7cc411382262ffa4cfc037069d02d626180b491f3117c1d947eb837a04da3dec709026d1ece2df82c08793124487983c881c3005c00480e1036a02723ccc1e903c2070a3c6c4e906fd013e02781f68f03106c711440d81d610323acc4e304711c6e38d82b1055e385238dcdf1056a3bf2382c7051e160ad46f9470585620abc71546db8b120aaa362c48b017a07da35fcf13076e3c82355c6ab0d7e2a3c08a89ee8d7f048408b89d08d5726d4514811b146d199e14782b68bfb146c043847b0765177605690ff20cd168e29586830acd15ae05785470791119e04284670765158603d825689e31994336864489bf05dc26ec2010335136e3458f6a853b15e414e449f8d16081c2b59122893b0ad41598bba89370e1c82a440d806630ea201c4430b65088e269851104450e9660e82af177d044e0898041046e2d6c07d8bf7074a1f3c6028415093a2fb21d2c113046e01045ad8bb3080603ec5fb84c5024a126c602840d0aee056424e8bed070e0e943ac449d8f322fea24dc11308af1f3c11b440d822608dc0208b5b1766100c0b789d4880700e43e78c0505622f945f480f91f85044e0928113076a2fb42618387074a0d443a986c30806044c09283b517da0e1c1d284c306a21d2c35381590fd640a2201d17b16690ed624486bf072a0b7422243a5806e2eca189cbef0f31044e092811306260e941da811b08061dd420b8c7d048e30f2201c033098a2cfc61b87f718ae176480343b5874a0c4c01984c5022604942448403167e0e2c1da44038eea00cc2628489082e0e1c5a283b5845a17cc37e84490d823f021d2c11317da0c4c0198113021204940218489090e122c20d902f06923fdc20690271866039c00b857509620abc1da8c7b16a2131410e833d009208b437b86a30d421eac1d285da8627044c1898bc308362f7a189c3130eea2f3a189c113082e2f0a089c1250626129c81384d708ae135450281128627049424484870806418c189811382262d1420c8b1316a1044e084802d14060d2c0898bcf08322c4c5ef411380920e2c19e8043043a131424d917b0fee1aec36186bd0bb21a8c3de86f90bb60dac27c822d0b7a1a2415a81130bc21a843ee8781083a0fbc3d583a518f6401c61c449b898a010c0ac811b045a1be4353899f09f5100e2018b1308af324c20c8c7c880712242438313a2c61032092cbb3024a1c6c092823700822d6c01c8c0104ba2f845f480e303723e9a092c489091604941898bf70832105c602840317da0e4426b85fc880731343338c66862712242438775081a409c6028009002212bc20d8ffb189a41947d48b5b04c231b2092c31308060492189c0ed01d60c4c5fb858f17c904965f88345166a00a4262822d0df21a9c37d87c10dfa1d44244914d02b2115c1c2844d0bb217cc60281250b45115e021848906a213ec5f685d907221132201c2b5055e30145f285850be62fa48048c0117e2098412e8b5b17c201ec1758257055612b40088ffa87f3430411643138912121c07380ed08262fda111c63f0a6d05760dc9074824b122424385770af22fdc7fb8be4821700cc38e40458e32088c3d5829f0a021aaa021c4e3166a0c4c2718125180a010c020823716b615841588be501f22caa021c4e109c6049460284db07f20e3401583131642137c24b849b08360acc1a887490ea61dcc36d86c317ca251c5fb804301da0112021c4e3024a301418982b317ca251c5fb84db07f20e34015849708360d443a487730936042c202815d09c2138c26d83f9024a3014189841b0216010c590815b09be126c1c6802b092e0d443a4877305662f944a38bf7080610a43c686ef0f0e1d2c35384dd08aa115c47c87b30e0a1774580856309fd010e1c6802b092e0d443a4849d093e010c35080a92315049627084e30f9e2c642f984db07f20e340158b2109be125c24d84890eea11245fb8159082e03b41a887490ea61dcc36d86c3008b100c202812502ee019403181fd008a010c362842889b7136c11b83951605136e26d837b0626138427184f1180a17cc26b85b30b0a3084157856089e30c4c15a85608627138427184db06260fe45f8837b8912122c1c8837a8627138c18984f10836105c5a08c0489e30c4c01a849709e20d443a986ff045a1582278c4e3071a2cd2189c4e3092e08dc2b080fb0f9e00dc5fb8c05082a2a9424b849b09e20c4a5a0c77517ed2ce60dc80a096573f145f44b259f3e1aea58fc03715492c2602384fb0e0208e23f1c07b04a91c6e02083a70e351f3e2f989fc8ebb1b0c3ae47938052011c3f146f589a616ca1d3c48b0ae22c9211bc23717522e7c37a8b8c846f01045aa87cf009601045aa8237074e1e4c5c8423796fa087459c8237175a2c7c0258b19098a0cfc379875116122e4401b83b7069d2c26020879316a908de0208b55009608dc1d38b2b09ae2e4211bcb3900962df4262821d163201045aa8b09094a135c5c8833b006e2d045cb83b7069e1d243a98f9f0f561bfc12e8b85171a) (q (ReplayFast.packedGroup 6 0x8241984faf8d12404a091c033045a3ebc0914f7b9ef63d4a860c03d1f4514de2868536a0371a2480d47718fc243243b88716a17f105c6d650b1880e2d242424ff189a23fc2826c51f209937ce2ea8df2a14b152c852479780521e5a23bc60708ed429e185910687fb0d041fe478d87a21e32764ccd11d913916853826104be3912853cd7104ba3542845c92512520fb448e4edf9d2e3b7c6dc4cd199a2353c12e8d6e99a30984668506f9cd2362c12d8ec6a097134401b91909ef73dec20b8e2a9d1f41bc6a74dcd9b9a3a3c6ea4dcd882a106c6e645a7899a00d420d904b0b4d281e3478a0718f5422653d84489c8713141c580491f8d325e1008117192d334612f8e42994f329c12f826119a1157627483d10ab93ea67d48e4aa0ef32b41c38cb49ec30e341c48f6080eb01d48b2506f9cbe0ee4731506d82aa1122835c04d1ff93a567458dcf08323a52834c4cd1d3140c60768417206141962628f849fe313242618e969a4b131426584d11ea134660158ff09a2703ac0768cf6998b344c6608cc5082a3332689cd130836105c6924d139a3210646894e8f882e3a3a831c5790b49417e2bb85a4a0b739cc6e384191cf5137610084dca0b3113c222814b0879329e653825d19453b7e12d8ede8b4332dc2d08ce0a0ab011c7e3c0291f8e08b2032c7a7005601927e2c58f1f8941362648ff8980f08046034a5b8d1e296a820cd8b04c239a2764cd8d1d92096c7355027847e1f8280dc49309ea1df2809c4f50ad1403670e84151c1140262688c1e80b301640b04ffba0da15926cfc3891b3d065e0fd81969fef138c8614e7185fe39c48124fef878234b63b4879e970b05cc69647398d162e1426d43ad8a260f341d6465f863a16fc147865f0e5e1ce4173c7b303a60b9a7f3c20b1fcd3fb62cb91269fcf024483b423b809a08ea395c36f08791c5638a872a9fcb067c382871b192230627e9c7d10c3915ee34585bd0af53f16082841087931a141e44fc386f2014a1b9c37300a5336e336867319b5316e1c39194980f05d426e46798cf619e433982cd03ee301c33d867901fa316a7e0c5b30c8938361dc8e0c9cb7374c1598e5a9f7f2a4453f8a9320762a3a7ddc585055137d61588df4817302e402949b5841a080410389b49f6302e47d5c15100a53ea625184a50ab93e9e2648b9680f301e403b81f69f3b001400380c89f33040417682a49e43145412a4f0b810607da77ec4b9082128de514859b146d3b86112822711c230844584ba5974a40d2744c51504a53a1e295852d154d37466e881d3022e4102741c227059939fe25784b10ab91b7e09f85bf0dbd39c60c582549cc30e4c21e4e5782ea400a72ac2070da5394e2858536833314543f1415f83f612443d0879f0dba1b8c0cc815e9c97142c29c4e478d02165c2f04df382aa37cc53d4e15801a006c0514e138236166c36f4df38b1e0b326f8c03902613746103811720b640d26e5c141093e3dac20c912a9b9318040be845a8ca739fc1c48e768bcf160c2d945e38bce194c2f14da38d0a12326c0c185038535562cb861e9a7b03240fb4d378402255a35ac68b0b361ad2699c0950f15137626e848e9a5b0fac23c4d1d8616191a67fc07f04a933b6810847899c7081c20d8c9692eb28144ba8aa499b711e40f4843c99a7046c08b8a1a997b081c09f8c969977167413f46b58d6a123264dc34d07852c4e10386d30b2e195c589447788f611da36fc6df0bc1188e34585310b32188a008c0170022032264ccfe7091d325e82d848e8daf437436b4c918e0a1c6c1c5819e985b051c21347058e0a30b46488e9889bb3f9c26e4c19809245443aec75d00c1067e0cf8c1899230acc15a8e58991b2fcc31046c584221b12645c13f2169320609f87b28d7b1af4352472d8d161cb263fc5bd08511cb6103872c98f71a3c2464c2d8e0a374238dc71b18591e2e10090768e5b1cb43c54c79871a0e2c7374c75871a3392638c03706a531b6384815698d319ec33c8673059a0bd40fb4c678b7e179262dc10103ed31660c78187082131563db8f9f0c413146014802f196d313e6dc8cb707163682626cd2b1ea20e247af4c478cda1994185864a81a312547cd80d08c43139c3104c439ede36e41dc8f508afb0404603419f8afa33341578cfe833b06740e6819e987f0484820419983a6066261dc2b11b0130e674b8ce1071a39e2618c2b31b8130b67418dc90566394a615ce791ab60ee47434c278d1615ea611c52b15b92bee295852d15f530860c7830480cb3fcc0324c1f808e2e5a380c4e3073a1c0427c4c198afa338a60bd03d15d1305668e8d2d070e3462607c051086a0e02603c2ed0555301610385bf027e1a2c24a87a10dba1ca43ec87b302be0acc2f04c018d7601825ffc11b13190ae608d859b05712ff634085990bc12fee3458bf9840e12525fbc2b31c612fd61db87a6974700e45d14bf38e0e1d6c7e44bf18092462a5f6c02719ad2fa61c58e8097cb046c0af4be1837e02825ecc709025d2f5e1c5838d1e792ea63af8060974b18048064ba38372468c097457b8af612525d0c5f3089d2e5e0158061170f3fcc3d34b85a06e12525c1c18306012e063a880b496e72dcc73883bb1aa12dce1de83b71aa92db603d809e96b73d547b883b91b792d56015838d169f011c1ce8b2500c12d2610881c0853f) (ReplayFast.packedGroup 6 0x2aca728c6cd155d0fc613e8dc307cd05160a283f1084d391629485669b87156c6e14def916617e46f6d09f11c5370e1a28347018e0f626c0c1e903c2071269ecf73082e388a692c345068e15441ec4cf9896e12a42d68343068a0d2469486b91eba0e247a74cf79e5e3b1412e8e6699eb08fc63e4c9387163cea647c343068e1f6c47d4c0d895212cc1a18347181a23ea63ecaaf21521f82639c01b001a027a327c0c70c9d31b613c825498bb09f412a4c2b841e44525b9cb731855315e1078d809883134c29c4c359c0239ac15a8f36985319f423489fa982318dc315867c981b14e43ed4bfd82ea34ca44fc20120851bc644f86f08a17142c286867c97eb01e469e4bd38b3a1b5a5e0c583082116ae6928ff11cf212fc73b45a98b5216ac25d4bab8d322eaa5cfc035069d1ab626184e30d5927be34189ee963f134458f4b958c7a4522000cfa300020d5a585c20b0fd11e262de81410a8e02bc1e38789084d28361c68b0b01691bc63788e7a8eaf01242708341004a12fc110806b0a0e1eb437987570d5e0fc48a8475f8ebe13ea1acc5db1f5a0e72046c08d077a0d6228dc0870a3609524fdc58708211b9604083cf075d0d661308e50811b02341ca90c104c2370a122c6e507960d74002800722ba0dfa046c08d00120d62046cb9513f604241dd851f011209145cf839506ae44ec7d1808d141a3bfa122cb9513f60eec5cf89fb02120eec28f8089048a300c506c4a5072a3b2c7d1800700020ec47818ef7078a0e2c50642459dfe0e541ab913b048a3e8a5cfd021085a2e7c7828a091e012e7e5cf838b1df2282477a4b9f897e40842128b9f14122f025cfc4bf173e3bd25e0cef9173f37bc8a84b95894e300a506c4bf1dee37bc2ed49fb87760e544fd4a0988be10424fdc3571f46129467c8cf5000e000447c8cf693770ac415a8dec8f2b380c1578eea853b3cc420d8f1284671c6410f857901d61eac350823305390ab62c482ac85c70254171476f873218040be8a0508ba1e540e8876f078d1f0e0aa85d5059903663848135026e059c82b40d381a6074406c46ef863e04fc377445d8922425422e46838f860a0c4a286831376023c13c85dd139112be25184af0b691f967fd90668d0709e434147c3850a2822341c9fb13921f0c5068283050a251450480930d06082c3f247c38f860a0c4a247c3850a1f0a505c68f1f9927a60c2847708f6071488381c68f8728243e182d914151f0e3448279139215244f490011fd61f0c2b3852d13f527a611e823f21a627a25bfc25100fe3c2a5b7c5490efb1a3c3be906696cb1a3c8674b479f8a29ea41bc8d3119e008241ac837106a0082591c50f07652c4663681f6927712d4255853c8faf12d41d9410382063bf455646f1913e3bcc1578e0e8a6b132426184cd1f09148626190688a0312cc2548534874f089413b4367955a070211cce451da239e412d8d96846b2e5411c415b846a056c1174235864a0c8c0ad8c3516fe2d920adcbc1011209848cb8bb118b901ce7cf8234808b01145e94071843e41aa022c21d06ce315c19d803709a214045a3804518e601c45b7804100da0ee43eb87a70a4241ca038c04518e62d1c280836718ae134401b833b043a2c8c04483a7191e2fd41db8c410e921d4c361852101c6018c7d3815904062e8c5cf87d702b61a8403980710de114860238112808b01145218c1104ba2c446068c8e8a030d9c62b8b47071a012a1b3c04509ae0d9c5b7826104b6323c608852118810d9e5f78045808a304412e825b17f901166498a4318e631f40228b6f00da0ad401987d7099e08748af8a4318e60cfc1b34045992631f415a87d71882290c639833f1276133c03d8501185244bc8438044a25f0ad401984cf22bd140603d82b50066290c639833f1276133c10e82eb04ae140484387ab22bd421e021804a98fb31045cf804116de01ec0dc80e320e92ff65b783a7191d2c4612e8b11191d1f5e07680eb0fad24ee2bc85770faf30a44a38c7c8daf1a1436b4725927a24fc147893a85cf0a3c2df85fb05ce1f5c5fe42e78e4a1cc41734fd7a0ce3f5c84347858f221e122acc3290ab219f20c6c18d225d452e1c8913aa293134c29a5145831e184c180513f895612e42d6513b89ae0d5a897c189004123b647684baa25707c421e51278c0e11e284fc18f213d4476305860f097529260038a48a2370a1c050510780fa00e404f50f980fa027a86ac2b50f2d164e2c987aa875314141d44ecf804a0182765c38f0dc937be35187b70a5a46526e3c49321aa10a22e5c3270b9619f21b1c08706c535f60058019013d227e44f82b5056237ba673cecb1d9e0e2c6734c799aae0ac46be46539b8e31e43294dc799be335c1c38cd899770bcc87c489f9b8e0acc72848958b120a9a35cc6b9124224d42cd889e8d73162c48f85991129162e2cb8cba8b0f162c2c3867c85d31ae417445818b0215fc33e50fd83fa023c0cd50fb8c120c127fac1fd1fe909be05b826ea1e719742f245c58b8e171425d50f185220b0263fc14118fd43b610190faa1c71a5432245698d1243443d087a30fb21f1c2ef865d0ad1390669882b31a9930c66188e408c8708445a48643038523b600c83b28813102423c4747899a1d1c2bc88ec89d713ac33e50cb894a12c486550dd89aa0d72865c6051f81431e80a8276a027))) (q (ReplayFast.packedGroup 6 0xd241ff87f90eda0c746e18763110612343ce84450f620f6c2a489328ff30d1c1a485f70c020ffc4964137826e3dda3abc1950eae17ec3fc4757832a0644400831d03a2006c006876d120e24b4300868b1ae22e943ce85410f1e281448a8da501ae02742b887569003065477985f710011afe35f8f2e900306543fcc1910952006c259800d0ff2027429e8757832a064424281d106860d1c3ab8c8e8ff320040ca8191090a07441a183470a02385460687578fb608047f68906832b065414187f8832b1d5c1a489d503a2065440b88548d7b1af40314817908a1ad4421419583a2205c0ca868b040240d43cf86e31cae22420cac1d117fa1a340ca8856902f1d5c20f817303a223ec40b868b1fcd2076254801b09660d0c00683470a72326a403c6730879200614487f9a07a028a3abc757207a06523dac20b1616024c85e43ed87da30b23b7c79d09191d5e42b831d03a20d141a4876f01ae23ec48188af11fe20443fc860120ce217447e45dd8b7e228a06bc1d1068a0d2443688251b86035c48e892910f620843fc817d015a082c4928b0b14f61ea445683e90dde110441e40d790da20946e1885701ae05f43008dc310ae0c740e88345068e12343d487a50bba1ed42a0854907b221cc40083e9014e1fe4105886510ea1bbc220882e8bbb16f42df88650d6e201a06bc31d03a20d0c1a283470692246443c887f103a12340568b6f0a92082c2ee879d0f462acc7f587b10d9a0eec1de826d0bfe035c79c87571e8121b61e283e68edf0a04412886d07e21dbc452c5470a9621ea3b7c8570ede24a463d87a30f8e2a1a43fc345069216f42df88a890db215c18e81d1068a0d2447d8903115e23fc3fc860111fa31ec42eca7b0f3a2ad4451482590ae0c740e88909122224343fc8601114a12342df87a50f6a15241f8887085030d141a483dd1b4a19cc82c41d183a2209446241d185020d1c1a4909f03a211f46f741d186920d1c84f892b120a0a044978c7b0f3a1dac436885d0f22244c1cc908f03a2296a3c8cdc30f2120964828281125e31ec3ce878f10da215c42e88251d7a0d141a3834910fe24d423b892b140a180448987b107ba16e482c487f920a0a044978c7b0f461f1c43688571c890a0641283e1068a21741a4828112560d1c1ff866b20b10a06482882507be244c14480a31d561e743b58aa5050121764128905123e3c0423f892b10ba0f7c4898ded07c223ca42ec85d1e0224ac0bb887f123e215c3fa812104fd3c061a38349213e231443f8c0710b921fe42e80951209209641289050416123c3d186cd012642ec43f8dc3155e244a779c347069211e420384709d7b0c841f8887e9bdf12dc25485ad120a24bc48f8343069224d428085291eea3d3420a8f829bdb0d0c1a38399069a3d0a140c28110fd1d8e1a28347069219ac33687629bc7029c06a4da5868a0d1c47b4d718d1640d264dcfbd0fb51db61a283490b7a1db2639cdc11bc60ac46f548d3860e234a5c3cebd05623b725b2c20b16c9282e1998e0292470ccc764490b868e0d243d891330bf221a484f8878914b0d141a488a514f6242a403c3450692201a3b6c5bf0ed921961a2834910ca29ec43a4845868a0d242de85bf108922a64918a7b115125d67e9879e8f97282c3e54927868a0d1c1f183e911ef02f41ec48eb87723c92473cda5077a15c47b248e38122177246fc549122123760f7867c91af0fc443948d383060bf2465c0030ece0eaa459c01b001a46323f5c01f001a1faa457c5490a8e21bc6e188f690db15242a389131b8621fa426cb8700c508ee273823a901f19ac323476d915e29ec4934195850a028e407884d0eda0fc4436801b09660d0c0068347069209540ca88e3213e22cc46e88d3014608fc1a680951ae106561f8886d032a235c407884d0402007c00a801b001a123c3ce876b1e010656407884d040206541f8886d07be239c469888d8a92296a407c19507e221b440788d707be239c46985490a5a281a407cdef11d60fc440787911165203e1f8886d068e37bc475847711c6007c00a801b001a25d441b4791803612cc12a90d28edb065400f80150036003446583dd106e37bc475834706921db4471909f13aa22cc42688dd0402123c3cf86e31cae22323b6c8d71bde23ac1f8886d07322a944ba876d0ed622cc3c8879d101e2134869823d0ee1203e7ef865120691d8e89583d8832b0fc4145801f002a006c00688371bde23ac4078c731de637b446b8d2507b607ac0f181f11196107c0ca88dc883f0d1c1a49126832b37bc475820b091e1e843bf834d0ec61e7c3b483450692238c23f81950382326c084866b083e10f41f688de832b11fc25b801f068606f40ca86f11119326e6f788eb0d2e191c28f809319351d8e1a383490b22189c320842308f204243b14ded901e082c1f8886d068e0d2404990bb18fa1b2411f876b11662a946f64ef398e615c47794f0384160352780caa5106d37be6f7853111a537be3428def11ba3c0430e859d11193c0634287ed8fda1e942464eff841643fc2484efd8a92281a77bc549156537be1a383490bf637ba77ac5710a010fc613d83f09de70d0c1a387db11a520664dd87948dcf082c55944df8dce137a403c80714f62062768c68b0919215e345868f125d21164228a7b10ad31e663c8db6913f17ec44f4ecb8a8e) (q (ReplayFast.packedGroup 6 0x12120a5c14b1a020e2c78a414b87120e1c68540a384164202006c00d207a0b6405141378b860fb206bc20d14b502ee102902c813b329c2d0401f8cda192200ac38d1da500360068015040e0744345801f10aa21143f487a10fb217842cd8842803f02740cd90a7002a056425b801f068a0d2484482a8813b04dc06b88b6801b04dc06b88b7003e00540ac800d032204c410381d10d1604dc1a18345068e0d2484f88fb08fe045c70e8e090892105453d86df1145006e015884c802b02ec09b80d7003e005400d800d068e0d2445b8835213e11040e7814b10220734428847f013a023c6d6414b817600540068137003e006c41a8441039e052c0e6c13701ae22dc0cd830b03a223ec25b84a9069216cc448859b1e55052e05d8015001a04dc00f801b106a032c0e8844111fa16f40e7868b06920d1c06b88b7213e0e141a1834510a211fc6b88f591e8e34843d080490fe61f6426684c30bbd02ee09b80d703a2007c00a84a9003612cc0068345068e0d240e680bb116e20d4428909f1ae211fc3d484450e8a052c21e8663063a14e41448f8701450c760cd8609096e12a47e040bb839a08440cd813701ae007c00a801b0966003445b8835064a434c0c1825501761de422241cd839a066c09b80d7003612cc45b90d304aa370c1f241cd826e214409b80d703a2006c1a1800d068e0d2445b88fb039a204404e909f0d1605dc23f808f1b2642fc3fa42e386120a2a0e7c13711f63e2c0e6419b833607440e78ed10f521d147c380a307e21e8c3e3879f0fa21e7435c868b0c3e195c32c865b0bf2242c14287e71251073e09b8906839b04dc06b8347069222dc84f88fe833704dc06b83470692427c45b41958b7e395209bc137032a12dc2548343068e0d242d9819b039a3d047a284191c0e1fac78841cd832a073c09b84a9096e16cc0cd8347069207347b3841b1c2e1a3447341cd86860d1c20a84171c361a342b882e883370d0c1a383491e863d8c20a8f6c826f04dc0e68349068e427c06b89d51092080420f817303a21a2c246879f0dc60d241a3909f109202540cd41cd83a2035c1a48347026e427c345848d0f461b343cf87d1039e06541a28ef3118e19ac2fb85970c3a41641dd83db07c222e4557880a826f073c09b83df039a11f4254801b09660d0c00683470a7a027c3ed41cd839e34940f583db068a370c25b801f003612cc1a482e30c12095418281cd05510b8e0e783df1b86035c0e8880b0f6a21a20e6ca7b088904de0e780d7096e12a417188b9121a04dc23f847d0b661a5c304830b039904de0e8868b032a12dc2548343026e16b448a85970bf20c747a7413781ae22e40e7819503a212dc00f84a9068600341a486090d2e16cc44986490b360c2c09b42e383a206541cc887f0d6a2262140c093155d073e06b81d1068a0d1c1a485011182427c4948857039e422c53d88ad063e16fc246879d0f520a04229845507321ec44888541124e36941ec84411042029c41e820b0ddd0a060e881950a02215c1a4834701ae230484f81cf211612343d087d905c60d1453d8281096e007c1a18f4308fa0aa485341cf8a020d240e7892510ae0a040ca834701ae230484f892903a20d0c24687a10fb20b8c7a38f4108fa0e643c8891085c70d141a48a7b115a16fc1a688f1088220f409f8ce30bc1073e2808857032a07440e7859b11390a062808349068e035c460909f1252216c0bb819503a2006c1a1800d0d1640d423f879d0ed60fc443d8aa512220a0404e882105c602446c984170fe9140606b881d0a02177423f852d0a51177629685010bba0f9c503827b0ec517765038dc3068e035c25983450a8215241ec8869208e434a294c345068e0d2484f841f03d6281c2a0854707b222e2280c81d032a074425b84a906860d1c1a485ad0a0217742cb852905d23d547be84171c5a1a3607188b28bbb207406b83470692231c84f847c85c70d0c1a383491ec63d1c1dc8dac85c319ac324419583a20b8448e8689032a248406b88bd05c6235c246879d0ed60d241a3909f12322a943c8890885c70b841a4834701ae22f484f847f1c2a3032170c1d105c21a340ca892106920d1c06b88bd213e246400d84b305c6215462e90d285c705dc17142e1832a248434b80d7117a182425484b307e2028c1848e71220a07362b88646832b035c45e861706920d1c84f847d096e12a430b85ad0d720b8206bc1cd03a2035c34084b7095206542d686b9068617742988ef51ea917762fd831d0a620d1c77a8f70863b0edc4ba8da285c312a42598343068e0b82174cb5b1b563d141dd8d9885c33db47a783b70a7a3e0a0e6c2e10eae074406b88550b2e1a042fd831d1fda187c0e682e8863b1d5c1f8823f10810b8618e80d7096e12a40ca85ad05c2074400d84b311f6165c1f8825910de08fc76e431d81ae06540e88345068e0d2447d847d07fe19ac18e8a7b0bba1db218ec1d101ae23ec18e80a30ff20b4422447f983a2035c45182e711211db600f8015003600341a28349087a052c72a88348ec7229446f8870863b17ec1068fec81af06543ab885f0ff207443b68921063a1a2c3b18ed10f3a1ec42a08801122a3694483847d01ae33e41ed88f48ec7074434581950eae217c3fc876d063a1d8c48a848d0f3a1ec4400c54b07e2220a3b1c1950eae217c0e8868b068e) (ReplayFast.packedGroup 6 0x763538b8b0576073a00cc7c305bd004e22e828500e215c41ed8d7d001612ac1ae801d00260064112903d119220dc11c834d11b1117625584b90b6604bc13482e385b20a2a087c333051501c6087807116ca04ba087c2e3013604bc4098827021e203418683090ffe1944404410f85c6204c09780711f0e1cf47f587e1021e08fc40442e380e2117481e812f101a0b8c3ff90f70f461f1c3f3445d80e204bc2a4820b079314ac55942e3813604bc183868c839f13ec8a1806282ef04fc0a084ea821f157c04d812f04d20b8c413407180e2155435c8711021e40f4425410f841604bc087808f21761b343d1874121ee3e1c47488b10c123b8208ec6e321f9043e105812f011e137c85d40718aaa1ae404d812f06421ffc40987fd1012080405b854b039e206c0bb870f0612209c40190f70d0a44642fc83c9203e1e7422e903f0a5e149c3d885950b320e8c08e810f09ca01c22aac5550d7204bc3ff88130ca308040ba823f0fc21c5c38987a50e6641ec32884908aab04bc05686b90aaa0a1438f885311aa1a4c333471f825e08fc63e87e1011e3fac888884a8d731ae4388c2850aa91ae635c870fa07a203235cc6b9207a026c09788d511d20c2c458823f0ee21f841cb871308ee1ccc84c88e08d7340f4105812f11aa1ae445881cf11c23f6c88c879d0f463fac36687e104be2aba35cc68504161244097879d1fd6409a2aac6b910b204bc487809b0e1e24c4342903d11ca0c1c45f889b0bf608fc3f087130fa2155448d470f813604bc186830b11ca22fc7c3823f0fa51ae640f890f0d7224c4387903d11c91c3e04d812f061222fc0478cf48d73440c04889008d1b41c4404404f80a2013a333c08f0e1d197e2e281c28cb7455c1d985170c95187e73682b31c9d187606280208bdf082c7f645e981322d2222ec177040211721b4d18906d1101607684048bbf02e401044ff8c0e191a27ec20114b513ae5f9823a892f13fc24b84fc89d313a427545a99f5a18821ccc399026d003600685a88207003408145dd801a23b22e3c00d22390636006818c86cf00341b345c5801a2ab22dac00d0b8916b60068db48a9b00342a641cb801a072a052c00d01490536006814c829f00340a74021801a008225dc00d097516867208d5c8b33089c15a8bf68aab167430f452984ba09846af45219a92097c71745019d3e096c6b440d781ae22ea25bc1ed11b912ce1068fd68287050c87844a9840e123a204c4d10a4106260c48408848b0e3c12240bf801a09a409780be8943081c6e54453806e2d02225c68b1ba10dce1c58c1884d703141b9409b844a026c2b8844a8137089404d84ab096a14e40718ec881af04bc48b873f11b1026e06b812f044e08941a4809b059e22ac886889a813709ac04d84530692084c4f480d7025e089c11282cf047e3aec25088a7051e225a250c17d21d109ae1a4812f103e152416c826b0d12208a135c0d70136114c10989e91036180416c82cf1046201432f880281af04bc13480d709420a2c113822508a60bfc25088bf01ae202416782d905ae22844618833110a04fc2df8689040609aa250c57101ae08946be8ec888ab1a4c58040d7825e089c112845305fe0a1c45f82831162152406b88b4811b3bc40468d7a865712ac25a84a084d7384c45d40a38d1e028a04dc32b044e089422982ff025e0064005823f108e115412d825d0952026c4048ec91ac602b41358571117e1a3c7fa44a9850e089c112845305fe211c113822508a60bfc254812f044e089422982ff0fde22fa22ac12f047e00640058c5308a912a614188b088ab089c112845305fe211c6a7809511690d26097826905150cae113822508a60bfc1958349207a22c21a4c227044a114c17f812f0032002c141809b1012334422a8285117d0cae19580e3044a0a1c25584b50a723b22195c0190016026c19583490ffe08946b784738126213a22ac5490d1e1c448004349844e089475d8d6f011e20341678805051e200a195c00b0032026c112812f04d20cac1a48ec888a7089449d844b9d92038c6be43e5842628ba1d3cd7d12760f92097c12f04f60e9a20fc093119d0e9e09783a704fa0f9a201c79d20cd0fc687d830e87db1a1c80943e5844a02721f0c7c308950f7e1ca87da874f031c2ad83a687331e1481d412f825e40f443543498ae20a2a17ecf311cce0ac477342e7897212ac20141df88660e02097c86105fa0b3c43182d710560b6443e812f03be219c14782e719022204393830d0e3e20fc08a866685fb0b3c43182d910fa077c4338227044a218414782e71c9e3aec44082fd04b621dc6bc83370506006400589e9013504be430812f1102166416c887c825f2184097883f0b221a641868ddb10ee0bf60ef886705b20b5c167887d1056218c1478fd522423202097c86105ae20ac0c8801d0016045409782fd0666371217ec227066626ea0efc227044a234c25c84ab10c20ccc17f82fd1102077c0f581ef06920e642da82270f2a39b21ccc32300160b5c5ec4349907e2184113801d0016166443e82db105604bc08a89bb1b89073e0c781ce868f155413b434586020bf41a1c5190fc50c760c188d306061634144c2cf055108162f485ef0cf907fe27184c509f507462e384ec839f089c1128613060907360ff81fd10190346100809101a1066e23c84730c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x160605286448217133c085417382e636f22acc1ef055114be29785591b42096c76a455984ba09846b9446d88da12da17dc2fb04ad153e17d82588a5f354c5e88e808a4f39246ab825f1d25142e0c38020887710ec86d4507810a0eca081c185020513de193814900b913a6108812489cb206430f8dc4896b019c020878c893b0acc5a2449b802e04d20fbc1f703420172245cc490562306a244d00d1c4d121e041805c88eb2bec57c853115fd013e1d883af0a2e11d2020c041009d120e02084e8840b010410244578082225220fc04117e90ed6020850a874b010461443a3808227ea1bfc04118550dee0208c1086cb010458840d9808203620edc04103b50d7e0208b7e855b0104156434180821562189c0410db501e60208078852b01042c342498082160211bc0410b9507de02087bc8163010405841ef808216220f3c041221d0496020911481ff010407f411380821ee207dc0410c21025e020870880cf010433e405d808207da025c6811aa90116020804f06fd010e28d908c8083010c02083b51785010602e804316b22cc403380450bb217cc025804117be0e3424e841b1a3101160218b31009627f45be834b091245e407d4043812e010c089804a8087025c0148067008a012c11b804302de40a41248b02808b01740848097024a042402281e703de121c23e847f0c2e06440e08247052a2d9c1308c5e852b00a4033835f009613143cb86fd0db20a541308b7913522daa14ac067190a3ecc64f409780ba2ca404b8109024a09845a6412595ea011204bc05d00822ca202ec05d008a121c23f81bf167501760258043008a0c4c033848900ba025c2838237024a111c2248249870a1764861412597860e3403380450912121c224847d0bb217cc30b85a717bd025e507804480bb012c0928067091605640b78507046e03ec3cb86fd0d82018c04b805c81f7019c5e184c3071a40c45e78775128e2f7c07d8bba822713440338125071a3f1c06584d100ce122c02187970df21a9c8c083e681f713342934067874a011429e84e5083e044c1248bdf16fa106403385d900960a5407d834100022f0a1a0c0430916126c1c3874b0d4e120c27b40fb8bb203ec1ca8bc281f7106424e8045090e126c3a787c106ca167a033c249166203ec1c28b7d09ca107c5ef8419093a044c2448bb300ce45e41bd4067843e009c02480ed0682121c24586bb0d461dcc35080c3080a019c1d183af17950dee089824916fa2cc40138049070a018a07dc11306c203ec33a90588493092415a82368493044c1b080fb09ca122433a8bad0066012c14a824920b2111c2ec81590fee153a124c39509ca14bc0258113175a03ec817849b0ea61b0c3a586a716a2044c1c3804309ca2eb40198489230a45c48bd411381f613941d282490b2a044c02582370a9e010c15a837b0a5e40bc3e4838d08ae1d243a581591f3e1a9c5c5918506660aec8a0437b8912122c1bd424989ca107c1a0848909162f7c24e8bc717662df420c80ed00962cc414a8125004e09243a487c917860dee1bd83910eed092610f86a100ce010c10f8f9f0f561a843ac84b5049209a45ee9109176d16562728b93056a31ba2a7c4e516a20ad4596452f89ca318c15a8b9088af00a422b911e89cb0e94123804488af3fcc2aa43a596761394089804b0b32115c27280fb074a122461e85f30a9e1124297838502b2135c2aa8595186d166602584e5024a03ec1d2848917762f3c22b80270be6153c2249105070a056426b80631786165636184170ea61f22272c4e5189515560148c0a89cb0e9460e8bbf056a2e3407c804500823e245b140fb87d61dd407d841e874f005c12b43a5851a13941d284e502120a340228247074d139614684e5046e011429ec1bd21cd139629e84e5177d14f63e78b8c8a5f011480385b30b0a3072293c2b31d69141e283803500562cb2283cb91004e2cfa272cc4b0562307220fc48709120e9c39d841f1735137e26782b120c512762bb8579093a2f3a25ac5050a0e2f2c5218bb6893b251c5dd447385661d1a22ecfb5006a2a6a1f6c23109a242bc6384209863602bc1f682090dd511560a0912c883f322415a8bce874f0e9c5d68b7d05622e221d3c49d18660abc5ef435d8962129c29c434989aa300a092c04700920492180c00523490a5626084c517bd090e7d18357000a128c1bf42419d3a358c12d8e328437170c61641cf8d0a1fb480741cd9cb60ad46fa41739a8a0ad46ad412f831e184c36a83010a3601c67e7909e8017002c401800b013601c4199888880e31a4c09780ad2146223a009c08f2201002e14a8285052a07340b980710026026c25584b5044a002c20f830b1afa14f41d383db06ba16ac11c833b00560d2409782270482090c22a81cf04ba30ea0e7c227043635246a68d59008e138c0e744559aba09746de441f825e073420f823f10121154458441f839a004c6be8349844e08946b68d770562352a0e6c295050a073481e841e839b0a54142870e82e70a5404d8227044a0a14187831721f605cc1a487ff101a073419687430dd2400c40a4349852a0a1409783491096082419687430d9e11cc5014349811e07f409780ad01360a541428317061e089411390fb02e6425a14ac09b06660d22148c25f1d35073e0e78b8b05220a4c7fe41cf8e0e1c0c35782950f59) (q (ReplayFast.packedGroup 6 0x237e52b8a2b1556238c4b84595835a165246cc1b50352107a1d3c3a70e7d23067bd8f491c3e105470545c7982a3d8479f838b1ea50e9e46088d918ea3b1a17dc08305f50ab628c82f7074e0ab223cc5c708f11ba6095812d034a02fc37448dd84a6146c12884b1002e33b246cc8c11d8122d602384e31169235e13487008027082c009404587a6011246ac0a50c8d121e03f848691a733fc38b48cf82ce01e603c9074874b10bc1d248cb8dd6005412e8652919318a410248c790ee12121b8c37106ee111a30ac2f70c2923168a2847c903f207c68641538a263f72062c153018916a63da8700818b03147e140c38b52030a40ccbe310321582461c093012a40f44ab48c1a07a299411f8abe917f1f8483f8bfa917b3e6c24748bb8cd613b245cc20b040224da45bc5310bf62122029c1eb00a522d680e84f888170a5420548b3800a0e02458c8b1012a024c4ae48b19482023c4ce46158a321852457c0e317c122b642882a8915718a43e4c7c900cd22a621d83d8914f096c5c348a5802a097437548a38ab6193c06390c687470e8c02e48a18a12392c13b45d7873a2d5438380931701161e2ad80c704ed0a4603384830bad05766ae82911c99017e015805e81ef038c1f440f59be2292407b80f50b0e41d2098cc2315b1037e0dc803902ba04c406d80df012d2276269835d0b65226e03d87cb84e63c822b2c7cb0ac9225e44b85a2913314ac2b248978cb2403a181c1010605225642882aa91270abc771476398e61d8c15782b51d7d22468208f32911f365473b82611ea122161578ea09107373482d43f9898a138c1fc46db89e21b6a179c2f3062122062a48547144121fe090811b136d21f616282ed00b9216e42d8e6890f71b1c13b4879812a099242cc1e910b121de0db81ab00b921d60d981a700b91476339851c90e72d1c2244871855639fc189486f806a414a428c0fd10a121b604b81348ec730c472647598eb21d8c1dd83bd1c0d21ae81e8a8888db23e42588a08874711b41d148699f761614415c10101fa20ac15348678a260eca3c0cb950c7a16ba3a3c7811e95144e289874690cb40f454745178a26145c38748638a321454102402f806e00ba3c0c7811f011ee619387b890c311ec0e4482f806220ba017c02f006634ea42fc363228a45b242ec4d30c620ed429c485b9dd20abc6ff485983c20702421c20717c90d9e04d83668fff07cc3ff4473883611ca305c58d10850626305818890af117c25283b3002e129c2084855867e232a11ac21f0469128634584a0863b0c1c18e485395b62b742cb8ad289231a2c3428af2877f0efc69684908b1f163c62c8fca90a3040402e484f802e062c58d484d8c9a13fc23f484b840e27b23cac795195e0edc65b4795877a0ee468f44899eee1e548228488874703fc1d148498d0a40e46d148478d0a25d424848458d2e192a421c2ef054d210604283ae89d30c5c274831088c3118423e480d8c12203241fc66d0c950fc61f8831681f712b425885d701f51f3e24187ce907b2ec441a48379d8a362412d8e6685330a64117414d864e0534010805d02020b3241acbbd16c2096c6044833a1be08ba417c0351a6117462e884ec86eb17441ba482b864a0172413ce6904ba3b1a412ce3304ba3a72280c5011c79208e01b86ac904309741308d74903f335412e8ce48a170d7c041850a903b128c828481b8a32094a40cc51900cd0df65a98d58808301041be805c902f40f456748159e2e34341c68f32902740f456547ed88fe13fc24247eba07a2a2a178c7eb064e173c17887ec8fd70c9c129835f0a321faa408c6530dd609843d8480d8d2e191a39fcaf714de2b2439f8ac4901727b456d8c7f15a90576524815c88bb106c22e48098106095a402c57d00b9179634485e49007334c4d88121137d200626684d1209a3a6a3f1c71b0de2067c5f8871b0de20e240cf451d8cd6147238bc71706bd173e28c87e28a3b14742e747ff81fa15623fec61318411fe60aa805c860b061c02e80fd06091c9e00787268fe710cc22647ef88121bc23f6c05d0fd70b2403347e7834e01e420f8005013d1f8e17982528fa70a5481047cf80820e023e4c2490b66128c2eb47bd8422070a027c04f0fb51db6317876c8f73173c03347b18f6241dc1c68d9e8f6336446ca838b19551e56244841b1eed1e464cb911913210dd61ba84ec8f0b081c5e94779841617bc32b86d280c72c940314777840e25023bac2950ee303fc810476d8c76019a3b1ce0d1c311d6669d8d45076e34fa2e9c5d31c1633241c48e108ba7174c1c683871985174e660838b1c09173e2e985cf09751d5e2df89de8e8f145c03347418c121c3a39dc6f1033e0e343824727802e055a328c1e7035e068c328471f85e2020c363471785e20172389c62d0c72019a388c1db05be1c3e2f685f500cd10ee028843a8e13083c0e046eb989a2f5c68b83871a35005667386eb002a33a2375c387071233aa374c16702da017230fc14b0c3e3c3a36dc4ed01491b6603d834504a11ae60cd847e8d1b1a54323468183d6078c0e2467d836a06a402e46758baa0ed2333c03b16d919460ab805c8c3f3c741c68d028c23106c15a8b1e8bf3083c3bc45cb87b20f9a2d3c4d50a71167e12484ba86fb10d41be4599808e138c8cc459580f2027a2c4c0f90041161e06f80db00b9) (ReplayFast.packedGroup 6 0xdf2401c4d50a111fe629888788feb208476f47ef915a33fc15646d5841a1b523bbc2531d911d5e0e682e88e830acc046471f84ba3b02374c5bd0ead197e32388bb11a9161e68b8d11077632aa126c24d0be609342b8889c849b15c42c389d305b20a2c8a3839307ce156c3a0824c8b0f15c432f807522fa0e4c1459147049a161c06382eb0e3e076c00c46d584161dda2acc91f0ab1165605080390b291b1e81e896c8d23156c1f3465f866601d203bc077019116d681e898c80a700fc3cc81c300a6197a1a0c2c71fa1003600685b50681196e22185b088f320745f5847881a303440ea87f48aaf23846fb43778aae0dda28ac3091755027e28a809e8b13089c2c44233856608ca0fec1fd212d0da619e836880fb01f432d46838a8615143d5439987322192324c7cb017d163e13584948917390c68444199a8236dc20c8dac87af161c14543038f96019a156c2a906060a9a133c5111ce242da126c8a3051502fe156806680eb01d40b780be80eb02fc03a8132817f0e5405f844100ea099c16b817102b20e1428f824d06ba0a2c1948409073226a43b84399910623fc662426786ba0b5c169817105160ca427283e7018e22b20cdc511216e33fc4568e70817f066c05f80750a3e0b3c13f827911be09ac49a89151262099c65e8ef7100509d63fa81d51dfd09ae10388b882030aa415381012031099e4b987b514b1066e05f835d0a76139416782a9054e005c08090190a2231b205fc39500ea066c05f424d814228ac4b88aab151e22c40fe869104ce2c7c6c240bf85be219410c835d0a760c9c05f82e109120a2c12687c3059a07c43b8424d864e238c207858f04e21fe205fc907043214ec1ae80be83ef024c4a9419b80ea0b7c272835d0a76086449580bf858e0b14193847f0c6e0dec49480bf11c61b541558895002e04040cd83d7076102fe193809f18d2225204fc27519fd01d61ae853b00ea02fc01c90f916da11dc869824d08820b5c0d081ad0072027c03b84f70482272c01c809f00ee06b4044816503ee122c5a1424d80ea02fc0fcc03921de04d205fc07521de0d7429d80bf05ae11040fc82d30552429c81089d50483219481e839883f313940a4c2d3055102fe03a90ef01120d7429d851f017e429c272827f02921a6413c8ddb21be0e1420881f90d062a0c4b88aab14ae080c85541f98812220c66288c11bb200a411684e30f26415437b86f91f3e1a9c1ce8b8f09f1052600c80bf80ea43bc1ae853b0a3e0aa4155832721a61824885827304e20b14163812500ce07e433f80be82573fbc24a40bf847a022405f879f092902fe386826480eb01d4120812b025a083c1ae853b05ae0a2c05f8149214e093400f81c7030221ea126c07504820ca43744149939616dc0a4837e848323ac03a885906fe1c240c086c705ae0546478828a80eb14ec0a88213059e09e44f4853b06ba09ac2db90a7216e042428f8b0f09362c8c03a87ef1dfa242a03ac449084a10241c283e707260f1412083b91f1a24b447e8031069e1d2435187551f9201d47614151851609a413581090a760d7400582df13763e3c7c9801f05c2228413b82cd097a13544e580f911ca182412681f90c9219fc1f381510042008c474890f207a25b44df89d091d30aec1c284490726109439583eb13ae23a44a3859b12020d3c3a486a31f3e40f44f6898915b22cd42b4915117163ac24ebc9d7207a12543d087a30efe1b344ef859b0841277e4f7898d225a024c0eb8f0293af40f44fa8995137f44b404981d71dfd251e4a389a109662b6a4ddc329122e06c44d4c0c707cd245e16f85cb858a0062135c53b10c223ac4d482df04260704283826b09aa392c2e5426b90b200fc48b826b07cd26a616783270a76072414588f104e60dec163801892eb105482f4947a07a2bba488d03d1222294a49dc20b12d924d64eb8ef7137d21ce1c9887282a305441354933841634da498ca511dee29f2497c851054924b67728f250562398a495cdfd1cce0ad47984929864e0b1c1da49279946328415a8cb88b97172c1f449258afa070a47dc8eb07b10e6653f8a9314ee0e6454845cb871e172a204c8fb081239ec2608e76874710c421783a285df0b1c1778066924337dc15a8f18923f0c941524335866a1a7a48ec38719e501c603882a692371964559491995661964821491784260d9a48acaa31dee2952489c68b0bc1244677b8a94921f2a8c4b784b3151524362d984889217275c65e8a7c8fdf26fc65e8a508fc71fbc3f14909817a0f8a483c2d305aa006600c844891d707ac0f181c085db07a417682cc85f30b1416382f9096e01721dcce8f1f1a23f41dc88eb05623b92440c4f5152918764408ab28ba31a2c342868f16390306060861c8abb0ed42ae8066803f199400f42e18cc60b821bbc3770ba124160b78708831306241524903a07a2a52475c8eb1b1d06c60d881a500b9126e003849a89bf1f0426f49019e7e323475648ff8f26376247ece5f1dc60ac478c458d8b1a444a17cc05d05f22252205c42d081523ee20484cf098a3d4a47acd091e260e34796429d853a37f2479cf4b1b660ee47b448f18b0e0f9a476c60908ad23a65838ad309662672473cf9311ca0b3246fc8df1541238e4718fc491cb072480b89ca91c71b547e548e19a720ee46fd45078a1e141a415c82b0551))) (q (ReplayFast.packedGroup 6 0xf4405f870f0106139440d902505cd059e1c98ec900be0b7c0c6844c825b00641c9801901ca038c13d80dd0506085416a8287033e1a5437683d102ce17b4387876d0c16149c096419f850e13a4028878d07c60f2c0cf85cf0e1d0b9e4818e87048d067e028878d0bea303c3ff84a31806099c3bd84750eae21aa0b3c5cf0e2e10ec033401981ca038c13d80dd050600640cf82d51d920a8c17383dd050e17d43d8816685472164151835e85cf3b2428d828701960f8c47b81031d120a8c242892b09150a8e42c8124833f006404d80e501c609ec06e828300be0b7c7d58ec9031a1134030839502ce00fc2e28b4880c30b14030416780be26d414384e502ce24420c6c7c302aa01860c6805c8033038c072827b01ba0a0c02f828700c20b5400c83e1058a01742be8df3089900661ee8019044e0b14163819f00ba12dc176830f072a014a00cc05f0031067e162885110e20a8c402406181c600b4072827b01ba0a0c02f828701960b7c2ec806105ce067c096c903025a091e02f903d13a2294c1038ef680c321ec297837d00c202720cfc71b033e1c14648806189c2012403084c10ebd085602f844e8087010c3fe41879d220e2c73e4167920604b629687ea818b017c143839307c60314226410788621dc206cc70f0fe502e60f7861500cd026632290330db501965d484fa80bf05bc0c380b903da017c38480890dea08ba02fc0b9030e026405c81f3030e07b43de824700be07d41938323032208540ac828705ba3edc274847b00ca300c7d18001097a129c004882b082230945cc8c87179a03ac159812280cb02e433d8669064e0c8c0ad822f00ca005c2ac834d0ef621ac1de81cd1939019601f80b9088a0a1c1f180c5064a19ec334832706520c8c0ac80cb04a2041c09680650ab200843eb80d8825b099c40941078646099c435406582b607cc0f68677020e2f9c82c88c1198a0f2c1c68064820f1114212802d020e1c140cf842d06e614ba02fc0b9030e017c04cc0890132059c05c81f303ea0c8c0c3812d1161059e3b2822e825b0224419405f830e110405c81f50cd207cc192867b03da0c9c1918159050e032c3de8393072a091c0ad8b3d1f6e13a4117847b0482017c00b85590de21f8c1cc83bd0b36327202fc0b902b614d41ee8385052e0c941948159019609441d7806500be0272032c22f02b603645f3840900ca105417440d98bca1bc205cc0e30171035e85388c48173035c0b38187025a02e410a828706ce0f8c05e837f01b2085413d835f106d0d9e14389090361035e16e80d682071994336864681af05a405c8187042a0a1c13d80d70e12060c222835f07c603141b3803f21263b2206bc2d7042a0b4c13d81690172061c06e837f10ee1c5c49788bb042a03740c3816906fe0b5c43b805d007e061c05c8287030a0f8c22280c50b8a040c25584b9121a035a173c2eb125d02e616982d7030e08542208393072a05bc0b480e301ba09ec1bf81db017200fc1af892f030a0d9c2e2824110ee0b9a2f2c2e90eb2106c3a0459f89ae17c4431859e8b0f026c26c88d480bf011c02f454f8f2a161a25bc63b06690bd681b85e4810b021417a84b68107020c25b85190a9d0d3639d8865069a1faa1d4c06d0751178e27a85e28deb0e54859418781c6061a292c6330c4e12da285ce7504ba3b32245cf1b1e5a122c733446f817222b2207ce9104ba3b62032c09d047220040324409990609845e643998e0a067c38d84c10fed0bfe81e8acc85eb11bc1d94267813a08e41c6837c831b020c17a85251129061e13d816f042a0b7416b82d302b20a1c06e88df030e099c23f90b1025e181c0c6878106ba42dc204882b09ca09fc481906f107a13d40ed846307310636097809b02de00fc0b48215050e0bfc1c984410172063446e8ec885ff026c22283e3018a063402e822f053b31141308bbc84cf061c0b78169042a09ec06e88df007e0b7416b82d3050e20741c9844101720a7486b835d1056099c17f840f0dea1392207c09b048220f40c681da853b05bc14e840f10d212244958864853b026c0b7829d0b62228476481690a16076a14ec4e5053a219240ec81d10d2227442f481d82de2204272881d11130d744154881888a21ac4328489085a187a0c3c0dd05ae0c3c19281db031e11fc0c346f188121cec378418785ae0c3c06e832503b6061c1698f99031608540b4827b110205bc46f803f05ba22e41c980b900422224173c32b05ce149a45cc287088a0f8c0628021095612e419585b31171237e16e82d705a60e5446f83571f46424c252800704aa3b223d8c8510f61237e0b48215061e220419281db1f32063c23f8395117744ec84988b9850e0df4293827f10d613d448148b1837e21d427486690ce21912456ce830299229e29a8ff8914319a487048939126397a02fc05f0056463a444d03d11111bc63788065033d220e1338ade8f6322b473f8558802b194c00a825b0f61220618783250e2d217e764885f0fb623d43bd487b86fa02741c5852e82e7096c12e817290f3130474b84c71d31130626284c1097e3a6a307ccfd19c20ac46974471a252405412b860f08e1208677c8e7d05623d72293cc79114e149a40ec64d103a11d461a886a8a73135429c8e4b2306437428780052159207681e892b1e5a220413f47f5904e3cca1becedf0fea) (q (ReplayFast.packedGroup 6 0x456c8a8401986ae129c00090b3153e10540978019090a11f42038761017a215c6cd8cb1071636ba05ec64f07aa29740c3805f017a084447b86c5088e041c66d418792ee0fa4105848f0f461b345018285153102c62a880b0825f2a9c097844700be103a097c415025e101c23e8485030e1d841ff8465079a0f3c1f086770bf20e6a1f0c41520b210f40f980670d3a0f821ffccdb07fe0f64335912a830f04bc7d1800706ae129423088f9085e10c420a8761030e0f560fa867b07b1061e20a812f218242cc0c383d50aa2231c85883e8830f23dc033857307d104be849812f1a4e098466e412f9f4600241ab84a700022a7c20a812f08222a9c8498187089a31947ad876107763d5c2358469079a0f3c22b81db13b1115e0ac870f089d1136849838b04c23dfa097c12f1ee60e2c7ac4415882a0d5c2518fa3000a0e041218001216610ec2428407153e303c2168b6919620f4c02e85f90422276402d8976887710b46d64415882a25dc81e8283153110560498aa6881f024c4bb41e383d6078c0e1440582de2e821a9c0af1dfd00767cf86c3003906ee0dd864c8537467c5f1828722aa05bc5d18bbd188a097460441798bfe0a6c0bc4129806a04a4802835287c7158440481c087c340f454c42e981da456a0f7c1ef05d10f1e75282611ac505b6393848681eb05b407a43b98602236405043af973a46542ed91510f1245ea1d3c4d30a6e394c102917687430e3c85943998ae20fa21bfc37f1b063bac0718be11e0d0dfe72e82611e1a3bac2b88fb71e0d05b60b6805f119d01160d9804510e9072e033820521b2072a1bdc393089d0dce20b886e86cf198c407436586ca43bc1554365924a07221aec3571f46128c459435588661f3a1a6c96d17fe2502195c27f15d6046c4fa4305895a129486c85808607142c7a642fd8b5a0a2a17cc10700b90b3616682de803f19cc33d801f10ba067a059c0ed004e138435187730d061eac2ed8405074202cc1e342f183e222a2176c2d705150ba617c882a85cf3f3c89490f485c3017c1f442ad8ab60a2a14fc7a303ae41f2123c8ab0b6108562878c408317062c03341e999760c0a0f3cd351a8a0974698402f805e20ba0d8c20d1095067e332883e83373e6c069416780ce0b1c22b413585660a7a028c43500a104be1aa8d20805b04c4298802c81bf113c730844881af3a942eb8f16810710d42264019996636cc1c58d9c802b006406b812f050e0054071819f042209ec28f82d50506017c29d835d0b6e037404180df07ba3ea417e81a506f631842e4836481bf147c143853b0d2a376c1ae85b70422066c5878083214e017c06f81a50c56126c6308b2306ca172425a861f07721cfa06fc2870a76429c34a8ddb0422071c28383b9074d0056143801901ae04bc28f82d50506017c06580df033e14ec1ae8fb70422068c316830b0c7216dc13d90b701ba079c02e8b0f02ce0f8c0d884250b921c4c25a8135020e0f3400a802301061dec40988f31a520dcc41041b18032035c02f82d5042a067a0b3c05f055904be06b82d50032017c0cf8211048e026c0f4812f0206193434a81a518c2037426c81b106ca10d432f412f8032035c16a80e304f6091c0b3805f093611f409782511d91059e0cf80e3042209ec12381671d91091e0cf821101c609ec06b82d50506006402f8287037a068c0f482e10d2a438c81984f10c0a180c30380dd09b20ab41f182470fb617741e581d085c3006406b82d5033e038c0f485f50bda0a0c18881a3037a084413d805f050e136406e82ad07c6091c3ed8517079a0f2c3878fd103a218342ee42478ef6091c2e78266855b10fc6308650848f1dec25a8810842b318406e865083d3418400c40d78506006406b828706ba14ec071805f05be07a40cf821101ba08542e581b0842b0b8447341e980be0b7c00c80d7050e14ec06e827b01ca067c0d1805d02aa0b243898fa907ba11320cfc01900be04ca06bc0e30032017c099821104f6126c0cf828301ba0b7c764806104a2035c0b3419f8032017c099821103460a0c06e82df20da01720c6c25504a214645c1418b8a3209520b3cf93202e0d7a0a6c65d184d036634a810311da1a32062c9211cbd02fe2078f7e80a301440ab402d8a5a2bc200cc019005a036405f816705aa0b1416380dd01c6039402e803f01360a1c1ae889503160534062846e82cf02fc00c828701ba0394444412d84f6020e143808281b300b400c828709aa169c29d835d0a12143405f82ad125218dc0718836817f006401684e5050e147c141827b0107091c4814053840e08344e8402d81ca037414180e304f600641438fb70a760cac31c862d005a0b5404183dd1f521c4c17882c900ba0e5405f830f0726014a05fc03f060a062c01080c51f61020e143853b0c5a18e41ae8fb700be0f8c04180bf0c861e64029857d0cf2036416640bf80be0c3c43e83e08107169c33a8538805b0064143853b0c5a0cac07280dd0506038c13d805f05be00b41ee8082805b0a1c02f853b0c5a18e40168fb7212600fc05f812d00a502fe143853b0c72017c1ae862d017e04b61cd855c817f017c4da882b0a3e0a1c06580bf22121c5c39384251fca244205fc30f10560fc4182884f03d2177a041cfa90e1d006614180dd04f6038c0728019025a059c16a83931d9217d42f6828707c6) (ReplayFast.packedGroup 6 0x79c12f82611b810ed674a841904b6098476d4115822a0032011c0230769029601180a48773008c1ff40e180460382058c02301610e9e011886c82db008c0b640f5804603d2022c02300890e9601183b88747008c3f342478046091a0e5c02303950d5601183548733008c1d341e9804607a2151c0230545036601180d882cf008c0b34061804601820f7c02303dd0dae01187c88173008c05c435f804624ba177c02305dd0ca601187ee864f008c324432580460e8a191c02308150c6601188c68627008c1d242f9804623220a9c02302a50b0e011867c8523008c148429f80461f4a14ec02311290a6e01188668533008c42842978046218a14ac02310e90a4e01185128083008c020424980461db2122c0230e2108ce011870e845f008c25a42158046120a102c023040907fe011841e83b7008c0ed41fb80460d7a0fac023062507ce011829483db008c12441138046044a04bc023012d019e011806680bb008c02e41e580461dd20e6c02305f1062e0478a3e82b7080c7ec41078506041a0a6d01b09ea0532083c2cf020e25ec55e8b6504f2297a083c2d7020e27fc4a1827916ca271a083c2d9020e2c344d0827916ca29ca083c207027e16fc0838aa30d16384c5834107980a25bc5b280b584f22952006cdc5001a380405a82611a7102d605a86f51bed02d605a8cbe809b139c0268037043e132419d899f1046056c82587490a4609743518f9f0f561e6c1b5862104761f8414981470e2a1eca05acdc51bfe041c1c6904b001a38046eb80b50e961a9c3a4838d043a132419d882309c6061c0ff85230b25041e0068e0104ba37946ff838d09920edc2968dfb0a36235c6eb401598aa0f82006c00d020e34e2006cdc50692096c6f2800d073237dc1c2824d019632fc1c98df9009200545cb84d11b890056011824d050e062c10a80148317062c1264193804600520c5c0e30aad027e6c78e6d04c23cda032c023053d00f6011809f031500ee2a986908047079401181931f460192011c1ed039a08cc0e681ed00ca00f401d80230abe019414b821f0ae22dd464a8b4b174e3274260804702161bdc37c86a709020e2c635824518ee0cfc03686a101d603b46178be719050736032803d0076008c0c98297043e0c941948761078a07cc5ab8b2f16f62f545dc8047039a2f248b68245176a2f14035833d160907ce032803b000e0c94194826104ba09445ae41eda28e001c192832904a20c9c33d866900121564032803b032607b4191909306ae000425381f307e23b220f9c00900ca00f401d81f303ea07b4191853f0bd213a423d841108122da20f2c193227601920e6c33f00da1aa20c9c39500c903fe2df891280cb064c03281cd03e607941948b2f03f62d2c07f825b166d07ee0328b2f04c2064e032822f05362c9a0adc4c321c901960ad802b052e0c9c191918700ca0c640c98b43045e0a6c5b88b7716be0e34158879322863fda032c29702b60c9c19181fb0532032c02f914100c90a660ad9187039a07ec14c8329021d0a6614b838d0056157c22680930b3108ce2b88bda83f72f5412d8c131762098464a41cd83f62ec40e6808910690196023802b0986138c1c6806483f70a740e6c22f05362d820c9c299053608ba09ac393026a17cc222413587262e84108842d07261d841e88433026a1ae41e9914b0bf219c42008641080a2414044822e826b14942034129839a3c5a034c41b006a0cec2bc80eb077a10543ea845d0252186c30c87490e9e07ec0c987190f82127409a913d027e42e42df87350e6e1ccc39481dd0fe20b0c0348503046511361c686ac887b1a3c77f4415898e169482487d4854723ac15141cd8e3e397a0b9c1d30f3e1b8c0cb415d8ec605cc0ae85a104be07321ffc51b06be206c74482f100cd0ed616a860b0e1d029625d80a5076a192a1d8c8571f42001c004846c8103020406083b0844b00641ca800106ae36bc42b8db28033147c1ff83b707761054226843d1b2a14c41be8d8b044a2dc400c8dbb0eca19048038007095e1f2c2cf4019a0c2350c5b882b5072a00047d18357003236bc0038009094e18ec810842f03d110f61ff83b70dea10f4226c3ff07760edc7a586f51b651056748841507fe0edc1dd8d95087b22bc78a443188f63f1220ac3ff07761bd46ac43ff9d0a0ffc1308da8881f15bc1f443ff81c602847b481bf1e450f862618c5a87ab0a6c2ca42f18ce60bc2017c34b005d0036143800c841b08344da805f12650e961d287d280f30a6c03c429f890e0952111c29f222d00360068bb1002903fe2888bb111a5003613d822309a62b7c00691051105003611284d30d2a1444312800d1106095400b82d51f75038683c845f09621b9420880e101fd08461c9818987961d820c3c0470056132405a838d09c61d243568b97003628347cf856304061b7c5c5401d9c56333400e8dd4825f0a1c180401d9bc204bc00e8d4704c2096c7168e031bd615c428885a71c1e0e342eb900904d2032c087401d825e378400e81071c59007607184c50052011c271825d1bd6199c707838d016a1d243a9874b14160072097cde1025e061c6a380e31c062f8471341078ae2041a0c3c4c50052024c130825b0b3238b46f5838d0ae2200c707412f8abe14b47168e031f6e389a083c0e3049a0fa2038cfcf00e2427c0c440bd8092)))) (q (q (ReplayFast.packedGroup 6 0xa42155c28305210aa6853828702322032150c9cb06c90a661428291a07a27b212dcadb13da2b4445f8a64848f32a466a82611a1900c6018831519ae00946a841a18b6213620a7c38d005613243838f9f0ea21edc1a7852d0901030635d87491d9e024c1a7409b82c24342010c14f004203041bc880707b1025e04d902b00f606840d6858900421b64138809683ef07dc0ab4033806a00cc5f64243840e1a2c24a87a10f0e31fc36e85bd21220e2c61341e7877a079c6e9825b1bd108de2fa8334800f0a942c682a8800b0e448598237000a0e4484980011d1a36c4003825b1dad001e1c8914b000a08dc7d180070002424c1ab84a5218238847be8f791a463a3486a86f71f3e0954134839d1d6508de1c8842d06b9001611b83910002090c1ab84a31f4600141c0842d0866303c14883d307a2091c7454291872242cc000824306ae128c7d18005070210cc60783d307a2091c130843a848f092418c4237872242cc000835709463e8c0028381085a39941308d86844f021c238836283ff427c21c8fd083f3379c6e7825d1c4907d637489e50b8628420e8c5290a0100de2ce801c806300c401580371945072e313863300cd066e04990bd091d061e13e8a6482af055c4db8207030e066c522868f050609e44ac90cf143d055e0e581571469072e0cd8a4500be12cc4ac419b850a061e81e8a3482af0a14522805f12b22d940ab41678b461f1458c415784f2287a0a8c3610c9d04be0cd8b0a80a30b7409780510dea15bc142823302a2059c0ab85f703961dea0a8c157050e002c34d857100a21bd42b780a1037e061c13e812f050a08cc1a181510bee072e40b85311091061e17c84d90131055e2b8827d0ade014437a82330686232a0a8c8cb0ef504be14390ef014204bc13e83db087e01dc2b782330686055c0a8829482cf15c434d85f303a2161a0abc57104fa10fc14390ef19ee0e940a8c2d502ad01460288287020305bc0fc405180a20a1c8774051825e040414380a104fa0b5416e81b3034e014418f81fe820315c434d83930be604043f68761035206d41e98415086a0172080c2d9025e0e4c3c6869b07420a1c2f982dd02020e3c21684e50273122443241018726111a072c3cf0801005e23181f5002e08c414c40e380c221a2027c283009d03764128ea4809f017c027827b01ba0b7c16290d901ca019206ec05f009e0b7c16282c7005e238c02f80de809f00bc2c285eb0d2a0b541548101002e0c9a017c15100be00bc2c2857d0c8218fc2c88283009e038c07280dd142a01741858155059604cc8c984610272059c1ca83ad0fb62c543f5887f198e38947048e23030e37720b3c15500be111a0a8c63f02320ccc18788ef005e18d40a882ee805f1614154802f009f039406e8298805f16142be863f02ce190415480171f9e08dc59981cb009e0bac7ca8629047200bc1238205044d091e2b783e6844f18fc1be85b3097a18d43148461048e089c212852f070e13841a787490d46453c04e422788660a420e5c5850552005c599830905d619041738fcf1f2a08dc0b382270c8218d431481cb0fb62c543f59023047208ac150855105590a861e286410c6a18a42308205048e10cc69e864f0a5e0e1c20341cb87660eb425281ca846f161411b82a1055508de11b82a180121d9211bc30909ae161411382a105fa0a842c282a906120bac26b857d0c8218d43148227046e11843dc85e70a3a04e4372834705150a862c282a909ae190431a8629044e153411b83050f71059e05081198232161418582ab054e005c31a8629061a0b1c0b381e902a315bc0a8423184e2094208cc58508d2129408c82ab002e095c8778ec8823311a4252858521a618240c1823108d60462118c21304f20b3c19441198cde17cc23482df058e0a8430484d70b0a16442368411086211747e888450cfe11bc13482b707d61b5481e849510ca2a543d0877f08421b5424a87a30d9a40f444389d1111609fc212810910c202241a685691dfe04640868b2b09de02ac05780a90d4221ac0698235151a1bdc1b780bd1c6e08c475442b78c1210c442285f305be0a842c2841108ba0b1c7e88591056e40f433f86d5065612543d087d90bc2197423a811b15d2296c569447593e6296c4f642b78cfe1b5415b872309290ade1468591056d11be3048431108a0a2a236c5f305be0b1c16280de88d7083c82384f710d111a62f99104881718c431284d308d2102a176c05f05d911a62bf84d308cb17cc2d9446384e63a22230c6350c52019a22ec431188e3f2a22bc8590c821e620ddc6091a3906e60dc81ba863f0f4c02e421b828e0c7c3d0879d0f0e1acc5c2821a871f43bc16a855883df07bc2724045834e01121adc38f06b5107e2b980668817102c033441985860af220ac1db088d073623181cc881715b472540f78ae203da204c03109922a0214ec1250539101e04e837d0a5e248c2ed828b0d46157c3db919482c3016c10187a10f461b74366816103ae056a202c405207a0b645344405880a101c1ff828a880f0b5c4e48a75059e295c6028a60880b0a1481e8a6887ff40f4141827b14d102ce10381410b7a1a242498dc7216a1e843ce80490fb21dac0a085bd040e371c24f86891ed615ec22a90b50aee13cc01380b318010fc62ed80490eb90f861758166814b433427680a4877b) (q (ReplayFast.packedGroup 6 0x181c00582850d2e13642c08099072600dc3b0873b06ee104c09c409b840a3bbc776838b19e1019e14382cf05aa00dc36a903d02ee026c4ca8243131e058c13e806682c705dc16a82cf050e40f401b86d5013626544cb8b130b69019e81e8287059e259c16a899517f61e74398806712ae112c2da40678d2e175416782870ae20aa42b7897d0f86019c11f828d0bee0b9204dd03d0ae2016c04d815d0caa0b9c13f827d14d63e5c05686c902c63fac0c98a3c82ef40f414382cf05aa25044fa82910f6a09f44e140f186423fac3c1826f09d608ec0bb91230e0e1acc07886ae82bb088c5fd409f898a12fc7354037850e0a1401b903d130e2b24105819a80bf024c880403784fa0a140ae403585fe0ccc17f8035147e06b400f828300be062c57f89f9153a01bc01b80db0b3a027a0c5c023089d017e1418999153a06b416d82d115fa2aec105859b0b7e244c3ee87a50fd100d60d68a9d02420644006813300be26640c5803480f343642d8902504b100d654e8191035a0484006813302b201e46548d4f045608a46b188b500690736853830b058a1932076c3bb05dd038607086f51a9d03860448005009e0e54830913b0692399c3b083e9081e00042b98e650fda0ec447d4039806a022400f8890806b362c01c804f006a441c006801f1e661bd478a84c91e5a39a407082111e4e342c30f8417063e1d3c3e080ed1e6a0ad4298897481db007c7998f2d1cd203b44134039809e00d4883800d1e5a1bd40708f151e4e105c0434035806a1bd478a4035803e3ccc00c825b0696007c799804f16da00e400680351e6a073430f81351e59096e00f87f4840f013c1f440359f6a1d4c37f84cd006a1c7473441cd9cd2412c0e6882683c3013c0a741cda08203d48208e69001a216c15a8f35039a038c0f084191e5907362c29047094a0a5c2d940978072025a076c04f16da00e400680a10322199c78a84d1026a17cc30f81cd1e4e03b420b886f10b60b1403741cd809e02840da81a921de160c07081cd1782411c23d84a5055907a672c8d7f04c23c220e2c2870ec20bc4112419384da0aa40c941b1801a209c20b8f78832708fc561414f81b640aa08fc14f0739042e20d810b07da1bec29884de809717ec0254111823e044405480ab0d79059e0b78c56827b133c0e2412d827604f435740cb885e0a7a059c91b108d014e81e86aa809f40f402f804f0522013c02f8283050e27cc2968323140d013e141804f0fd60a1c1418a950a5a04b2027c19305aa0a0c14380b315de2fec3d087d9009e2bb425081ac809f014c141804e816706c410384930f3a1dac7f587a10e42064c15d828300be032c0f483dd02ce2b6c46888cd15a23b2c13d825b14ca097413790a5057202cc2754167850614b40b341e985062b2444683188363081c141814d15b6223413d8a6a83270a0c02f82df0be6064a0b3c27b0531014e029828300be0a1c0d8903d005a2b7448c8ad880a70a1c0b3828300be014c0f48ab104f6223452e41e982ce09ec141805f00a60a1c81e8a9514a615241e4416782ce40f402f8283050e00b457889f7040e2acc1438af10a920aca0b3c1670a62081c3c281e882cf0a0c02f8287207a27cc0b383238a9209ec4e1416782ce16744f7431f80560d4218cc27b02b90bee2968564856709ec53641e9850e06b477b83fe809f017c0c982df009e1f0a0b6c16d03d10a6677b8ecb14cd07360e68410846321ec297809d07e20df20e8c019188506be28081d10a41017621b805c80c30ccc07c88ef05d606bc1188061054901a61598068806f046c01b424d8ae61a7a0fdd0cd022506de14a82c30c9906b660b808704f210140d689a505c61ed458b41ad8506305a00fc571035a007a0d1c40b0a7503d606d80f4803f007c1f4415da07a298a00fc01f032503263a385c70ba6106c6498d1480830cdc10c402387d217cc34a856f00a215c40db8fb90c9a181c186827d0046173c0ae85f30ae206dc16e864d04fa07ec34a81a30936318402090c109b10106005858101320dc4064804083f715c42f981b70c9a06bc7dc830d0c0e01442b7869504fa008c2e7815d82ba0144435887b10ca0c8c1da41b78be61a542b881bb00a209f40fd81b70d1a206c76441fb8d2a09f43b085f30ae206ec1dc805105ba02c43178ec8810f40f45698087050a2c1a043d03d15a60a0c4ce827916ca101203fc07f010e0f620f5c1eb1f2101960fd80fb00c908961f4840f083d0816102891d19f508161c4838d1df507de0ba878a835b06b412641f18a320bea0e2c4cb20c906b60c98287003f06b4312863f0c7a007c102889c835b0a1c1cc4185844a36e208ec1f7023a0a620b5c213030a0f9406d81c482cb170411a407b80f607a203cc05f02d6059403c40db835a05bc01c83a703e2036c1ea431589c2138c7574305824a0d7a17ec2c50b610be62c586d30cae211a177c45107510b9e3498490859703ac091403d80fe00f2155c02b08990a4e33582aa810b0a4c04242a986160aa2118c07f04610b162058118856f06cc1d140bd867a02f2156d13f08f1034604880d08557198c1aa41e5864a079214cc08f12dd047604a81f68027004c87b81d5023a1e7a12bc27304ae18140334173992e05cc247429185220a0c4a1820b053227fc1558a010d1209e486789c685570a6415582e304f2) (ReplayFast.packedGroup 6 0x4661158a2d16ca286a06dc08f213a301c54240d985b2110c06c82d500a640f44e88cbd14ed036621f85f30d2a048c00f82d501b21914303824081b311ec120408d8be61a5400f82d905aa13fc346860902e610fc120808d0be60b5400f83670d1a182406c82dd0d2a139408c849b01b63b22046c5f3011905ce2f98021011b1a54046404d870e01320b5c01f036d04d600f8ec88247007c0dd4119803e06e208ac5711f71013e00f804e821f056413541078ae20aa2075c01f061a1a647f040e587160eba060c02b018101a62638068816308040b9408d803e213203bc38b07e101061ed80b0807f0e14170800b85ba002c03b803f08f606ac14281db088a0c443098761008210bc07240778ec21544005803f037e06ac00f820f006e11f41548697049209f41dc801f052621ea01fc169007e01dc3b0800b07a60b0a03bc08d001600fc0b78709000a119c09a803702de083c8278da7050a06440ac82d3054a01da046c20f02de23ac42c84b1053a00fc002876100160a140c88159026a0f2c01b807789ca007c45387eb0a9e1d640e8838d011a03ac0918b72807f1d842a8816f007e01dc38481eb094a300a03bd0b3007f157c30f8034801701dc16e80450d2e1d842a8816f041e070c0c0817f02ce078c00f8445219607941d981eb0016001401f4077820e05bc10782850622060c03b81c2820f05bc0e4801f0072027c6c0868100ea05bc006855f041e06440ac803505a60e3418286f51126397c1658ee28197041406540dd81c2397a06dc25704a103260998114817f0c44006403b807602fc16282bc817f429c15e403b808a00cc044801f057a0c8c06d85f3023200ec5f781b508f62f0403d85ab07c63f740858357040e0e141b7864f020e207c09480dd017e09fc06481ad15522a0c17b86b70809032600681b1082e03242968f28819316a412340bf801a00ac42d80bf035a046c45a40bf80560f1429680bf07e23c7a05fc43d140e029c841403b8076007c019819f057a036c3408045017e0f641b78206817f0af40228033202a0d5c19c816b00f900ee022810a80670af401d801f037e013c03b8033021e042c04dc393114501ee2f990d8807700cc11b80770066043c19982bd037e06cc1c9810b00760d5c06383d903ca089a03bc20700671bd4028857304fa0af40df80db0366064405f8033006e1d8403b81a707a60a540ed808280ef007c2d586530ba6171c06482b5081a229404d82eb077100ce00f86f5017e15bc028857304fa157c18082bd037e036c0d9838507260f6c15b807703ca05a42448449086e01ec01940bf80a201142d840338b5602fc0fc831509f200cc3dd875106a20c0a027c04f0399010602782248047013c0204021809e008a005c00b004100460278010823b013c08e4077809e01da162c04f0589046602781188077013c01d4081801602021adc04f0b69043e027810e856f013c15b434d809e0d32171c04f05c50d5e02783d686ab013c36a4349809e1b1a1a3c04f12750cd6027858e84d7013c135432b809e230a180c04f06010ca600587b8864f013c3c84325809e1c92191c04f21dd0c860278f9c8633013c898428b809e0a2a10cc04f04310bfe027894485fb013c4a542f7809e25c2178c04f12d50bbe027896c85cf013c4c042e5809e260a16dc04f12f90b2602789848567013c49f42ad809e2542155c04f12c90a860278968853f013c4b34299809e262a14bc04f129d0a36027895c850f013c4d34283809e263213dc04f12fd096e027899284b3013c4cd4247809e25ca121c04f127108be027896e8457013c4a94229809e24f2111c04f1299085602789ae8423013c4bc4205809e255a0fdc04f12bd06a602789548347013c49b419b809e25820c9c04f1355062e02789ac82ef013c4a04163809e263a0a7c04f1329052e027895a8273013c4b1410b809e0f9a080c04f131103de02789968143013c4a44099809e2642005c04f0015025e628822c80eb01d400f824680eb3354085804f0132028407b804f060201d404b881e81ef003415a82af1a1e0bf46774099813203dc10340998abe03dc03a8035103e0264027830100ea343466a8667012e44e4680800d1a0a0edc68483ed026a106c68740f7809e04041c286f51a0233540068d0901ee184468740f7801a1bd4680804f0142064487780750072335426280f708f604645e08cef1a0e344c157837281ef042c2d840758216013c2b880f7034601d2085c01f009e042c006814f103d042e66a801f103e226c02786671a02007c68685f30bda17d41198d0f10320ad408582f719dd00d601b8034814b0cec80884088133340c37a814a808b446c022828704fa0a14028809907b60e9448b8045050e09f404c83db02d20e9204cc0450ae20aa413e9137035200dc85987610132076c1e988ca81330a1c0c540458ae20114422860703f63f74304864d0d2e067c0f68287001609f48ba809909ae0d6c05240998ae2157c094881f01ba1afc1558f2c808b02643148697050e028409c8163050e0c0413e8215008a0f6c15b84350705011610a81a703661d84117804507960bc20b1c57104fa0a1c05082a9226e058c465803682c70a1c05081a7060209f414283db056e01dc0ed856f14f20b24230413997de026637a82870ae23ee405081b30c06182415090ef1672))) (q (q (ReplayFast.packedGroup 6 0x6600083db00d50006000827d00820af400c803481070a843f08258808309f4024800b0ae21d8402a8040809300cc01c40198032146c02b4001800200d61428009a07a000a000c5710abe00d4004800103121baa000c5711efe0ec40008f78801315c47b78d2b0abe00d404186eb1ebe1bd489d90c100923a5c0c28f851c5204f415a809700da3e8c3b08c030dee000400483c5094e1a8c3aa8f79082240842288425075612641b640838ae200140e88f7f00a21d841e982bd0832002c041406b9f4a015e2b8837c80ab22442e7837c804b0eec1d440038202036c00183db15a202bc1c2820b003e2334468816b0f421e743d187d90d9a3fa4557802500ae0a4402a8395010e2b6c0c3868b0ed63fac2af87e104de429403580f1180a319c1fc825f0d5a39e2043c0db00ae0a440b587a10dba10fc56a80870282210c02f405782b2036c00183db15a204041c288cd11a2110c220808715b62b543458b0b0b7a1b2c3d0879d0f461e1c7f586cd155e009402b8a650fc209bc0358047028a1af202bc27d0007015c00180db0886040456c820b15ba214c09880b280af000c06d844315b62b64080813702ae051c047812e80072b643478101041612543d4800302c22b6a001d16f0202036c56c820b012229940ad817315b6000c7658ab315a21504063836f0c9e015c13b8a7b0f86228c1b181050626117c027869e80af036c0488ad90202082c34784950f42021c0b98adb00063b2c568839506de056c0c884250fb21ca41488385003e2adc396813f0f66065407f912d191a11cc79e400385220404105815b005a0574080829100ae015456c868f0122082c46880030116033405e86950be6048c16a8495157e017c55b87a10f520a3c09f86ef0e520afc160912d01d2059205ec1010006022c148805700aa2b64347820b119a234456d8bfb01a21e8427784f30fb202f456a849f09b611543d7817f0a463b2a05ec12b084a2b6456d810101b6082c06884f305222fec3d4879d00060334045805700aa1a3c1c288cd11a22b441b7810d225a074c0ec813b025a1a8405e839501823aa2086c0db15a20dbc212810101160a4402b8055070a23344688395010e046c08686af0d4202f437e80c10f2e39ba001c1010522015c02a809115b21a3c06d838504162334468817315b610f41a980d103ae02a456884ef09e644b40bf842506de0e54043810d000608d405e8753173e3aa20bfc29101b62b6c5fd87a10f0e0e1446688d110162b543cd82e9093d05ce56c868f0202082c24a81610f51056e0808157011e0a4456c868f066a10f43cf81d50dc604040ab808f032e021a0a3cad90d1e040406d8385119a23440ac815b15b605cc56e813702ae023c043843d0223044413a413781b604042208ad505a6419c2de8ab70f42051c3c3842707d6275456b8137010d05ce0ad8adb0202036c1c2820b119a14ac2208ad505a6419c2de8ecb15662adc3d087a30a8615140a387870f8e10a42138899009213cc04383ef06d1056e22180db840e036c0808ac902b6016c16e829082b7036c13e8a6502022b240108add0d0a082c89a8f9681b7081c06d810115b62c2c3d186cd041609f453280ad01aa002c047815681b704045648adb16161e8c366829102b602b406d8a6482d704040b3c20b091d05860858207078a0b541c2816115aa04041058ad909261e843c3872f01222adc84d80c32249058621f8206825b1bbc3598b8b025a1c1a048cad916ca040202fc05f012204ae1e2810a812300fc0b382ef00be421454a403f951a024413f803f13a22fec3d087d905de080c02f8a950d122a3c2508a9105160dbc02f8a9505de193c5458397012614b409540d18efa124c32e82f4807f00fc514805f02fe2a52048c27f00be2a541778a8901a202444e840d189ea1a2406887cd0fbe43cc7d740d18da21b840c0815a81232a2c01f827f1512017c54a84f514520bbc048805f152a0af4296801f1b71017e0b5805f151a0f6c0b9405f85de034402f8a9881a30364068816b13a209fc5fd879d1fd6058454c810704fa29fc8138a5282c30bbc02fc0af15160bbc0b589d10406017a068c16b13a20bbc0b0827f0d16069c544805b01a22a2a0d3c16104fe28a40b589d105de0f6c5468bfb15161e8c0488e5082c30364514816b02c105ce0d38a8882d700fc5148173151205ac0d84173951605cc17780911dfe02b40d541b1807e28a417783db15162a34048835282d71a2c342827f02cf036454c403f807e2a241a382ef0886110413f8a91151e1a2c2de84950f421e743d187d90f1e1b340b48e471ed62a642c881670112378c0b5416782de083c0b38fbf0616413a0b3c47b02cd06ae13e8a52834f05cc17789d121a21e8c366815b02e60bbc4e890d10f421b740c0c1d721d903461778a290d5603420bfd09d05dd05ce177868b0d0a09fc0108a9882c327441778a99011e42743429103152a2cac54683db151104662b7823280430e1481e8119004208340b0848e8233046416e89ee82330464010820d01b20484247879f0f461b8c36687fa8233008408c811d8656055a08cc021041a40f4102848f0f461b3485d8a1d01b709f410340d981b2008406d8119207a28a208cc021041a123c81e87a305de1b340478fe309b9036e06c8021011a0a1418482790232036c178811d180d) (ReplayFast.packedGroup 6 0x29ea02fc01f0522002c02f8133136602241e5908880bf0a4416289d500be004400f87590076112202fc00b0522008c86c801f09360ecc07a87db20ba0e4c0d2864f00f204d202dc121207a35c43cf86e30f461b3402f806d04f2016a036c7fb0486152427e829080bf1fec040405b8ff605da010c05f016a016c13c806d05b209fc3da8020816b032c5b280b70a5a02d2065c0b70a5a08ba05bc0cb20ce082c34790c5016e02d605a87ea816f02dc065ca070a920aac13c8348816f1a3c10590670dce1f94049900b0f3a1e7c86286590a8e15142a18eff0e621e3c386876903aa02a4055866107820f0c19f838d098602f405c845b075621543b386b1016e05e437940b9867e02e41d588550eaa1ac43a486f307ee0d4205ec21d0442098a05cc3fd0e920d441fa83f31ff902de38586ff04961e5c1314063873a011c0314089857a1d62042c3930c9d01f67408e6f0812354a008c011017202240054011810a004403e4085861a03ac34c8213003e0d9c08180b7010a0a6c0e08905093501f600f830d219a067c0758699042601f404281c6817317f4027901480bf40f402f40b7803e0c3434c80eb06ce054a059c0590a5604e204cd1250b8643ac2718359046a03cc2154001800206b204bc00105d9024600082e2811300041ab408780021742016c0010059020e000828a8103000417e407f80020b9a03bc001146501c600089ea80db000452c406b80022732033c00115c101960008a1680bb000412d405b8002091a02cc00103f5015e0008a3a80ab000457740538002278a028c001137901260008192808b00040c540438002288a020c001149500fe0008a12807b000441c4037800220ea01ac00113e500be0008a4e804b000452640238002081a010c0011545006e0008a188033000456340118002006408583cf0022072c2f9801b03b60cdc02e84488037000400c810b079e0f2c00886410516228c13b90250bfa038c0ed80228033004431981ed08ce1294232401180020f34085400b8002042a002c2c70171000600080050f521d147c340059d5600060008005050a0044572827d14ce0a64056800301263c0c3648feb0016041c560823f04da195477f400b850a000c00280010532024c13e8a67015a1d840088ae51dfe1a2c0058ae280230a14002827d0002299c14c80ad0006024c18c9100800300643648285000600143b0801b000200441aa401b8d9a1e8c0b34019850a000c0028761050200041aa84430022053c3ce8ed080030a1400080110f3a12543458443029d004613e8285053e02dc2a5856f0ae63fac3b5902704da2a9486482db047a02641cb909f0ffa07cc082814880030a140bb827d050a0a7c05b854b0ade15cc0008bfb0f3a3fac3b5902704da2a9486482db047a02641cb8fd1213e032c3fe400184fa0a1414f80b7070a00042af84970f6e1a8c7cf84a90f3a3fac3b5902704de2a9485290c905b602647e4823b072e184c10d400f872a39e2005c0110119001681e803500360f6c01b827d0ade0a142b88025000a002c07b800f020e083410280950031003e1ed825304a212b4089800f03be01fa005c20b07b600dc142827d003600d481e802f0042024c24787a30d9a42ec06980d514d6016c0ea868b1386002c6998a1c805f024c53680ad041622f47814025808a014407b8a6d0f6a2bca002c267000a21ea00dc2850036000c343802506aa0a4419787430f4a2fe2012c01b050a000c1ed800b2142055a00dc0250dea009400283db006e14c42b8801b189d00961ed8037000200941c685310ae200bc0198d970037024c00d402f87b600dc2b88814804b14c41ed803704fa15c401286eb03120f4c2a78d27115e106440f83430389009629885710036024c37a8cb6803714c41ed8037000215c400d8c3919c200145f4401b9b461ea43a28fff0f3e1f441e2828500361764311803e80370a141ed85311b461ea43a28fff0f3e1c3401b83c50ae2053c0288c51003608f43fc820507b6002c81e8617050a0d541ed8037078a09f42b78573000215c40bb86851fb622dc03387a10f3e0b6c10886dd0f0e1da409f8c8b00b201dc1c6909b07860efc0b18089072e006c01283d9073600f2012c1ff064d006e118800504cd006664c903d033a017c090835a80230024008830f062e09f43048115005e010c15e83db0ae2006487d884107bd006600882bd07b615c47d283de80230c5c34b827d061e18241ed847f031e046400c81db088205a41698321002203ec040807102e2019487d40198012006415e857120ba014c0f34019857a0f6c2b88fa5072a417402987588003012400083db00ae3e94035801900820e142b8855f050a09f42d5803111220154447834f0e9a1efc00d8db91ab236a482585050a66185c4d181e9055e350c0de8db2803700041c2834f0e9a1efc3a4875506760a1400183db00ae3e942b8855f01063a5c66f8e3b1d0a087c60f804700da1414012812700361a84299817b02760822041c001070a0d3c3a986c30e920cec1428003063615c444883db00ae3e9410e82611ede3adc695806d2012011c2aa80cf0d420334196813b0ae615bc3a181dd07c203bc0f4406b872a0002020c00107b600640ab8057047a0a1413e820d00060cb43a1873d0d9e3fac041808f21762abc5384019803200042b8839503a1)) (q (ReplayFast.packedGroup 6 0x5a40b880130002020c09280c70015004e0008159000f01e40008443000e40f451b8a3c800f00042208443207a083451e87391471000600f8035000200f401d821708860ccc7648339012e05bc168827104e600840ed81ef03e20daa000c001000e0ccc046400785ae00d42244001800e00ec22180870002004c01780450032023c0fb40138076110c00080870026009410a82c9050e05d461f8020804b023c21e81d50f15004e0038279006d000600380010a56004c0128a31051a41c410584051d9600b45234025a10a06a40cd85fb0b2e073a009c52b0402427444f86d704f6165c17240018002009487b879f0fa2004c024804b00fd009603b802500b217ec2f7403b806a0b642244037806e04e201ac007087e00ec01a802500b2055c3da8279008500d6003803b088200d4087803f04f20ab44468156807f0e14003843f0076110401a803f06de0f1400f906716ca1e8c3668157057a024c2968da11ad236e41ac80d2807f043c21282790082124c30e87a10f3a1e8c3908feb0d9a00fc5108b65029500fe01f8b6500a2289201fc2ad01661f84813823d007e06a2028cb65155e101413080568083010c000802500820164585879d1fd61dac3f0902704de429411e807709d600fc0ca8036806b09e401a403b888200ec00e403f803e00f41848ec88077110400383330192008201ac9b100a22d9401f400784f2001c199801f1d92084c151816f0936063412a80f909620a22003c279064600f489b80f50022008419982d9059e001c02d40118046004416b8279061a023434c801f072a002c22483770b0e00d403d803b0eed00460088081010500b604d80228007017402a84b300ba0154033802d0106008c1c28269003e000c15e80930a5a35a41c980c31b4100b60418023005a0044040c085001500b602e805520ce1e7c386868f02b20d5404180811dfe029c001802d14b6150413b823d04c9020602e80930005019e02e805520ce1e8c36682810005015e15c802080ab40f402a80010d16017404180230006024c585835301621e7c03380570ed202140088397005a0f0202ec081207a0172040c0bb0102058c3478159069a1152040c023050610fc0a78081040a1a3c0ac835500420d342cd86df04221f0c04480f70a560be2044c023087e004423b887281031a3c81e8283022e057a03cc20d001201e4000801d0106008c134844308820b4c1ad9067207a10f43d08aeb11b62b9c55c812f0af6075c05580a9015e1e1c3948661013101e610680090042048464c819c8013047404a800880e3188466c406d872a3612035c01f01ad019600f839e80bf007c1e38e3280b716c42724053803e0df40d7804f810609a42718b08807b00f418382bc807b0af40c182cf04f20ce41a283230ab2066418e4037944e2d940174035858a429a00ec2910037013c02d801b003a01440118385006a014c0464035807e0004049801d00a200f401b80650d1604bc0888efe803b000481e8035061a023400e806480a7013c01f903d006a016c00d8093061201c40ba805303f9016e01f804f0416024c81e9101006a014e056827900d5013e01f8093007e082c29680a3009e02444e78053029a2712029c03f0a5a028c02780830122273c16789c10b7e008441688290d1e0e14833900b1dfe1e8405480ab0cc21ca40a186bc809f002c296804f00460dbc3278397007e3fbc833404f809e40f413c89f0809f00fc011804f0f06100a027c03f070a14b454b820b0d1e419c17d900b1dfe1b9c3cf81d7015202ac330865d0a8a150c3868769017a0f0c1e084c301720e5c0a8842a803b0074010403f809e0b6401f404f8042088c00e82fe807f40f40bb401d8bb2112402d859b0bb200fc00e81a300a2419c3d0879d0fb21dac07f89b30baa055453d8361089e15ac39589b8803b00fc2ec804f00be1f0c2ec801d0212014c01f804f00be01b435a85b901be00ec22b406d803a166c1bf82af064a007c585903d0f421f6407f891313b6022418680e080bf01b415382a50b9a03f406f404f80a600fc00f85d9214e0b1481e851500da1ad42df89da807f014c03c803f009e10c4853403f80a601e41f5801d0b363f2c01f805f010240f41a640818bb212cc83387a10fb203fc48989db0b720554166405fa07a00d201fc0eb0102082c02f803f00e2372484a87e881031a2c15980a102fa180422d878f0edd017e345859b041615a4833814d09e613bc3d0879d0f461dfc3ec878f0f8e03fc489805f0cae19742dd845b08b2159c20e8dc903aa141441880a51dfd01e600e805b0b36068c028906709661e8435587d901fe0b3c4d940538b36020403c87a10fb203fc02987a90e8a082c345877906620b3c4fb4081852e3b443cf87d10c460a4203cc20b20ce3f6c00d40538452014c84289e6803b007403c82970b361a2c040848d0f3e1e8c3e887c7112d01e62cd820b0fd21e843ec80ff016a01e402940b5a10a02d203cc77f08420fac2ec8078816b166c10587e90f421dfc21083eb0fb203fc2ec801d00f2279a02fc0eb059e278200ec01f0d16166c2ec848d0f421dfc3ec8423084203fc1a583eb00be00740998913207a01e4044c5d900a6276c0fa85e30d320c344ee810306ea161a02fc5d90b36016c345848d0f421dfc211842107d60d2c3ec80ff00bd01e6224806d86f6) (ReplayFast.packedGroup 5 0x11800500220af4000801f072a16ac0048003000e0072004c00500220004004800704320e142ec843f0d2a036404685f305aa17b4099816d00a6249a002c001010609a400f8005001600346ad8e971c7a33842eb800e801b0e540058005003e0004003808304d20e142d5800d002e00540098f511b720064825809320a9005e000808304d20014005800d003e0e1468b809d00de34bc3088ccb00c2183c0104013803e16ac0418269002a138c1ce804f00263e7c2ec8d9708a616c46de4015803e06bc00a8ddf0042268c44240158106007c0d78273004201841798ea104660ac42d88eb88027007c2d5808304d2013c2eb85d9047209cc00d400d803e00e403a806b1b19002e0028001000e020c134801f070a1bd42d5800b006600e403a8f171d4a0e7400980f50019002e0198e6a800b007c0028015002e00cc005401780de21e2005c00b002a005c10f8001010609a400f8385072a335c018888f1aa2011c1ce8701169e138c3838f9f0e06148c045875b0d821d4435887b7072601f419e8c8d0f5a1a94212857501ce0fec73980e501da104a00bc3951c6900560058261002a005c1ca8d64802f0004041800b04c2132c00a801704e60014003801f070a0e54655888f009e176400dc24d06220b7c179824f03420ca200bc01f072a08e200ac033000b002c06e8261000a358c37a8ea2800b01d400580dd0052098400f8039013e0004003808304d20e141ce804f1f3e176437b822d05be01b437a8129010609cc37a81e1018a003412685af112600141a085608017000404182690016005400b8039023e38ca00bc0150016007c7f88001010609a41c28017008e047c00d827104e60c5c18882f30066060c1228d59057601cc060401b8002020c134800b002a005c08f801f00660df200bc033003e35240d7808304e6097c5d782f3134608cc71880171b7e01a42d88e3e802f14f471c40158016007c7f88001010609a4130825d002a005c00d811f1abe09cc01282f3134608cc6b082b10b6235aa012c001010609a408f8261005608b459083931acd006e01080198106007c1be827305e6268c11981e9056216c403240178072047c02f4015801600040418269070a00cc01c811f104a0784006861100de3a9a009c02b0e0e3e7c3a886f70f4e0c7c116811b0035002e03a800b00660984000808304d232d46528393195a01342968014801700040418269070a333c0198ca308121d241c98f9f00e1001e22181590002020c134801f070a002c003824d002605bc107865b00420c4405f803909ca30d403a802700c6005c41240078002056400880068017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24986 : (runProg 6 (evenMask 217) (s24986,get4 s24986 0) p24986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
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
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h44 h46 h48 h82 h84 h86 h88 h90 h92 h102 h104 h106 h108 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s24986 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3992,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z5027 u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2105,(R Z6288 u83 83),Z2105,Z2105⟩,⟨(R u63 Z3140 63),(R Z7126 u30 30),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4366,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R Z5522 u90 90),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6664 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3265 63),(R Z7263 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4610 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1496,(R (R Z5789 u102 102) u106 106),Z1496,Z1496⟩,⟨Z2700,(R (R Z6829 u30 30) u68 68),Z2700,Z2700⟩,⟨Z3498,(R Z7609 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z646 79),Z4846,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1815,(R Z6108 u83 83),Z1815,Z1815⟩,⟨(R u113 Z2943 113),Z6969,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3713,(R (R Z7850 u46 46) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4040,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5094,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6416,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R Z3201 u30 30) u46 46),Z7161,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4422,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1273,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1273,Z1273⟩,⟨(R u49 Z2524 49),(R Z6713 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R Z7330 u83 83),Z3317,Z3317⟩⟩,⟨⟨Z478,(R Z4672 u106 106),Z478,Z478⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5890 u83 83),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2756,(R (R Z6870 u46 46) u68 68),Z2756,Z2756⟩,⟨Z3566,(R (R Z7708 u30 30) u46 46),Z3566,Z3566⟩⟩,⟨⟨Z702,(R Z4874 u102 102),Z702,Z702⟩,⟨Z1885,(R Z6158 u116 116),Z1885,Z1885⟩,⟨Z2987,Z7007,Z2987,Z2987⟩,Z3760⟩⟩,⟨⟨⟨Z88,Z4132,Z88,Z88⟩,⟨(R u22 Z1026 22),(R (R Z5158 u102 102) u106 106),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u108 Z2277 108),(R (R Z6520 u30 30) u46 46),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3222,(R Z7189 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z341 79),Z4504,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1364 u28 28),Z5655,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2543 49),(R Z6738 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,(R Z7434 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z519 15),Z4740,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6000 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,(R Z6897 u46 46),Z2806,Z2806⟩,⟨Z3617,Z7742,Z3617,Z3617⟩⟩,⟨⟨Z718,Z4953,Z718,Z718⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6194 u82 82),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u63 Z3036 63),(R Z7038 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3823⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4314 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u22 Z1095 22),(R Z5436 u106 106),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2327,Z6566,Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R (R Z7239 u30 30) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4534,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1447,Z5729,Z1447,Z1447⟩,⟨(R u49 Z2597 49),(R (R Z6762 u68 68) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3439,Z7488,Z3439,Z3439⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4766,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1765,(R Z6058 u30 30),Z1765,Z1765⟩,⟨Z2860,(R Z6919 u83 83),Z2860,Z2860⟩,⟨Z3665,(R Z7795 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z743 79),Z4986,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2075 104),(R Z6236 u83 83),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7067 u83 83),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z5039 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2128,(R Z6306 u30 30),Z2128,Z2128⟩,⟨(R u127 Z3154 127),(R Z7133 u46 46),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z247,(R Z4378 u90 90),Z247,Z247⟩,⟨(R u88 Z1228 88),(R Z5532 u90 90),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6672,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R Z7271 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z459,(R Z4624 u106 106),Z459,Z459⟩,⟨Z1530,(R Z5804 u102 102),Z1530,Z1530⟩,⟨(R u49 Z2719 49),(R (R (R Z6835 u30 30) u46 46) u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3506,(R Z7630 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z657 79),(R Z4850 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1822,Z6120,Z1822,Z1822⟩,⟨(R u113 Z2953 113),(R (R Z6988 u30 30) u46 46),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4061,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u22 Z881 22),(R Z5104 u90 90),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6436 u46 46),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3210,(R Z7170 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z302 15),Z4452,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1285 u90 90),(R (R Z5567 u90 90) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2528 113),(R (R Z6720 u30 30) u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3321,(R Z7353 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z484,Z4700,Z484,Z484⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5956 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2767,(R (R Z6880 u46 46) u68 68),Z2767,Z2767⟩,⟨Z3575,(R Z7721 u30 30),Z3575,Z3575⟩⟩,⟨⟨Z706,Z4889,Z706,Z706⟩,⟨Z1896,Z6164,Z1896,Z1896⟩,⟨Z2992,(R Z7013 u116 116),Z2992,Z2992⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4144,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1039,Z5166,Z1039,Z1039⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),(R Z6530 u30 30),(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨Z3226,(R (R Z7198 u46 46) u82 82),Z3226,Z3226⟩⟩,⟨⟨Z349,Z4514,Z349,Z349⟩,⟨(R u92 Z1377 92),(R Z5708 u102 102),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u49 Z2547 49),(R (R Z6745 u68 68) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R Z7442 u30 30),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z544 79),Z4746,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6020 u68 68) u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),(R (R Z6901 u82 82) u83 83),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3632,(R Z7756 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z722,(R Z4959 u106 106),Z722,Z722⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6202 u82 82),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u127 Z3050 127),(R Z7044 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4324,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1129,(R Z5457 u106 106),Z1129,Z1129⟩,⟨Z2338,(R Z6592 u116 116),Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R (R (R Z7245 u30 30) u82 82) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4550,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1471 u30 30),(R Z5735 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2632 113),(R Z6784 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3456,(R (R Z7585 u30 30) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u108 (R u92 Z601 92) 108),(R Z4804 u102 102),(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,⟨Z1788,Z6078,Z1788,Z1788⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6930 u83 83),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3672,(R (R Z7812 u46 46) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u79 Z747 79),(R Z4995 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R Z6252 u30 30) u83 83),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u108 Z3100 108),Z7080,(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4016 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z5045,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2134 u106 106),(R Z6336 u46 46),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3165 127),(R Z7142 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z262,(R (R Z4388 u90 90) u102 102),Z262,Z262⟩,⟨Z1238,(R Z5536 u90 90),Z1238,Z1238⟩,⟨(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48),(R Z6698 u46 46),(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48),(R u48 (R (R (R Z2477 u44 44) u46 46) u47 47) 48)⟩,⟨(R u63 Z3273 63),(R (R (R Z7287 u46 46) u82 82) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z466,Z4640,Z466,Z466⟩,⟨(R (R Z1548 u86 86) u90 90),Z5825,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2733 113),(R Z6840 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3536,(R Z7689 u30 30),Z3536,Z3536⟩⟩,⟨⟨Z671,Z4854,Z671,Z671⟩,⟨(R u108 Z1846 108),Z6132,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2965,Z6992,Z2965,Z2965⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4073,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R Z5131 u106 106),Z935,Z935⟩,⟨(R u108 Z2219 108),Z6446,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3214,(R (R Z7175 u82 82) u83 83),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z314 15),Z4470,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1297,(R Z5585 u90 90),Z1297,Z1297⟩,⟨(R u113 Z2534 113),(R Z6725 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R Z7369 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R Z507 u106 106),Z4726,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5964 u68 68) u82 82),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u22 Z2773 22),(R Z6884 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3589,(R (R Z7729 u30 30) u46 46),Z3589,Z3589⟩⟩,⟨⟨Z710,Z4906,Z710,Z710⟩,⟨(R Z1920 u102 102),(R (R Z6170 u82 82) u83 83),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7025,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4156 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R Z5418 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2295,Z6540,Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R Z7217 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4519 u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u92 Z1426 92),(R Z5717 u102 102),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u49 Z2551 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3399,Z7451,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z555 79),Z4753,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1736,(R Z6028 u68 68),Z1736,Z1736⟩,⟨(R u127 Z2840 127),(R Z6907 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3639,(R Z7766 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z728 15),(R Z4968 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2009 104),(R (R Z6218 u46 46) u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3061 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4340,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1158 88),(R Z5473 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2342,Z6608,Z2342,Z2342⟩,⟨(R u127 Z3256 127),(R Z7249 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4580,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1481,Z5751,Z1481,Z1481⟩,⟨Z2655,(R Z6808 u68 68),Z2655,Z2655⟩,⟨Z3464,Z7595,Z3464,Z3464⟩⟩,⟨⟨(R u108 (R u92 Z610 92) 108),(R (R Z4819 u90 90) u106 106),(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,⟨Z1797,(R Z6090 u116 116),Z1797,Z1797⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6936,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3686,Z7817,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z751 79),Z5006,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2087,(R Z6260 u83 83),Z2087,Z2087⟩,⟨(R u92 Z3110 92),Z7098,(R u92 Z3110 92),(R u92 Z3110 92)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4028,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z810 u112 112),Z5055,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2146,Z6346,Z2146,Z2146⟩,⟨Z3182,Z7150,Z3182,Z3182⟩⟩,⟨⟨Z284,(R Z4404 u90 90),Z284,Z284⟩,⟨Z1248,(R Z5541 u90 90),Z1248,Z1248⟩,⟨(R u49 Z2514 49),(R Z6706 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3294 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z474,(R Z4656 u106 106),Z474,Z474⟩,⟨Z1553,Z5854,Z1553,Z1553⟩,⟨(R u113 Z2744 113),(R Z6847 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3553,(R Z7696 u30 30),Z3553,Z3553⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4865,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨Z1873,Z6146,Z1873,Z1873⟩,⟨Z2978,Z7000,Z2978,Z2978⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4109,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),Z5142,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2229,(R Z6504 u30 30),Z2229,Z2229⟩,⟨Z3218,(R (R (R Z7184 u46 46) u82 82) u83 83),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z331 79),Z4484,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5601 u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u113 Z2538 113),(R Z6730 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3341,(R Z7397 u83 83),Z3341,Z3341⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4736,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u92 (R u88 Z1650 88) 92),(R Z5978 u68 68),(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6890 u30 30),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3596,Z7733,Z3596,Z3596⟩⟩,⟨⟨Z714,Z4913,Z714,Z714⟩,⟨Z1931,(R Z6182 u82 82),Z1931,Z1931⟩,⟨Z3018,(R Z7034 u116 116),Z3018,Z3018⟩,Z3794⟩⟩,⟨⟨⟨Z156,Z4178,Z156,Z156⟩,⟨Z1075,(R Z5428 u90 90),Z1075,Z1075⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6558 u116 116),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u63 Z3238 63),(R (R Z7224 u82 82) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4526 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5722 u102 102),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6755 u68 68) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3418,(R (R Z7483 u46 46) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z565,(R Z4759 u102 102),Z565,Z565⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6036 u82 82),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u127 Z2850 127),(R (R Z6914 u82 82) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3647,(R Z7783 u46 46),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z736 15),(R Z4978 u90 90),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z2029,(R Z6225 u82 82),Z2029,Z2029⟩,⟨Z3071,(R Z7058 u83 83),Z3071,Z3071⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4352,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5511 u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2347,Z6626,Z2347,Z2347⟩,⟨(R u127 Z3260 127),(R Z7255 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4593 u102 102) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1492,(R Z5758 u102 102),Z1492,Z1492⟩,⟨(R Z2670 u20 20),(R (R Z6814 u46 46) u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3489,(R Z7601 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z630 15),Z4827,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1809,Z6100,Z1809,Z1809⟩,⟨(R u49 Z2921 49),(R Z6960 u30 30),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3703,(R Z7840 u116 116),Z3703,Z3703⟩⟩,⟨⟨Z758,Z5018,Z758,Z758⟩,⟨Z2096,(R (R Z6278 u46 46) u83 83),Z2096,Z2096⟩,⟨(R u63 Z3127 63),(R Z7119 u30 30),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3994 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R Z5028 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2107,(R Z6290 u83 83),Z2107,Z2107⟩,⟨(R u127 Z3151 127),(R Z7127 u30 30),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4368,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5525 u90 90) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6666,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3266 63),(R Z7264 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4612 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1497,(R (R Z5796 u102 102) u106 106),Z1497,Z1497⟩,⟨(R u49 Z2701 49),(R (R Z6830 u30 30) u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3500,(R Z7620 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z647 79),Z4847,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1817,Z6110,Z1817,Z1817⟩,⟨(R u113 Z2946 113),Z6970,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3716,(R Z7851 u46 46),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z35,Z4042,Z35,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),Z5099,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6418,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R Z3203 u30 30) u46 46),(R (R Z7167 u46 46) u116 116),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4436 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1274,(R (R Z5556 u90 90) u102 102),Z1274,Z1274⟩,⟨(R u113 Z2525 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R (R Z7343 u30 30) u83 83),Z3318,Z3318⟩⟩,⟨⟨Z480,Z4676,Z480,Z480⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5938 u46 46),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u22 Z2757 22),(R Z6872 u68 68),(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3570,(R (R Z7709 u30 30) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z703,Z4877,Z703,Z703⟩,⟨Z1886,(R Z6160 u116 116),Z1886,Z1886⟩,⟨Z2989,Z7008,Z2989,Z2989⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4136 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1027 22),(R Z5159 u102 102),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u108 Z2288 108),(R (R Z6524 u30 30) u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3223,(R (R Z7191 u30 30) u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z343 79),Z4506,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1366 u28 28),Z5661,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2544 49),(R Z6739 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,(R Z7435 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z524 15),(R Z4742 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6006 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2808 63),(R Z6898 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3618,(R Z7744 u46 46),Z3618,Z3618⟩⟩,⟨⟨Z719,Z4955,Z719,Z719⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z6196 u82 82),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u63 Z3037 63),(R Z7040 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3826⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4318,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R u22 Z1099 22) u24 24),Z5454,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2328,Z6568,Z2328,Z2328⟩,⟨(R u127 Z3249 127),(R (R Z7240 u30 30) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4536,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1464,Z5730,Z1464,Z1464⟩,⟨(R u49 Z2598 49),(R (R Z6763 u68 68) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R Z7578 u30 30),Z3452,Z3452⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4767,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1773,(R Z6060 u30 30),Z1773,Z1773⟩,⟨Z2870,(R (R Z6921 u30 30) u83 83),Z2870,Z2870⟩,⟨Z3666,(R Z7804 u46 46),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z744 79),Z4988,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z6242 u83 83),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R (R Z3095 u28 28) u44 44),Z7069,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z5040 u106 106),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z2130 u106 106),Z6310,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3162 127),(R Z7134 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u22 Z250 22),(R Z4379 u90 90),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5533 u90 90) u102 102),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6690 u46 46) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7279 u46 46) u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z462,Z4628,Z462,Z462⟩,⟨Z1536,(R Z5805 u102 102),Z1536,Z1536⟩,⟨(R u113 Z2727 113),(R (R (R Z6836 u30 30) u68 68) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3525,(R Z7631 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z658 79),Z4851,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1828,(R Z6126 u30 30),Z1828,Z1828⟩,⟨(R u113 Z2955 113),(R (R Z6989 u30 30) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4062,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z882 22),(R (R Z5108 u90 90) u106 106),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R Z2215 u47 47),(R Z6438 u116 116),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3211,(R Z7171 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z305 15),Z4458,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1286 u90 90),(R (R Z5569 u90 90) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2529 113),(R Z6721 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3323,(R Z7356 u83 83),Z3323,Z3323⟩⟩,⟨⟨Z486,Z4704,Z486,Z486⟩,⟨Z1606,(R Z5958 u68 68),Z1606,Z1606⟩,⟨(R u22 Z2768 22),(R (R Z6881 u68 68) u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3577,(R Z7722 u30 30),Z3577,Z3577⟩⟩,⟨⟨Z707,Z4901,Z707,Z707⟩,⟨Z1897,Z6166,Z1897,Z1897⟩,⟨Z3002,Z7015,Z3002,Z3002⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4146,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1049,Z5169,Z1049,Z1049⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z6532 u30 30),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3227,(R (R Z7199 u82 82) u116 116),Z3227,Z3227⟩⟩,⟨⟨Z353,Z4516,Z353,Z353⟩,⟨Z1383,(R Z5710 u106 106),Z1383,Z1383⟩,⟨(R u49 Z2548 49),(R Z6746 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3394,Z7444,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z545 79),Z4748,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1712,(R Z6022 u68 68),Z1712,Z1712⟩,⟨(R u63 Z2826 63),(R Z6902 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3633,(R (R Z7763 u46 46) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z723,Z4960,Z723,Z723⟩,⟨(R u104 Z2004 104),(R Z6204 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3051 127),(R Z7045 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4326,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1142,Z5462,Z1142,Z1142⟩,⟨Z2339,Z6594,Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R (R Z7246 u30 30) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4552,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1478,(R Z5736 u106 106),Z1478,Z1478⟩,⟨(R u113 Z2634 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3458,(R Z7587 u30 30),Z3458,Z3458⟩⟩,⟨⟨(R u92 Z603 92),(R Z4814 u90 90),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1789,Z6080,Z1789,Z1789⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6931 u83 83),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3680,(R Z7813 u46 46),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z748 79),Z4999,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2083,(R Z6254 u83 83),Z2083,Z2083⟩,⟨(R u92 Z3101 92),Z7081,(R u92 Z3101 92),(R u92 Z3101 92)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z787 79),Z5048,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2135,(R Z6338 u116 116),Z2135,Z2135⟩,⟨(R u127 Z3166 127),Z7143,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4392 u90 90),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1239,(R Z5537 u90 90),Z1239,Z1239⟩,⟨(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),(R Z6700 u46 46),(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48),(R u48 (R (R (R Z2478 u40 40) u46 46) u47 47) 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7288 u46 46) u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z469,Z4644,Z469,Z469⟩,⟨(R Z1549 u90 90),Z5826,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2738 113),(R Z6842 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3538,(R (R Z7693 u30 30) u46 46),Z3538,Z3538⟩⟩,⟨⟨Z676,Z4856,Z676,Z676⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6136,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2969,(R Z6997 u46 46),Z2969,Z2969⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4074,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z937,Z5135,Z937,Z937⟩,⟨(R u108 Z2223 108),Z6448,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3215,(R (R (R Z7177 u30 30) u82 82) u83 83),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z315 15),Z4472,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1298,(R Z5586 u90 90),Z1298,Z1298⟩,⟨(R u113 Z2535 113),(R (R Z6727 u46 46) u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,(R Z7386 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4728,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u92 (R u88 Z1643 88) 92),(R (R Z5966 u68 68) u83 83),(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨Z2774,(R Z6885 u83 83),Z2774,Z2774⟩,⟨Z3591,(R (R Z7730 u30 30) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z711,Z4908,Z711,Z711⟩,⟨(R Z1922 u102 102),(R (R Z6172 u82 82) u83 83),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7031 u46 46) u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4158,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1071 u86 86),(R Z5420 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2312,Z6546,Z2312,Z2312⟩,⟨(R u63 Z3233 63),(R Z7218 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4520 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5718 u102 102) u106 106),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u113 Z2572 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3412,(R Z7458 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z556 79),(R Z4754 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1737,Z6030,Z1737,Z1737⟩,⟨(R u127 Z2841 127),(R Z6908 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3641,(R Z7767 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4970 u90 90) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2010 104),(R (R Z6220 u46 46) u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3062 127),(R Z7051 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4344 u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u88 Z1159 88),(R Z5479 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2343,(R Z6616 u46 46),Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R Z7251 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4584,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1482,Z5752,Z1482,Z1482⟩,⟨Z2658,(R Z6809 u68 68),Z2658,Z2658⟩,⟨Z3465,Z7596,Z3465,Z3465⟩⟩,⟨⟨Z618,(R Z4823 u90 90),Z618,Z618⟩,⟨Z1798,(R Z6092 u116 116),Z1798,Z1798⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6937,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3697,(R (R Z7837 u46 46) u116 116),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z752 79),Z5009,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2089,(R Z6264 u83 83),Z2089,Z2089⟩,⟨(R u108 (R u92 Z3113 92) 108),(R Z7104 u116 116),(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4030,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R Z5088 u90 90),Z811,Z811⟩,⟨Z2156,(R Z6406 u30 30),Z2156,Z2156⟩,⟨Z3188,Z7151,Z3188,Z3188⟩⟩,⟨⟨(R Z294 u86 86),(R Z4410 u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1254,(R (R Z5544 u90 90) u106 106),Z1254,Z1254⟩,⟨(R u49 Z2515 49),(R Z6708 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),(R Z7292 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z475,(R Z4662 u106 106),Z475,Z475⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5855,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),(R Z6854 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3559,(R (R Z7701 u30 30) u46 46),Z3559,Z3559⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z4868 u102 102),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨Z1874,Z6148,Z1874,Z1874⟩,⟨Z2981,Z7003,Z2981,Z2981⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4111,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),Z5145,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2235,(R Z6510 u30 30),Z2235,Z2235⟩,⟨Z3219,(R (R (R Z7185 u82 82) u83 83) u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z334 79),(R Z4486 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,Z5614,Z1341,Z1341⟩,⟨(R u113 Z2540 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,(R Z7412 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z513 15),(R Z4737 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5988 u30 30) u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6891,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3613,(R Z7737 u46 46),Z3613,Z3613⟩⟩,⟨⟨Z715,(R Z4914 u106 106),Z715,Z715⟩,⟨Z1934,(R Z6184 u82 82),Z1934,Z1934⟩,⟨(R u63 Z3019 63),(R Z7035 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3799⟩⟩,⟨⟨⟨Z159,Z4180,Z159,Z159⟩,⟨(R u22 Z1082 22),(R Z5429 u90 90),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6560 u116 116),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u63 Z3240 63),(R Z7225 u82 82),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4527 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u92 Z1439 92),(R Z5723 u102 102),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2594,(R (R Z6756 u68 68) u82 82),Z2594,Z2594⟩,⟨Z3420,(R Z7484 u46 46),Z3420,Z3420⟩⟩,⟨⟨Z567,Z4760,Z567,Z567⟩,⟨(R Z1761 u102 102),(R Z6040 u83 83),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 Z2852 127),(R Z6915 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3649,(R Z7792 u46 46),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z738 15),Z4980,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u104 Z2062 104),(R Z6226 u82 82),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3073,(R Z7062 u83 83),Z3073,Z3073⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4360,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5514 u90 90) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2384,Z6628,Z2384,Z2384⟩,⟨(R u127 Z3261 127),(R Z7256 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4596 u102 102) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1493,(R Z5760 u102 102),Z1493,Z1493⟩,⟨(R Z2671 u20 20),(R (R Z6815 u68 68) u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3493,(R Z7602 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z631 15),(R Z4829 u102 102),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1812,(R Z6102 u82 82),Z1812,Z1812⟩,⟨(R u49 Z2930 49),Z6961,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3704,(R Z7841 u116 116),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5022 u102 102) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2099,(R (R Z6280 u46 46) u83 83),Z2099,Z2099⟩,⟨(R u63 Z3128 63),(R Z7120 u30 30),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z764 15),Z5030,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2108,(R Z6292 u83 83),Z2108,Z2108⟩,⟨(R u127 Z3152 127),Z7128,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4374 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5529 u90 90),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6668,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7269 u82 82) u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4616 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1499,(R (R Z5797 u102 102) u106 106),Z1499,Z1499⟩,⟨(R u49 Z2706 49),(R (R Z6831 u30 30) u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3503,(R (R Z7627 u46 46) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z648 79),Z4848,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1818,Z6112,Z1818,Z1818⟩,⟨(R u113 Z2947 113),(R Z6982 u30 30),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3718,(R Z7852 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4044,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5100,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨Z3208,(R Z7168 u46 46),Z3208,Z3208⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4440,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1282 u90 90),(R (R Z5557 u90 90) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2526 113),(R (R Z6715 u68 68) u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3319,(R (R Z7351 u30 30) u83 83),Z3319,Z3319⟩⟩,⟨⟨Z481,Z4684,Z481,Z481⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5942 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2761,(R Z6873 u68 68),Z2761,Z2761⟩,⟨Z3572,(R Z7711 u30 30),Z3572,Z3572⟩⟩,⟨⟨Z704,(R Z4886 u106 106),Z704,Z704⟩,⟨Z1887,Z6161,Z1887,Z1887⟩,⟨Z2990,Z7010,Z2990,Z2990⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4140,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1037,(R Z5162 u102 102),Z1037,Z1037⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),(R Z6526 u30 30),(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨Z3224,(R Z7192 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z344 79),Z4508,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 Z1370 92),(R Z5663 u102 102),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u49 Z2545 49),(R Z6742 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3375,(R (R Z7440 u30 30) u46 46),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z525 15),(R Z4744 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6008 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2811 63),Z6899,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3619,Z7747,Z3619,Z3619⟩⟩,⟨⟨Z720,Z4956,Z720,Z720⟩,⟨Z1977,(R Z6198 u82 82),Z1977,Z1977⟩,⟨(R u127 Z3045 127),(R (R Z7042 u30 30) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3827⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4320,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5455 u102 102),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2329,(R Z6586 u46 46),Z2329,Z2329⟩,⟨(R u127 Z3250 127),(R (R Z7242 u30 30) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4542,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1469 u30 30),Z5731,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2608 49),(R (R Z6782 u30 30) u68 68),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3454,(R Z7580 u30 30),Z3454,Z3454⟩⟩,⟨⟨(R u92 Z594 92),(R Z4799 u90 90),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1774,Z6062,Z1774,Z1774⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6922 u83 83),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3668,Z7806,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z745 79),Z4989,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6244 u83 83),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7071 u30 30),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z5041 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z2131 u106 106),Z6326,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3163 127),Z7135,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z256,(R Z4380 u90 90),Z256,Z256⟩,⟨Z1235,(R Z5534 u90 90),Z1235,Z1235⟩,⟨(R u48 (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) 48),(R (R Z6692 u46 46) u116 116),(R u48 (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) 48),(R u48 (R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47) 48)⟩,⟨(R u63 Z3271 63),(R Z7281 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z463,Z4632,Z463,Z463⟩,⟨Z1542,(R Z5814 u102 102),Z1542,Z1542⟩,⟨(R u113 Z2731 113),(R (R Z6837 u30 30) u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3528,Z7632,Z3528,Z3528⟩⟩,⟨⟨(R u79 Z659 79),(R Z4852 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1834,(R Z6128 u30 30),Z1834,Z1834⟩,⟨(R u113 Z2956 113),(R Z6990 u30 30),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4063,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z888 u20 20),(R Z5112 u90 90),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u108 Z2217 108),(R Z6440 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3212,Z7172,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z308 15),Z4460,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,(R Z5575 u90 90),Z1287,Z1287⟩,⟨(R u113 Z2530 113),(R Z6722 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z7361 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z496,Z4708,Z496,Z496⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5960 u68 68),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u22 Z2769 22),(R (R Z6882 u68 68) u116 116),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3578,(R (R (R Z7727 u30 30) u46 46) u116 116),Z3578,Z3578⟩⟩,⟨⟨Z708,Z4902,Z708,Z708⟩,⟨(R Z1918 u102 102),Z6168,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z3012 u106 106),(R Z7023 u46 46),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4148,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,Z5190,Z1063,Z1063⟩,⟨(R (R u108 Z2293 108) u112 112),Z6536,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3228,(R Z7201 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z354,(R Z4517 u102 102),Z354,Z354⟩,⟨(R Z1393 u83 83),Z5714,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u49 Z2549 49),(R Z6747 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R Z7449 u46 46),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z550 79),Z4749,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1723,(R Z6024 u68 68),Z1723,Z1723⟩,⟨(R u127 Z2834 127),(R Z6904 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3635,(R Z7764 u46 46),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z726 15),Z4963,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2006 104),(R Z6210 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3056 127),(R Z7047 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4328,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),Z5463,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2340,Z6596,Z2340,Z2340⟩,⟨(R u127 Z3254 127),(R (R Z7247 u30 30) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4553 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1479,Z5740,Z1479,Z1479⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6791 u68 68),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3460,Z7588,Z3460,Z3460⟩⟩,⟨⟨(R u108 Z604 108),(R Z4815 u90 90),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1791,(R Z6086 u46 46),Z1791,Z1791⟩,⟨(R u104 Z2888 104),Z6933,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3682,(R Z7814 u46 46),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z749 79),(R Z5003 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2084,(R Z6256 u83 83),Z2084,Z2084⟩,⟨(R u108 (R u92 Z3107 92) 108),(R Z7096 u30 30),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4022 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z789 79),Z5050,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2144,(R Z6340 u116 116),Z2144,Z2144⟩,⟨Z3175,Z7144,Z3175,Z3175⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4396 u90 90) u106 106),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1245,(R Z5539 u90 90),Z1245,Z1245⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R Z6702 u116 116),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3291 127),(R (R Z7289 u46 46) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z471,Z4648,Z471,Z471⟩,⟨(R Z1550 u86 86),(R Z5838 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2739 113),(R (R Z6844 u46 46) u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3540,(R (R Z7694 u30 30) u116 116),Z3540,Z3540⟩⟩,⟨⟨Z682,Z4857,Z682,Z682⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6138,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2972,(R Z6998 u116 116),Z2972,Z2972⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4086 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),(R Z5139 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z2224 108),(R Z6494 u30 30),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3216,(R (R Z7178 u82 82) u83 83),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z318 15),(R Z4478 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1308,(R Z5591 u106 106),Z1308,Z1308⟩,⟨(R u113 Z2536 113),(R (R Z6728 u68 68) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,(R Z7387 u83 83),Z3328,Z3328⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4732,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R u92 Z1645 92),(R (R Z5968 u68 68) u83 83),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R Z2800 u102 102),Z6886,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3593,(R (R Z7731 u30 30) u116 116),Z3593,Z3593⟩⟩,⟨⟨Z712,Z4910,Z712,Z712⟩,⟨Z1923,(R Z6174 u82 82),Z1923,Z1923⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7032 u46 46),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z3774⟩⟩,⟨⟨⟨Z146,(R Z4164 u106 106),Z146,Z146⟩,⟨(R Z1072 u86 86),(R (R Z5422 u90 90) u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2313,(R Z6554 u46 46),Z2313,Z2313⟩,⟨(R u63 Z3234 63),(R Z7219 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4522,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5719 u102 102),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u113 Z2573 113),(R (R (R Z6753 u30 30) u68 68) u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3413,Z7459,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z557 79),Z4756,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1754,Z6032,Z1754,Z1754⟩,⟨(R u127 Z2847 127),(R Z6909 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3642,Z7768,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4972 u90 90) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2013 104),(R (R Z6222 u82 82) u116 116),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3063 127),(R Z7052 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4348,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1171,(R Z5492 u106 106),Z1171,Z1171⟩,⟨Z2344,(R Z6620 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3258 127),(R (R Z7253 u46 46) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4588,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1490,(R (R Z5754 u102 102) u106 106),Z1490,Z1490⟩,⟨Z2664,(R Z6810 u68 68),Z2664,Z2664⟩,⟨Z3467,Z7597,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z621 15),(R Z4824 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1799,Z6094,Z1799,Z1799⟩,⟨Z2912,(R Z6943 u116 116),Z2912,Z2912⟩,⟨Z3699,(R Z7838 u46 46),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z754 79),Z5010,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2090,(R Z6270 u83 83),Z2090,Z2090⟩,⟨(R u108 (R u92 Z3116 92) 108),Z7105,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4032,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5091,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6408 u30 30),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R Z3198 u46 46),(R Z7159 u46 46),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4412 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1259,(R Z5548 u90 90),Z1259,Z1259⟩,⟨(R u49 Z2516 49),Z6710,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3297 127),(R (R Z7296 u30 30) u83 83),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z476,(R Z4664 u106 106),Z476,Z476⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5872,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,(R Z6855 u68 68),Z2750,Z2750⟩,⟨Z3560,(R (R Z7702 u30 30) u116 116),Z3560,Z3560⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R (R Z4869 u102 102) u106 106),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨Z1879,(R Z6154 u46 46),Z1879,Z1879⟩,⟨Z2984,(R Z7005 u46 46),Z2984,Z2984⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4112,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,Z5146,Z1023,Z1023⟩,⟨Z2241,(R Z6512 u30 30),Z2241,Z2241⟩,⟨Z3220,(R (R Z7186 u82 82) u83 83),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z335 79),(R Z4488 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1356,(R Z5622 u102 102),Z1356,Z1356⟩,⟨Z2541,(R Z6735 u68 68),Z2541,Z2541⟩,⟨Z3352,(R Z7419 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z517 15),Z4738,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5990 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6892,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3614,Z7739,Z3614,Z3614⟩⟩,⟨⟨Z716,Z4918,Z716,Z716⟩,⟨Z1943,(R (R Z6190 u30 30) u82 82),Z1943,Z1943⟩,⟨(R u63 Z3024 63),Z7036,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3800⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4184,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u22 Z1083 22),(R Z5430 u90 90),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6562,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u63 Z3241 63),(R Z7226 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4528 u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5724 u102 102),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u49 Z2595 49),(R (R (R Z6760 u46 46) u68 68) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3434,(R Z7485 u46 46),Z3434,Z3434⟩⟩,⟨⟨Z576,(R Z4761 u106 106),Z576,Z576⟩,⟨(R Z1762 u106 106),Z6042,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2855,(R Z6916 u82 82),Z2855,Z2855⟩,⟨Z3651,(R Z7793 u46 46),Z3651,Z3651⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4981,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 Z2063 104),(R Z6228 u82 82),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3082,(R (R Z7064 u46 46) u83 83),Z3082,Z3082⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4362,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5518 u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6660 u46 46),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3263 127),(R (R Z7261 u46 46) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4600 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1494,Z5786,Z1494,Z1494⟩,⟨(R Z2672 u20 20),(R Z6816 u68 68),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3495,Z7604,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z634 15),Z4838,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1813,(R Z6104 u82 82),Z1813,Z1813⟩,⟨(R u49 Z2932 49),(R Z6967 u46 46),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3706,Z7842,Z3706,Z3706⟩⟩,⟨⟨(R u15 Z760 15),(R Z5024 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2102,(R (R Z6282 u83 83) u116 116),Z2102,Z2102⟩,⟨(R u63 Z3136 63),(R (R Z7124 u30 30) u46 46),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4000,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z5035,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2109,Z6298,Z2109,Z2109⟩,⟨(R u127 Z3153 127),Z7129,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4377 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5530 u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6670,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7270 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z455,(R Z4620 u102 102),Z455,Z455⟩,⟨Z1529,(R (R Z5799 u102 102) u106 106),Z1529,Z1529⟩,⟨(R u49 Z2707 49),(R (R Z6833 u30 30) u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,(R Z7629 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z656 79),Z4849,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1821,Z6118,Z1821,Z1821⟩,⟨(R u113 Z2952 113),(R Z6986 u30 30),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4046,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5101,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6434 u46 46),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3209,(R Z7169 u46 46),Z3209,Z3209⟩⟩,⟨⟨Z300,Z4450,Z300,Z300⟩,⟨(R Z1283 u90 90),(R (R Z5558 u90 90) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2527 113),(R Z6716 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R (R Z7352 u30 30) u83 83),Z3320,Z3320⟩⟩,⟨⟨Z483,Z4692,Z483,Z483⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5954 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u22 Z2762 22),(R (R Z6879 u46 46) u68 68),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3574,(R (R Z7720 u30 30) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z705,(R Z4888 u106 106),Z705,Z705⟩,⟨Z1894,Z6162,Z1894,Z1894⟩,⟨Z2991,(R Z7012 u46 46),Z2991,Z2991⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4142,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,(R Z5165 u106 106),Z1038,Z1038⟩,⟨(R (R u108 (R Z2290 u106 106) 108) u112 112),(R Z6528 u30 30),(R (R u108 (R Z2290 u106 106) 108) u112 112),(R (R u108 (R Z2290 u106 106) 108) u112 112)⟩,⟨Z3225,(R Z7193 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z346 79),Z4512,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 Z1371 92),Z5706,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u49 Z2546 49),(R (R Z6744 u46 46) u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R (R Z7441 u30 30) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z531 15),Z4745,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6016 u46 46) u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),Z6900,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3620,(R Z7755 u46 46),Z3620,Z3620⟩⟩,⟨⟨Z721,(R Z4957 u102 102),Z721,Z721⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z6200 u82 82),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u127 Z3049 127),(R Z7043 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3829⟩⟩,⟨⟨⟨Z194,Z4322,Z194,Z194⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z5456,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2330,(R Z6588 u46 46),Z2330,Z2330⟩,⟨(R u127 Z3251 127),(R (R (R Z7244 u30 30) u46 46) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z406,Z4544,Z406,Z406⟩,⟨(R Z1470 u30 30),(R Z5732 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2610 49),(R Z6783 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,(R (R Z7584 u30 30) u46 46),Z3455,Z3455⟩⟩,⟨⟨(R u108 Z595 108),Z4802,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1783,Z6064,Z1783,Z1783⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6923 u83 83),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3670,Z7807,Z3670,Z3670⟩⟩,⟨⟨(R u79 Z746 79),Z4990,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z6250 u30 30) u83 83),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7078 u46 46),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4008,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),Z5044,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2133 u106 106),(R Z6334 u46 46),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3164 127),Z7136,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4386 u90 90) u102 102),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1236,(R (R Z5535 u90 90) u106 106),Z1236,Z1236⟩,⟨(R u48 (R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47) 48),(R Z6696 u46 46),(R u48 (R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47) 48),(R u48 (R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47) 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7282 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z465,Z4638,Z465,Z465⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5817 u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2732 113),(R (R Z6838 u30 30) u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3531,(R Z7688 u30 30),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z660 79),Z4853,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z1845 104),Z6130,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2958 113),(R Z6991 u30 30),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4064,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,(R Z5113 u90 90),Z934,Z934⟩,⟨(R u108 Z2218 108),Z6442,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3213,(R (R Z7173 u82 82) u83 83),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z309 15),Z4468,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1296,(R Z5584 u90 90),Z1296,Z1296⟩,⟨(R u113 Z2531 113),(R Z6723 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R (R Z7366 u46 46) u83 83),Z3325,Z3325⟩⟩,⟨⟨(R Z506 u90 90),Z4724,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R Z5962 u68 68) u82 82),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u22 Z2771 22),(R Z6883 u68 68),(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3579,(R (R Z7728 u30 30) u46 46),Z3579,Z3579⟩⟩,⟨⟨Z709,Z4903,Z709,Z709⟩,⟨(R Z1919 u102 102),(R (R Z6169 u82 82) u83 83),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z3013 u90 90),(R Z7024 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4154 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,Z5191,Z1064,Z1064⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u112 112),Z6538,(R (R u108 (R Z2294 u106 106) 108) u112 112),(R (R u108 (R Z2294 u106 106) 108) u112 112)⟩,⟨Z3229,(R (R Z7216 u30 30) u82 82),Z3229,Z3229⟩⟩,⟨⟨Z364,(R Z4518 u102 102),Z364,Z364⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5716,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u49 Z2550 49),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,(R Z7450 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z551 79),Z4750,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1735,(R Z6026 u68 68),Z1735,Z1735⟩,⟨(R u127 Z2837 127),(R (R Z6906 u30 30) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3637,(R Z7765 u46 46),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z727 15),Z4964,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2007 104),(R Z6212 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3057 127),(R (R Z7049 u46 46) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4336 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1154 u24 24),(R Z5464 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2341,Z6600,Z2341,Z2341⟩,⟨(R u127 Z3255 127),(R Z7248 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4561 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1480,Z5750,Z1480,Z1480⟩,⟨Z2652,(R (R Z6807 u30 30) u68 68),Z2652,Z2652⟩,⟨Z3463,(R Z7594 u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u108 (R u92 Z607 92) 108),(R (R Z4817 u90 90) u102 102),(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨Z1796,(R Z6088 u46 46),Z1796,Z1796⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6935 u30 30),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3684,(R Z7815 u116 116),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z750 79),(R Z5005 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2086,(R Z6258 u83 83),Z2086,Z2086⟩,⟨(R u108 Z3109 108),Z7097,(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4024 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z790 79),Z5054,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2145,Z6344,Z2145,Z2145⟩,⟨Z3177,Z7146,Z3177,Z3177⟩⟩,⟨⟨Z269,(R Z4402 u90 90),Z269,Z269⟩,⟨Z1247,(R Z5540 u90 90),Z1247,Z1247⟩,⟨(R u49 Z2509 49),(R Z6704 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z472,(R Z4654 u106 106),Z472,Z472⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5850 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2743 113),(R Z6846 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3542,(R Z7695 u30 30),Z3542,Z3542⟩⟩,⟨⟨(R Z693 u46 46),Z4858,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1871,Z6140,Z1871,Z1871⟩,⟨Z2977,Z6999,Z2977,Z2977⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4088 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z939 u20 20),(R Z5141 u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u108 Z2225 108),(R Z6496 u30 30),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3217,(R (R Z7179 u82 82) u83 83),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z320 15),(R Z4480 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5599 u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u113 Z2537 113),(R Z6729 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3335,(R (R Z7395 u83 83) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4733,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u92 (R u88 Z1649 88) 92),(R Z5970 u68 68),(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R Z2801 u86 86),Z6888,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3595,(R Z7732 u30 30),Z3595,Z3595⟩⟩,⟨⟨Z713,(R Z4912 u102 102),Z713,Z713⟩,⟨Z1930,(R Z6176 u82 82),Z1930,Z1930⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7033 u46 46),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z3793⟩⟩,⟨⟨⟨Z152,Z4168,Z152,Z152⟩,⟨(R Z1074 u86 86),(R (R Z5424 u90 90) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2314,(R Z6556 u46 46),Z2314,Z2314⟩,⟨(R u63 Z3237 63),(R (R Z7223 u46 46) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4524,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5720 u102 102),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u113 Z2575 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,Z7477,Z3417,Z3417⟩⟩,⟨⟨Z562,Z4757,Z562,Z562⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6034 u82 82),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u127 Z2849 127),(R (R Z6913 u46 46) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3644,(R Z7772 u46 46),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z735 15),(R Z4976 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2019,(R (R Z6224 u82 82) u116 116),Z2019,Z2019⟩,⟨Z3068,(R (R Z7057 u30 30) u83 83),Z3068,Z3068⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4350,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1181 u83 83),(R Z5510 u90 90),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2345,Z6622,Z2345,Z2345⟩,⟨(R u127 Z3259 127),(R (R Z7254 u82 82) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4592 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1491,(R Z5756 u102 102),Z1491,Z1491⟩,⟨Z2668,(R Z6812 u68 68),Z2668,Z2668⟩,⟨Z3488,Z7599,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z622 15),(R Z4825 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1808,Z6098,Z1808,Z1808⟩,⟨(R u49 Z2920 49),Z6945,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3701,(R Z7839 u46 46),Z3701,Z3701⟩⟩,⟨⟨(R u79 Z757 79),Z5011,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2093,(R Z6272 u83 83),Z2093,Z2093⟩,⟨Z3124,(R Z7118 u30 30),Z3124,Z3124⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5093 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2158 u44 44) u46 46),Z6410,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z7160 u116 116),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4420 u90 90),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1260,(R Z5550 u90 90),Z1260,Z1260⟩,⟨(R u49 Z2517 49),Z6712,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R Z3316 u112 112),(R Z7305 u83 83),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z477,(R Z4668 u106 106),Z477,Z477⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5882,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,(R Z6861 u68 68),Z2753,Z2753⟩,⟨Z3564,(R Z7703 u30 30),Z3564,Z3564⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z4870 u102 102),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨Z1880,(R Z6156 u46 46),Z1880,Z1880⟩,⟨Z2986,(R Z7006 u116 116),Z2986,Z2986⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4130,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u22 Z1025 22),Z5154,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u108 Z2276 108),(R (R Z6518 u30 30) u46 46),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3221,(R (R Z7187 u82 82) u83 83),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z340 79),Z4502,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1362 u28 28),(R Z5654 u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2542 49),(R (R Z6737 u30 30) u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3353,Z7422,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z518 15),Z4739,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5992 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6893,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3615,Z7740,Z3615,Z3615⟩⟩,⟨⟨Z717,(R Z4952 u90 90),Z717,Z717⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z6192 u30 30) u82 82),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u63 Z3025 63),(R (R Z7037 u82 82) u83 83),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3813⟩⟩,⟨⟨⟨Z163,Z4188,Z163,Z163⟩,⟨(R u22 Z1086 22),(R Z5434 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2326,Z6564,Z2326,Z2326⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7238 u30 30) u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4532,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u92 (R Z1443 u90 90) 92),Z5726,(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,⟨(R u49 Z2596 49),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3437,(R Z7486 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4765,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6050,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2859,(R Z6917 u83 83),Z2859,Z2859⟩,⟨Z3661,(R Z7794 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z742 79),Z4985,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2066 104),(R Z6232 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z3092 u44 44),(R Z7066 u83 83),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4364,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1216 88),(R Z5521 u90 90),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6662 u116 116),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3264,(R (R Z7262 u82 82) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z447 65),(R Z4604 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1495,Z5787,Z1495,Z1495⟩,⟨(R Z2673 u20 20),(R Z6817 u68 68),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3496,Z7606,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z645 79),(R Z4842 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1814,(R Z6106 u83 83),Z1814,Z1814⟩,⟨(R u113 Z2940 113),(R Z6968 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3710,(R (R Z7849 u46 46) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u15 Z761 15),(R Z5026 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2104,(R (R Z6284 u83 83) u116 116),Z2104,Z2104⟩,⟨(R u63 Z3137 63),(R (R Z7125 u30 30) u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z3978⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24986 ok24986)
