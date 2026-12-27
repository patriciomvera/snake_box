import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s14662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 909828284765110284) (lf 57349) (lf 57349)) (lf 175930450837536) (lf 16712130803) (lf 1116976278525575192)) (node (node (lf 14161207443) (lf 134153036005412) (lf 14161207443) (lf 14161207443)) (lf 59929625468997) (lf 1958111) (lf 8043699249423435006004)) (node (node (lf 270363) (lf 107764756742212) (lf 270363) (lf 270363)) (lf 68725718605853) (lf 3522881) (lf 9150593979034708475980)) (node (lf 64324987412501) (lf 16712016103) (lf 89620398587928) (lf 7247855624))) (node (node (node (lf 1597579) (lf 753676) (lf 1597579) (lf 1597579)) (lf 15369609413) (lf 136905775456441) (lf 7896125283639350624284)) (node (node (lf 6641530511650192507012) (lf 16375513124) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1695949) (lf 17249018081) (lf 9298167918430513791028)) (node (node (lf 6509830169) (lf 108864805060676) (lf 6509830169) (lf 6509830169)) (lf 12987084341976450695200) (lf 3359055) (lf 9298167937122211463254)) (node (lf 1499191) (lf 7584194661) (lf 927825091356901400) (lf 107764756545544))) (node (node (node (lf 2617319431) (lf 846777894947979284) (lf 2617319431) (lf 2617319431)) (lf 57729259987013) (lf 16980599019) (lf 1134992876326748188)) (node (node (lf 1253401) (lf 1044928579286925354) (lf 1253401) (lf 1253401)) (lf 16443400389) (lf 3277077) (lf 8265060181606887161914)) (node (node (lf 1908921) (lf 1098989367538319434) (lf 1908921) (lf 1908921)) (lf 1990819) (lf 3490145) (lf 1826828)) (node (lf 66524279119897) (lf 1657395039200706664) (lf 7600878297068635340824) (lf 134148203970568))) (node (node (node (lf 13624369291) (lf 891806189405683748) (lf 13624369291) (lf 13624369291)) (lf 120410416455883) (lf 139105000128700) (lf 1135026961187029038)) (node (node (lf 12550643867) (lf 97863783383090) (lf 12550643867) (lf 12550643867)) (lf 1108007568553853078) (lf 3359023) (lf 1135017065582559304)) (node (lf 1360147563759845390) (lf 1892455) (lf 3178869) (lf 111057922941002)) (node (lf 102816351084699) (lf 13724936101522781798452) (lf 8265060162915189489688) (lf 7248052236)))) (node (node (node (node (lf 155659) (lf 1540108) (lf 155659) (lf 155659)) (lf 581699) (lf 16577880279) (lf 1008892084880785436)) (node (node (lf 1220629) (lf 1044942872669356068) (lf 1220629) (lf 1220629)) (lf 12249124504285601153036) (lf 8658067577) (lf 9298077846437966217268)) (node (node (lf 221199) (lf 108864268369990) (lf 221199) (lf 221199)) (lf 68725718491165) (lf 3260741) (lf 9298276018015710412876)) (node (lf 64324987297813) (lf 15638241481) (lf 123156241842222) (lf 93461307228168))) (node (node (node (lf 872488965) (lf 127550328897548) (lf 872488965) (lf 872488965)) (lf 47834058006599) (lf 1153058410315284712) (lf 9150503880653881835548)) (node (node (lf 3691175955) (lf 1099005860212703268) (lf 3691175955) (lf 3691175955)) (lf 1679561) (lf 3293443) (lf 8265042165009354391606)) (node (node (lf 417827) (lf 13154222148) (lf 417827) (lf 417827)) (lf 876647) (lf 3277139) (lf 9298167939321234718810)) (node (lf 135802102669463) (lf 8389501005) (lf 1134990677302951960) (lf 127555966140424))) (node (node (node (lf 11208417415) (lf 1098981673104474132) (lf 11208417415) (lf 11208417415)) (lf 1477237857281687620) (lf 16846250203) (lf 1135006070465789998)) (node (node (lf 10330428900450345598996) (lf 12617924658) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16376283332) (lf 3490077) (lf 8265060189303468556360)) (node (node (lf 129205167022219) (lf 16375513180) (lf 129205167022219) (lf 129205167022219)) (lf 7047258181) (lf 3260771) (lf 81371108990996)) (node (lf 16711622839) (lf 7718199347) (lf 9297978751853001097240) (lf 9932275724))) (node (node (node (lf 1946263557) (lf 103366038798372) (lf 1946263557) (lf 1946263557)) (lf 8634058124478226456770) (lf 1007735) (lf 7379517383576880857140)) (node (node (lf 12550627467) (lf 1098981675520393272) (lf 12550627467) (lf 12550627467)) (lf 104576584825608357357961242) (lf 3162419) (lf 927853680941187148)) (node (lf 102816619602099) (lf 16040927463) (lf 3252619) (lf 15570108511)) (node (lf 103916399665309) (lf 16980549875) (lf 8265069170114444247064) (lf 91266713174028)))) (node (node (node (node (lf 1138821) (lf 107758314094604) (lf 1138821) (lf 1138821)) (lf 1630403) (lf 16577650871) (lf 8264952078723155656732)) (node (node (lf 10182836931262867980292) (lf 108857825738788) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1695823) (lf 8658034801) (lf 8265105214304626065460)) (node (node (lf 1269911) (lf 1540188) (lf 1269911) (lf 1269911)) (lf 778331) (lf 3342663) (lf 9298140911126400680014)) (node (lf 103915996995733) (lf 7315742795) (lf 702645107840745496) (lf 6174310408))) (node (node (node (lf 1409392645) (lf 134148204101644) (lf 1409392645) (lf 1409392645)) (lf 98531217821732469624815622) (lf 1153058410315186360) (lf 8043744272225569259548)) (node (node (lf 12282175639) (lf 108862791794726) (lf 12282175639) (lf 12282175639)) (lf 12470512453668972421186) (lf 3227913) (lf 8265069186607118663734)) (node (node (lf 10773348927598900822020) (lf 13288308806) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 1990885) (lf 3490139) (lf 1135043453861691504)) (node (lf 9076653868811560468630) (lf 7449731119) (lf 7600869289869380583448) (lf 107759387836424))) (node (node (node (lf 1188963496369373188) (lf 134150351650836) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 15638012101) (lf 68727329366109) (lf 963882476215304238)) (node (node (lf 12349284502) (lf 891810588928819250) (lf 12349284502) (lf 12349284502)) (lf 1761367) (lf 3195173) (lf 8265069196502723313736)) (node (node (lf 1053944578863022218) (lf 127550597431388) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 7315693605) (lf 3285391) (lf 1564708)) (node (lf 1116994424628740248) (lf 16443662515) (lf 7600959361861928157208) (lf 12616761356))) (node (node (node (lf 3422724115) (lf 882806686598234148) (lf 3422724115) (lf 3422724115)) (lf 8634058124478159274122) (lf 2105595) (lf 9150404814656219037748)) (node (node (lf 51129505521677) (lf 891813888537444408) (lf 51129505521677) (lf 51129505521677)) (lf 1126021967331868826) (lf 3391803) (lf 963882477960216652)) (node (lf 8929043885775664726162) (lf 16040911047) (lf 3539321) (lf 16375513183)) (node (lf 103916332548252) (lf 16712114405) (lf 8265105198911463276568) (lf 11408850956)))) (node (node (node (node (lf 1204359) (lf 13556596748) (lf 1204359) (lf 1204359)) (lf 11953940559313576148996) (lf 13872528070710259515448) (lf 7600959364060951412764)) (node (node (lf 10268876933) (lf 14093533220) (lf 10268876933) (lf 10268876933)) (lf 16040714443) (lf 1056881) (lf 9150566944242804670516)) (node (node (lf 2214830105) (lf 127555966140508) (lf 2214830105) (lf 2214830105)) (lf 1827035) (lf 3244363) (lf 1135020364117442638)) (node (lf 134702859493557) (lf 16846250155) (lf 8264843990133075312664) (lf 97862709297160))) (node (node (node (lf 4630814725) (lf 1044916484390027284) (lf 4630814725) (lf 4630814725)) (lf 8486430125394151096454) (lf 8389615707) (lf 9298140883638609985564)) (node (node (lf 12282159239) (lf 12617859114) (lf 12282159239) (lf 12282159239)) (lf 14698602707) (lf 3195149) (lf 9150593966940080570422)) (node (node (lf 15503646887) (lf 108858899660870) (lf 15503646887) (lf 15503646887)) (lf 1892515) (lf 3318163) (lf 778248)) (node (lf 8120639543) (lf 70926084186217) (lf 9297969744653746339864) (lf 15570108424))) (node (node (node (lf 1188989885655097348) (lf 11140382756) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 99739700883462732043010058) (lf 141304224719037) (lf 1008919572671741998)) (node (node (lf 6107144219) (lf 127555295051826) (lf 6107144219) (lf 6107144219)) (lf 135804116066455) (lf 3162407) (lf 1008916275210747976)) (node (lf 7315218445) (lf 16443580645) (lf 3457393) (lf 107759388057668)) (node (lf 103916399648923) (lf 2007157) (lf 9298059816646293913624) (lf 115454224138252))) (node (node (node (lf 10403094675) (lf 107764756545572) (lf 10403094675) (lf 10403094675)) (lf 42336231399437) (lf 2056439) (lf 8265042163909842763828)) (node (node (lf 103914386186389) (lf 134152767569976) (lf 103914386186389) (lf 103914386186389)) (lf 68725987057755) (lf 3408193) (lf 981896876469731404)) (node (lf 31339638579237) (lf 66528037642313) (lf 3416479) (lf 93461307031560)) (node (lf 138551150149788) (lf 9298276040563618513076) (lf 981868289167409176) (lf 97863783038988))))) (node (node (node (node (node (lf 90117) (lf 12348489740) (lf 90117) (lf 90117)) (lf 21475885088) (lf 16712130791) (lf 1134990677303492632)) (node (node (lf 12013756563) (lf 909834881834975268) (lf 12013756563) (lf 12013756563)) (lf 51132458639373) (lf 1958079) (lf 8265060178308352278580)) (node (node (lf 270351) (lf 1044942878306795588) (lf 270351) (lf 270351)) (lf 68725987057741) (lf 3547567) (lf 9298167931624653324364)) (node (lf 31339638464533) (lf 15638257865) (lf 1008895936929988632) (lf 81366276538376))) (node (node (node (lf 1335443) (lf 15570108428) (lf 1335443) (lf 1335443)) (lf 13758931077) (lf 141303956283625) (lf 8043699236229295472668)) (node (node (lf 1237015) (lf 127550328897572) (lf 1237015) (lf 1237015)) (lf 15101190345) (lf 141304157634784) (lf 1116991671688364084)) (node (node (lf 794657) (lf 909834883042984004) (lf 794657) (lf 794657)) (lf 1585337444088922144) (lf 3440975) (lf 1135024762163953750)) (node (lf 11437512781245968695318) (lf 68727060930637) (lf 963853888912736280) (lf 108864268189704))) (node (node (node (lf 4764803079) (lf 12617678868) (lf 4764803079) (lf 4764803079)) (lf 40136939708425) (lf 16980599003) (lf 900818886352863278)) (node (node (lf 31337759301641) (lf 846777896961245234) (lf 31337759301641) (lf 31337759301641)) (lf 14161584277) (lf 3293461) (lf 1008908578629353530)) (node (node (lf 15570763942) (lf 14093746258) (lf 15570763942) (lf 15570763942)) (lf 8929278100447367282850) (lf 3514795) (lf 81370236092436)) (node (lf 8120639513) (lf 1990771) (lf 8264961083723387158552) (lf 134148204101640))) (node (node (node (lf 13624500363) (lf 11408850980) (lf 13624500363) (lf 13624500363)) (lf 120410282221707) (lf 140754468896956) (lf 123152819290158)) (node (node (lf 14698127515) (lf 12617973816) (lf 14698127515) (lf 14698127515)) (lf 9076798001593970114710) (lf 3408175) (lf 7896134317226884448332)) (node (lf 30240126951443) (lf 7047274567) (lf 3277173) (lf 14093639762)) (node (lf 9224227824150620029082) (lf 13724936103172250566708) (lf 918817894384107544) (lf 134148203511820)))) (node (node (node (node (lf 286739) (lf 12617351180) (lf 286739) (lf 286739)) (lf 614467) (lf 16577880247) (lf 6715425576528734748700)) (node (node (lf 29139004497941) (lf 107759387836452) (lf 29139004497941) (lf 29139004497941)) (lf 12249124504285601103884) (lf 8658067569) (lf 8265069185507607035956)) (node (node (lf 188431) (lf 1044943977818423366) (lf 188431) (lf 188431)) (lf 12839492374438441861196) (lf 3342661) (lf 8043744299713359953998)) (node (lf 103916265447603) (lf 16712016073) (lf 1008918473160097827) (lf 101158828146696))) (node (node (node (lf 1409359877) (lf 7248510988) (lf 1409359877) (lf 1409359877)) (lf 98531217821735768226848834) (lf 9445854497302812360888) (lf 9298077833243826683932)) (node (node (lf 5838921751) (lf 134148204101668) (lf 5838921751) (lf 5838921751)) (lf 1843405) (lf 3318163) (lf 9150485880549023481910)) (node (node (lf 1368227) (lf 107759388033092) (lf 1368227) (lf 1368227)) (lf 106994141370981130044981282) (lf 3293523) (lf 1117015860944175200)) (node (lf 9076653869361651925158) (lf 1957999) (lf 6715425574329711493144) (lf 12617351176))) (node (node (node (lf 13355901063) (lf 891794097328144404) (lf 13355901063) (lf 13355901063)) (lf 13490512069) (lf 16846250171) (lf 1116992771199516718)) (node (node (lf 10330428900450345598984) (lf 103366039142450) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 14094467220) (lf 3359007) (lf 918844282663174216)) (node (node (lf 102266058326154) (lf 15570141288) (lf 102266058326154) (lf 102266058326154)) (lf 7047258149) (lf 3309923) (lf 93464864047140)) (node (lf 12416622745) (lf 16577896691) (lf 8264979098121896673304) (lf 81371108376588))) (node (node (node (lf 5167620109) (lf 11945787428) (lf 5167620109) (lf 5167620109)) (lf 8043708269824413548682) (lf 1007727) (lf 7527091336166825705524)) (node (node (lf 14698111115) (lf 7453367412465659838520) (lf 14698111115) (lf 14698111115)) (lf 104576584825608357357895706) (lf 3309875) (lf 9150512914241415659596)) (node (lf 133603213615283) (lf 16577798375) (lf 3424633) (lf 1564780)) (node (lf 139100906021045) (lf 139104933028069) (lf 927825093638864920) (lf 828755793682972684)))) (node (node (node (node (lf 1204357) (lf 107759387836428) (lf 1204357) (lf 1204357)) (lf 1663171) (lf 2039929) (lf 9150395794262824747036)) (node (node (lf 10268876947) (lf 108858899480612) (lf 10268876947) (lf 10268876947)) (lf 12322920488879339945998) (lf 8658034785) (lf 963869283820683316)) (node (node (lf 1564827) (lf 15570796648) (lf 1564827) (lf 1564827)) (lf 778327) (lf 3375433) (lf 1008919573745631310)) (node (lf 134702859460787) (lf 16040943819) (lf 6641530511643681980440) (lf 7248052232))) (node (node (node (lf 2483134469) (lf 765693303332306964) (lf 2483134469) (lf 2483134469)) (lf 127008023109831) (lf 1153058410180968632) (lf 8265105201110486532124)) (node (node (lf 14429659287) (lf 891803992932794406) (lf 14429659287) (lf 14429659287)) (lf 12470404365078690807826) (lf 3260681) (lf 9150512902146787754038)) (node (node (lf 1368103) (lf 127556637229126) (lf 1368103) (lf 1368103)) (lf 1876131) (lf 3178845) (lf 81370235961352)) (node (lf 1515577) (lf 16040943823) (lf 8264952076524132401176) (lf 13288128520))) (node (node (node (lf 1188989884648439812) (lf 81371108966420) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 127556839325892) (lf 14020102025499227619436) (lf 1008918473160097838)) (node (node (lf 12349284500) (lf 909824988512075826) (lf 12349284500) (lf 12349284500)) (lf 12618104422856248672278) (lf 3260709) (lf 8043744296414825070664)) (node (node (lf 1053944578863022218) (lf 1099005860212703324) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 7852564549) (lf 3375473) (lf 1826852)) (node (lf 1531963) (lf 16577880243) (lf 8265042148516679974936) (lf 107756703219724))) (node (node (node (lf 5570207763) (lf 891813885987192868) (lf 5570207763) (lf 5570207763)) (lf 1679437) (lf 2105591) (lf 7527172400960118521908)) (node (node (lf 51129237020685) (lf 909828287046959160) (lf 51129237020685) (lf 51129237020685)) (lf 1126021967331803290) (lf 3473723) (lf 9150548943038434689100)) (node (lf 8929061900174174208146) (lf 16577781959) (lf 3187075) (lf 7248535644)) (node (lf 138551150198964) (lf 16712114357) (lf 963853890657894424) (lf 1044928579017981964)))) (node (node (node (node (lf 1335431) (lf 111056849027084) (lf 1335431) (lf 1335431)) (lf 11953940561512599404548) (lf 13872528070710259417144) (lf 7896107269240841109532)) (node (node (lf 12147957909) (lf 753700) (lf 12147957909) (lf 12147957909)) (lf 16040714439) (lf 1056865) (lf 9298140896832749518900)) (node (node (lf 270365) (lf 12617351260) (lf 270365) (lf 270365)) (lf 1827031) (lf 3260747) (lf 8265123247394833252438)) (node (lf 134702859460757) (lf 15772246187) (lf 9150287705672744402968) (lf 97863783038984))) (node (node (node (lf 13221666949) (lf 81371108507668) (lf 13221666949) (lf 13221666949)) (lf 8486466154191170060422) (lf 8389615675) (lf 1008892085954936860)) (node (node (lf 14429642887) (lf 882798992701292586) (lf 14429642887) (lf 14429642887)) (lf 14430134419) (lf 3244301) (lf 9298167919530025418806)) (node (node (lf 1035927981061849222) (lf 1098987168514932806) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1990891) (lf 3408225) (lf 127550328922120)) (node (lf 66524279136281) (lf 1657386792662171752) (lf 6863008534118911098904) (lf 884744))) (node (node (node (lf 1138699) (lf 91266713174052) (lf 1138699) (lf 1138699)) (lf 99740291179273090748661770) (lf 140754468946164) (lf 1135020364117164078)) (node (node (lf 6107389979) (lf 11946262578) (lf 6107389979) (lf 6107389979)) (lf 1108007568553951430) (lf 3211559) (lf 9150593976835685220424)) (node (lf 7315169293) (lf 15638241477) (lf 3482023) (lf 13288333382)) (node (lf 103916399583387) (lf 68727597867061) (lf 7600977376260437671960) (lf 294924))) (node (node (node (lf 12013707411) (lf 1540132) (lf 12013707411) (lf 12013707411)) (lf 59929625469003) (lf 2056431) (lf 900818889037381684)) (node (node (lf 10537353364) (lf 891820490975920196) (lf 10537353364) (lf 10537353364)) (lf 53332555816989) (lf 3440961) (lf 9150566957436944203852)) (node (lf 64325255864371) (lf 13282196226605860044900) (lf 3359103) (lf 101158827950088)) (node (lf 1564859) (lf 8121147479) (lf 1008889886931681304) (lf 103366441500684))))) (node (node (node (node (node (lf 155653) (lf 1044936275599491084) (lf 155653) (lf 155653)) (lf 175930450837536) (lf 16712130775) (lf 9298275989428408090648)) (node (node (lf 14161240211) (lf 13153894436) (lf 14161240211) (lf 14161240211)) (lf 59928551661581) (lf 9445859000902036996286) (lf 918833287546896436)) (node (node (lf 778273) (lf 107764756873284) (lf 778273) (lf 778273)) (lf 53332555702301) (lf 3178821) (lf 1117004865827897420)) (node (lf 64325255864357) (lf 136904835899593) (lf 89620667023388) (lf 81371108376584))) (node (node (node (lf 7158066364012550996100) (lf 884748) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8412634141899923931268) (lf 141303956283577) (lf 8265060165114212745244)) (node (node (lf 3691192343) (lf 7248511012) (lf 3691192343) (lf 3691192343)) (lf 1695945) (lf 3219847) (lf 1135006070466281524)) (node (node (lf 303139) (lf 909834884116725828) (lf 303139) (lf 303139)) (lf 17181712606) (lf 3490127) (lf 1008926170815397978)) (node (lf 11437512781245968597014) (lf 8389533805) (lf 1008889885857529880) (lf 1540104))) (node (node (node (lf 2617368583) (lf 103364025876500) (lf 2617368583) (lf 2617368583)) (lf 57729259986953) (lf 16980598971) (lf 1008905279020367918)) (node (node (lf 31337759285257) (lf 101167015591986) (lf 31337759285257) (lf 31337759285257)) (lf 16443400341) (lf 3424537) (lf 9150593969139103825978)) (node (node (lf 1400875) (lf 15570108508) (lf 1400875) (lf 1400875)) (lf 7315726437) (lf 3539297) (lf 909808494965243924)) (node (lf 12416639157) (lf 7852679251) (lf 819738702581776408) (lf 81366276538380))) (node (node (node (lf 111062084173963) (lf 1044928579017981988) (lf 111062084173963) (lf 111062084173963)) (lf 129207314800843) (lf 1056879) (lf 1117015860944044078)) (node (node (lf 12550627475) (lf 103366441795640) (lf 12550627475) (lf 12550627475)) (lf 51133398278219) (lf 3457327) (lf 8043708269816829296716)) (node (lf 63225610018867) (lf 7047274535) (lf 3309941) (lf 115455097012306)) (node (lf 9224227824150619963546) (lf 139104933028083) (lf 9150503878454858579992) (lf 765703198936973324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 909834881834975244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 680003) (lf 16577781975) (lf 7527082315773431414812)) (node (node (lf 10182728842672787832836) (lf 1098986069003108388) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 13758980293) (lf 8658067553) (lf 927840486801653812)) (node (node (lf 778263) (lf 111063291625546) (lf 778263) (lf 778263)) (lf 12839366271999406604316) (lf 3260743) (lf 8265105228598277226574)) (node (lf 101716973740181) (lf 1117020816129425608) (lf 1008918477656555596) (lf 107756703219720))) (node (node (node (lf 2483101701) (lf 134148203970572) (lf 2483101701) (lf 2483101701)) (lf 98530627489893313900199942) (lf 1153058410315284664) (lf 7896134290838605381660)) (node (node (lf 10268893331) (lf 765703203366191142) (lf 10268893331) (lf 10268893331)) (lf 1843401) (lf 3178761) (lf 8265060179407863906358)) (node (node (lf 1400995) (lf 1044942872938086468) (lf 1400995) (lf 1400995)) (lf 1892581) (lf 3424599) (lf 1135030259722092640)) (node (lf 9076653869361651925142) (lf 7584211023) (lf 7379508360984463310872) (lf 909834881834975240))) (node (node (node (lf 13356032135) (lf 127553281785876) (lf 13356032135) (lf 13356032135)) (lf 128106595147973) (lf 16846119099) (lf 918844280247222318)) (node (node (lf 101715094462613) (lf 1098981675117740082) (lf 101715094462613) (lf 101715094462613)) (lf 16376283284) (lf 3490079) (lf 9150503904843137646664)) (node (node (lf 128655344099490) (lf 134155988795496) (lf 128655344099490) (lf 128655344099490)) (lf 7852630117) (lf 3211625) (lf 107758515421220)) (node (lf 16711622837) (lf 16846332147) (lf 9150422813661565763608) (lf 91262015537164))) (node (node (node (lf 9887797112474035109892) (lf 1044932977064558628) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 8634004080183119200394) (lf 974959) (lf 8264961099116549947444)) (node (node (lf 14698373275) (lf 882806688208945208) (lf 14698373275) (lf 14698373275)) (lf 1126021967331868874) (lf 3424567) (lf 8043744298613848326220)) (node (lf 6863008549520194945170) (lf 15638257863) (lf 3449251) (lf 884831)) (node (lf 139100906021021) (lf 16980582645) (lf 9150512885654113337368) (lf 882798990016725004)))) (node (node (node (node (lf 1335429) (lf 13288128524) (lf 1335429) (lf 1335429)) (lf 1728707) (lf 66528306077753) (lf 9150404801462079504412)) (node (node (lf 10537312403) (lf 13556596772) (lf 10537312403) (lf 10537312403)) (lf 12322920488879339913230) (lf 1056889) (lf 9150548929844295155764)) (node (node (lf 1564823) (lf 1540204) (lf 1564823) (lf 1564823)) (lf 778319) (lf 3424585) (lf 9150593980134220103758)) (node (lf 134702322573461) (lf 16040943787) (lf 6715317487938654404632) (lf 93465736462344))) (node (node (node (lf 4630618117) (lf 103364025417748) (lf 4630618117) (lf 4630618117)) (lf 8486466157489772093634) (lf 2056315) (lf 8265123215508996046876)) (node (node (lf 12282159251) (lf 11140956198) (lf 12282159251) (lf 12282159251)) (lf 12470512451469747699730) (lf 3293449) (lf 8265123229802647207990)) (node (node (lf 10847144912192639614982) (lf 13288439878) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1925351) (lf 3244381) (lf 108858027065352)) (node (lf 3825655861) (lf 16040911055) (lf 810731503327019032) (lf 13556596744))) (node (node (node (lf 9740205143286557491204) (lf 1044916484659019796) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1663051) (lf 14020102025499227553884) (lf 112157702848558)) (node (node (lf 1946378251) (lf 115460666966066) (lf 1946378251) (lf 1946378251)) (lf 12618104422856248573974) (lf 3309861) (lf 8265105225299742343240)) (node (node (lf 2885984269) (lf 1099005860212736104) (lf 2885984269) (lf 2885984269)) (lf 7852564517) (lf 3408241) (lf 6376095780)) (node (lf 1414197357163397146) (lf 16846315699) (lf 900803495874592792) (lf 108856349065228))) (node (node (node (lf 5570453523) (lf 12348489764) (lf 5570453523) (lf 5570453523)) (lf 51132458688581) (lf 2105583) (lf 7600959377255090946100)) (node (node (lf 10477894764999764770828) (lf 12348784696) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 9224371956382669815962) (lf 3350935) (lf 9298122895628379537484)) (node (lf 8929061901273685835922) (lf 15503777959) (lf 3219847) (lf 81365202731016)) (node (lf 1135011022429913244) (lf 16980549861) (lf 9298122867041077215256) (lf 11945787404)))) (node (node (node (node (lf 1204363) (lf 111057922768908) (lf 1204363) (lf 1204363)) (lf 13758963909) (lf 136905775554793) (lf 8043681221830785957916)) (node (node (lf 10537312389) (lf 15570108452) (lf 10537312389) (lf 10537312389)) (lf 1071978770998051014) (lf 17249050873) (lf 1008905280094470196)) (node (node (lf 6509830173) (lf 134153036005468) (lf 6509830173) (lf 6509830173)) (lf 1827023) (lf 3293515) (lf 1008923971792142422)) (node (lf 1098979476296319124) (lf 1126030764498567338) (lf 819738698689396760) (lf 1098976173398310920))) (node (node (node (lf 13154549893) (lf 765693307761541140) (lf 13154549893) (lf 13154549893)) (lf 8486466157489704943750) (lf 8255135803) (lf 9150593952646429409308)) (node (node (lf 14429905047) (lf 891806191956049962) (lf 14429905047) (lf 14429905047)) (lf 16309248211) (lf 3260685) (lf 1116992771199991862)) (node (node (lf 1515687) (lf 13556875338) (lf 1515687) (lf 1515687)) (lf 1925315) (lf 3440993) (lf 1564684)) (node (lf 3825639449) (lf 1657395039200723052) (lf 7379517368183718068248) (lf 16375513096))) (node (node (node (lf 5033271307) (lf 828755793682972708) (lf 5033271307) (lf 5033271307)) (lf 99740291233316286277107722) (lf 1153060609606975676) (lf 1008923970718318638)) (node (node (lf 10537361555) (lf 134152364916786) (lf 10537361555) (lf 10537361555)) (lf 999917328870719638) (lf 3309863) (lf 9298167929425630068808)) (node (lf 164933992218636) (lf 16443547845) (lf 3506545) (lf 13556768842)) (node (lf 138001394393259) (lf 13724936103172250681444) (lf 7896125281440327368728) (lf 6174310412))) (node (node (node (lf 14161191059) (lf 12617220132) (lf 14161191059) (lf 14161191059)) (lf 51132458688525) (lf 2023663) (lf 9150485879449511854132)) (node (node (lf 12617752730) (lf 909834889485434948) (lf 12617752730) (lf 12617752730)) (lf 68725718605901) (lf 3473729) (lf 9298140910026889052236)) (node (lf 29140480991253) (lf 13282196222757368004680) (lf 3383707) (lf 107756703023112)) (node (lf 1564855) (lf 8121147447) (lf 9150593950447406153752) (lf 882806686598234124))))) (node (node (node (node (node (lf 286725) (lf 101162317971468) (lf 286725) (lf 286725)) (lf 565315) (lf 16712130743) (lf 927827290380156956)) (node (node (lf 14161436819) (lf 107758314094628) (lf 14161436819) (lf 14161436819)) (lf 59929625468941) (lf 2105473) (lf 9150503893848021368884)) (node (node (lf 221207) (lf 1098986073835339844) (lf 221207) (lf 221207)) (lf 68725987057693) (lf 3195205) (lf 1135019264605814860)) (node (lf 64325255864341) (lf 16712016101) (lf 112161125400622) (lf 1098959680723648520))) (node (node (node (lf 1089541) (lf 16375513100) (lf 1089541) (lf 1089541)) (lf 1630279) (lf 141303956185273) (lf 918820093407363100)) (node (node (lf 5838675991) (lf 127550597431332) (lf 5838675991) (lf 5838675991)) (lf 1843407) (lf 3285391) (lf 9150422830154240180278)) (node (node (lf 319523) (lf 127556503011396) (lf 319523) (lf 319523)) (lf 942181) (lf 3227987) (lf 9150593986731289870426)) (node (lf 101717107957911) (lf 7584194637) (lf 1116976278525034520) (lf 12617220104))) (node (node (node (lf 4765048839) (lf 103364026007572) (lf 4765048839) (lf 4765048839)) (lf 57729259970569) (lf 16846315739) (lf 98963563118638)) (node (node (lf 31338296188937) (lf 882808893003563058) (lf 31338296188937) (lf 31338296188937)) (lf 16443285653) (lf 3490073) (lf 7600977402648716738632)) (node (node (lf 3959808043) (lf 884828) (lf 3959808043) (lf 3959808043)) (lf 7852597349) (lf 3228003) (lf 9932890132)) (node (lf 12416639129) (lf 7852679219) (lf 9150404799263056248856) (lf 765693303332175884))) (node (node (node (lf 42333143932939) (lf 1098971775351734308) (lf 42333143932939) (lf 42333143932939)) (lf 120410416439435) (lf 1056863) (lf 1135030259721961518)) (node (node (lf 14698111123) (lf 103366441926712) (lf 14698111123) (lf 14698111123)) (lf 67626072694811) (lf 3506479) (lf 8265069198701746569292)) (node (lf 92487031319405306755432466) (lf 6912794663) (lf 3342709) (lf 778332)) (node (lf 9224227823600260169882) (lf 16712114419) (lf 9298077831044803428376) (lf 11140382732)))) (node (node (node (node (lf 1106053) (lf 13153894412) (lf 1106053) (lf 1106053)) (lf 1614019) (lf 16577781943) (lf 8043591149838238384156)) (node (node (lf 10182836929063844724740) (lf 13288128548) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 13758972100) (lf 1056893) (lf 9150512901047276126260)) (node (node (lf 10551960966120767406094) (lf 111063291756618) (lf 10551960966120767406094) (lf 10551960966120767406094)) (lf 794719) (lf 3293511) (lf 8265123242996786741326)) (node (lf 134702591025331) (lf 1925227) (lf 1008918473160097859) (lf 294920))) (node (node (node (lf 4630585349) (lf 127550597431308) (lf 4630585349) (lf 4630585349)) (lf 98531217785703672605851654) (lf 1121531563521933496) (lf 8265069172313467502620)) (node (node (lf 10268893319) (lf 103365233967142) (lf 10268893319) (lf 10268893319)) (lf 123159128408264) (lf 3211529) (lf 9150503894947532996662)) (node (node (lf 1466531) (lf 1098986069003436100) (lf 1466531) (lf 1466531)) (lf 1925349) (lf 3391835) (lf 9298276029010826690656)) (node (lf 9076653869361651826838) (lf 7584210991) (lf 7527082313574408159256) (lf 13153894408))) (node (node (node (lf 108862792450183) (lf 9932996628) (lf 108862792450183) (lf 108862792450183)) (lf 15638012103) (lf 2072701) (lf 1008916274136809518)) (node (node (lf 10268885140) (lf 108863597101106) (lf 10268885140) (lf 10268885140)) (lf 16376168596) (lf 3178789) (lf 9298077857433082495048)) (node (node (lf 128654337392778) (lf 16375513196) (lf 128654337392778) (lf 128654337392778)) (lf 7315693637) (lf 3309929) (lf 111057050353700)) (node (lf 16711622809) (lf 16443662547) (lf 7527172385566955733016) (lf 101158828146700))) (node (node (node (lf 5301985295) (lf 103366441500708) (lf 5301985295) (lf 5301985295)) (lf 8634058123378647646346) (lf 14093889000144529899614) (lf 819754095744565300)) (node (node (lf 1286173) (lf 882806689282687032) (lf 1286173) (lf 1286173)) (lf 999919527894007962) (lf 3359035) (lf 8265105227498765598796)) (node (lf 8929061901273753084066) (lf 15638257831) (lf 3506553) (lf 1826924)) (node (lf 139100905971869) (lf 139104933028021) (lf 9298086838244058185752) (lf 891806189405683724)))) (node (node (node (node (lf 1138823) (lf 108858899480588) (lf 1138823) (lf 1138823)) (lf 1613893) (lf 113643749955258445950943288) (lf 7527172387765978988572)) (node (node (lf 10537345173) (lf 111057922768932) (lf 10537345173) (lf 10537345173)) (lf 13893198023) (lf 8657969249) (lf 8265123228703135580212)) (node (node (lf 122058542629014) (lf 16376103028) (lf 122058542629014) (lf 122058542629014)) (lf 1843423) (lf 3162443) (lf 9298167932724164952142)) (node (lf 103916265447573) (lf 16846250187) (lf 7526974227183351070744) (lf 11945787400))) (node (node (node (lf 2483200005) (lf 9932406804) (lf 2483200005) (lf 2483200005)) (lf 7896134315035445444742) (lf 8389615723) (lf 981870488190664732)) (node (node (lf 14429642899) (lf 828755797172748330) (lf 14429642899) (lf 14429642899)) (lf 12470512453668770955282) (lf 3326217) (lf 1008906379606097974)) (node (node (lf 12282290311) (lf 134153707094086) (lf 12282290311) (lf 12282290311)) (lf 1990887) (lf 3277149) (lf 115455096930312)) (node (lf 3825655833) (lf 131407344877774) (lf 9150395792063801491480) (lf 753672))) (node (node (node (lf 1188989885655097350) (lf 765703198936973348) (lf 1188989885655097350) (lf 1188989885655097350)) (lf 50033081294923) (lf 139105067245757) (lf 1117004865827602478)) (node (node (lf 3959660571) (lf 11946131506) (lf 3959660571) (lf 3959660571)) (lf 118211661586583) (lf 3326245) (lf 8265123239698251857992)) (node (lf 7315218469) (lf 6778560549) (lf 3441009) (lf 93464864456746)) (node (lf 103916399648939) (lf 16309182643) (lf 9150485864056349065240) (lf 111055640756236))) (node (node (node (lf 10134659219) (lf 101162317971492) (lf 10134659219) (lf 10134659219)) (lf 59928551710789) (lf 2105535) (lf 8043681235024925491252)) (node (node (lf 10478164982626875817996) (lf 12348915768) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 53332555817037) (lf 3375425) (lf 8265123241897275113548)) (node (lf 1482805) (lf 1908841) (lf 3391869) (lf 2416017416)) (node (lf 138551150198940) (lf 16980549813) (lf 8265123213309972791320) (lf 97862709297164)))) (node (node (node (node (lf 1335435) (lf 14093533196) (lf 1335435) (lf 1335435)) (lf 13490495621) (lf 136905775554745) (lf 8265042150715703230492)) (node (node (lf 12147990677) (lf 884772) (lf 12147990677) (lf 12147990677)) (lf 15101190349) (lf 17249050849) (lf 9150593965840568942644)) (node (node (lf 270361) (lf 127555966173288) (lf 270361) (lf 270361)) (lf 1843297) (lf 3490125) (lf 9150593984532266614870)) (node (lf 1098981675520925844) (lf 7584194667) (lf 900803493190025240) (lf 101162317971464))) (node (node (node (lf 1105927) (lf 97866467393556) (lf 1105927) (lf 1105927)) (lf 1646665) (lf 16980599027) (lf 9298167905236374257692)) (node (node (lf 7896026202252887867526) (lf 11409391658) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8929206034056095482002) (lf 3293453) (lf 8265042167208377647162)) (node (node (lf 1908903) (lf 111057922916426) (lf 1908903) (lf 1908903)) (lf 1925283) (lf 3473761) (lf 778252)) (node (lf 8120639541) (lf 1657395039200723048) (lf 7527091320773662916632) (lf 7248510984))) (node (node (node (lf 11476885643) (lf 882798990016725028) (lf 11476885643) (lf 11476885643)) (lf 99740291233317385788735498) (lf 140754468946108) (lf 1135024762163740718)) (node (node (lf 10537361547) (lf 1044932977064902706) (lf 10537361547) (lf 10537361547)) (lf 1108007568553951382) (lf 3391789) (lf 1117002666804641864)) (node (lf 1360147563759878158) (lf 134155989721284) (lf 3539313) (lf 111057050501194)) (node (lf 138001394393243) (lf 13724936103172250681396) (lf 8043699234030272217112) (lf 127550328438796))) (node (node (node (lf 12013723795) (lf 12617351204) (lf 12013723795) (lf 12013723795)) (lf 59928551710733) (lf 2023615) (lf 9298059832039456702516)) (node (node (lf 12617752724) (lf 13154877508) (lf 12617752724) (lf 12617752724)) (lf 51133398229021) (lf 3506497) (lf 1008918474234003532)) (node (lf 64324987412517) (lf 136904835915977) (lf 3473791) (lf 98312)) (node (lf 21475885112) (lf 7986667575) (lf 9298167903037351002136) (lf 891813885987192844))))))
set_option maxRecDepth 524288 in
private def p14662 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x52c1cd89628ab7080c149c0f7099213fa113c6a30d3e0a9c155868f0d0e0eb424c8293044e14842a9856885271a8c24c869f054e1a3c1d682ab0d0e0e9c1de82578abe14042bf4227823e16dc08d861302061a8c34f82a70d1e0eb415586870ab60a541498695044e095412b80b30d320b84071847905e5265606e80df0049264e163828e88bf11cc23c845e88131024242499184ae263e1d8829287a70f4c242498d8762057a21dc44508bd035e06b843b03a914a618d85289317123c22ac20308aa152c27c49898886255a4c2c52d05a919f624f83168ab70ab4153867d0ab61a3a34fc6a30d3e125c4c24987812e034a4c2c1230af215fa2a1c5430779260e1d78977893225da4c0c06f052925fe22682f492ef24844b9c5590779258e07682f281b7036c21e81d48fe31fc40ad88be92bf123c101495781c60bca495c3ad052514ee1ba821085d70364180843905d5140e04b80fa88cb10ec28183af028e154c4b784ef0a76057a1e0c0ed089a0bca1ddc3c108ca0eea490c11b0afd206e08e8305103515fe24c82028afb048c2bdc49b040615e627f8325064515de24d82028adb15441df4569874e0ef22b1c44305e5156e1d6822905291566280855e8a8714e419144c7898e13fa29dc10903a90c861908539864a1572298c3b102c1118e19084550a9614ea006c00d099504a609484628a07122c4bb42b584fe24aa10dc28504350496092895e84bf082c12f422b841208aa09ac1270269096e105825a8263049409841678252059a106c20d056908b6104822c845f082411742b1841a0ac2159c20d05650bae18882ea85270c5414945018a061402087c543021d13262a184c88a3f150c28f45258a86149227ac5430a61131e2a184c689af13d426b44b789ea12da006c539001912fe29c84be8a5714e429545518ab61562272c55b09c914b62b6852c8a2b15b428a454b8af215da297c5790a5d13c62bc84f089bf15e426f45478afa151a254c57d095114862be852089df15f427745498aa2158a29bc5510a6d14d62b485348a3315a428c44bb8ad212ea237c57f08dd151e2bd846e8657152419544cd8a8e0caa265c54b0655043e266810e8953132c087400d89520032174c31105d10b4e18982d285ab0c4c16a4295862a0a5212cc20b04b10976105825c856f083415b4321861e0c82274c12312410c6618c84e8902307ec40842ed8936255a15fc3d712e508c61048230841f083c4b142bd86320af214ec31d0539052e096814a829f04b40a7414d825a0532112c20f044909c618c82ec8427084c138426b842609aa134c21304d10636097818c835707f40d541af83fa06ba0d8c1fd0361079e0fd81e6827704ac09d416d825e05b20b8c12f02e108ee10a82be8423084411d42e386360b8a170c31b05c10b7e18d82de835b07f40d64175825e05d20b7c12f02dd05ce097817282a704b40a9423d842208f211cc211047108d61088234846f084411b426d842609b2137c21304dd0b6e18d82da85bb0c6c16e42f586320bd2178c31905e10bbe18c82ee85e70c6417949278422249a0a8c12d02a1256e18d895a92c304bc4b0457383fa15ca4bec35907f113162b684c492670cdc1fc44ed8ada13b2493c04d06ea08f210cc20704312486187849b064123ce091881a86470c3c191482b8a7a15ae2b6856a903b11cc23c845a90370c3c24d83210a82080a0f1c1fb03c5204622281e28a9f153c25ac5390969138647984e0901b07b433841e583f60792338c0e101f905461cd806302a1171e2e38927048a24822e3c247048624ca13ac5c704ea204413b882a84eb171c3388275102519c613d85c7903a206c140880c8b57171c2d581b7038619c22d5c5c70b6e06e42d5470788f211c421846f98df21c1c17c86fe925709f413c892a843700d410d497b8222033a10dc34f0435155608880d0898714e426143a3891610e41d182fd08aa0ef42bb85790aa925e62468123040525de1d783a5077925d62478200884f259c24e848488431084213848488c70f1c03883e108c6059a497c3a5074e1c0a446c88d06aa0d44497488d91160d344464973810e0afa283c4330a0d25c627b896f8afa13824b6c0b301a125ae1df896991e614824b3c441087e0d0a4b2c393076d0af622382bd05e1150627f83258a86150218bc3170649258e01d822492c30f5c043817092bf0d2c098423186ce011c118457580a612be26884338aea12ba217c43308e610ba401c803050623d24aec207043515ce20880bd0359145e0ad8802899f145c2b984ce92b7104405e82de92b3134c260c551098115be20e84230909158626385430add13a622182f080f3084c1cd806304d901de03c8077022d118e27485730ac11186230847108c5143e29c850e91e715f42a9454d8ae6145a294c0b3022d129e2538528894b12942a648eb8a3215a4293451d89160efa26dc57509b512ae255851c919b1f4c1ad87de89b315cc26c48c3816e02ec01240b5817202d40124869815e02b4012418d831a01ec0b845c7837e06d40de85c68f67044407e47838f0623cc14288ea8f0709fc13c88ee8eeb090412387b282f71dd40bd888102f223320bdc17b030a21a23bac86f118605fc47440498092045a015c02b0eea00a401687c48eeb00ac3c180330ee900ae0158031006e1dda4abc1230401) (q (ReplayFast.packedGroup 6 0x6dc2cd49c593d21ae2353c5cd036e1a9a492c3fd138a287a15ac243101d09d6088806510d1021613a8085056a0a1c1418924826b011c09a4923813e03fa2b8c571124520ae09183228927124c1fd882a82330ff40dc87ae81eb046404580f480fb01f41644a43902a09144114075878e01d2520c1b90b2916ee0dc85ba947f26c427f42018932080251ec3d102e11ebe24a87ae947706e42e248b18086010445842bb85760b7a31bc30505ee18da426c84d113923fe48988ff048e1e9251cc35b13e125161b882348037006c00b800f026e02d40274931911e1e3c122889c8f6f174c0e186da8a8324c44a282450f6d029e0538540946f070c0df85ac890706fc3554481892a126436f447b890611ec240847506d627c419783b685ab0c2418086f68527046c1498a1e82170fec114810b05a928d602f8116946705fc46d45a38452168a408c169102204440d64a3185960b3c1e783f8945f091c3bf4a2d882a2522515c01704711a0618182f90d0128a61ca814c944f0e941d38688944b149427f4a238136072c0694a218162071c0684a1f8236080250ec33706760eda2b0c0a507fa158250dc1bd044d28660d8811103cd285e095812f035527c61b4838c921f0ed44f8408f921e023c4824541823e150250ac1b514091506045854088d30b7c16d80bb04710856097821507ae0d0a0c0c18110d50ffe07180fa852b01bc055829487b715ac2a583da820f070c08343db87b611a214ac22907fe0a52509c3f513dd283e0e28a0e8ac3158420c4a1183ae0532507c1690ae5148e05e81b0896f12dc029446988a611a420c42958a460a5235ec1c3036e1af2506c49706451dd605280c88217042c14a45c78b8e1dd24d2c9a500a1282e01c895c900301dc05f47838f06201c3fe82771001148605e81ae8a270a54290851290ab20bc3c08245102d2136426817d11b1143e041850e8a5f14bc27c484b9096091442a49298f7624a412189349413075c0ce47f982fe1fe24e8c5cf03861b322f9c19313a117ae2f982290bd5281e44587e104f2225a439c3a5074e1b3a438c0ed03cd1ebe100857108351e2e265869c8eeb1ee43ba87ae8a1f07640b9412182420c8a26ec87110e61e2a118c4dd0a1e08c2500c78f110a090c4474873848621ca083c11f140103d6064810701e928160918a0080f701ec0b84a0380ee0282500c49b0af315e417649ff8a9e014a4fec415129d20ae4158322910727f4441827f0fa527f614282770fad023e13c880a806f00dc0474129830204a24f0c03713c12646037899093e702e44f94033807200ca10dc11b12bd081e103821a93f704bc09689f983e607e407081e68d0f1044343436b86d20dac24249f781c60bc211bc04b046d27d608880fa93e704dc0d7490d87a605ca18ec31d022d240608f80c891fb23f41408277121923f6480827b11f927c61d9834289170e9424583bc93df11d423d845a93db127421449eb87e610ba4f4c1b9036e17f2376c2fb0dd9279e0c7817093cb0f3c11d49e387a20fe24f0c183026114461f681f8896f12dc28849a78082269a4efc17103cd184e0de85418c260322285c01d0141059e03d80a080eb01d40b344e9832e07e2265c123093608142a084e8895718a417d870080170b94105850b0a3612ac25384cb00160ada078c0f1096201b24eec07b02e5150e24b8542832b0f4403d819502e512c62588052905720ac20d460d8d06183417d868093b70cec11d421380c60e6c109498d83ae07c234fc06f131912ee03783b10d3d12c625d84b093b315b410249d78a720efa4eac49903fd15b62b684fc857f085415f40cb87f6029c24a81c3040a13ec262852d0ad6032c16a82450835079622680ed03c91156247843908a914ee026853a902307ac408450b80ba09f4285479582aa1e52295c36d0471054e19d815289d714ac27549d3888609c2137c39b04dd27460eb817284b701741c8825a845f0d8c1228043045d273e1228934939b0d8c122837c93970a9c11c425b84fe096a4e4c32f065a0a5c11c801704d900ce019802d0ef9136e098813509b613424e3c357007204c24e2c571083112a64af84a909ed156e08d855a8ae314042b849c3892a10642b8850104092706127838c937f0db41c6459d8372070c2ce405580820152285c2e504b90866017850b043115862b080c8937b0cec1fc450b8a1612dc02949bb8bca06dc35749b9866a09b24dbc4a70a1926d60168124936705fc09849b1862a01bc087408f80e205f404749af86ea013409d422b86c608aa4acc08707ae05d2047c08f12b204924d6c2c7085908361e4807504190f5633481b70b590f4e1ea83d2935711cc170498f80de263a4d4c0b3019d269e02a89a5895e04c24d1c1210192131429e832281ef03b422682f081ab12741f6842c80cf019c06a80f69343103c0d8499f89420c5a0d2c3ff0156069206bc14701ad26761ab8218927f24bc39683a90dfd248e1fd8418810b09d415a8923050a24fa040c0850102045a31cc303060a0bdc31c499b874e180a4ccc2b905b5265e0fd80e1022d26160a380da92c70e340a146a383aa080c27884f88d3f25c40af4577824615da34cc0e110211a564b784f704091a3e15c82de8d0f02f41704463891a118a00cc0190141148e4c285228c27131427d82048b6f0dcc1084569829e) (ReplayFast.packedGroup 6 0x841f849b7804226da223c021088d039e01080e6932b00844ca4401804210024b3c02114a909d601082748037008400d490f8042243a213c021084d230e0108966816b008405a4869804221a2456c021118500960108024868700841a14857804215bc1cc83f08fcb055c0ad87e48f9b1f340ac88568fd322b40aa87e888870ebc504404d809a29320b1c44308b502a60548162814f125405349fb93f60cca415c49b105527861a589e08ea302bc068409184961d42018c0310121029e0e180a694d70e9c52e412b825e04ac0e488c494d30fb4217458986ee050a2c3c3a514b916161fb81ee8b03131c0f8457b875a218a19fc09f01f50cce0968778803f15ec2be85890b0e0cfc199801f002a0a9c156826d044a02122bdc57b055616222bdc57b023e046c2c085790b09291e1d689d98246297248ec91d10fa05fc465437f80420fb423c837f13d9240e09183ad0f4124062da83a50b711ea623e84750851011e1b380468f4312644ec424184821e8412289028483090c12087a8870b047c1c28900887707b421d4969880e03523cac3af12d2291a3bbc7770f2912a606c84a888330ff40dc84188ab7036417f855a92f3047c100413b8276050a246c48d12f213fc192882a94cf073c0694a6184522172504c499077d23e60ad887a918b101c0d547b5918a05fc47c4039805e00e43c742778f6a09dc3dd433d88f211c4216402180420cf4416c14f0fe104d61b381348a8f151c4164a07875a150a4dec0b305b9222e504819e9107220c5034463860e04742314751851a1d4241fc851106e05fc41f4889893a10c22e2c32f13790fae2e281b714c10aee20282ba86a311f423a8430869f0d441a7888b068a22221f2c3e507d60d0a532c89d082a22824fec9fd1295298e23982de94c306d42da45c58cde06f42e24a4f874e0c14190452387e211b2208c4110a4529361ba813d0ae604ea4e4c54f06f926e6031839b029d1dae19b833107191d464e48297044a003c00889b904711cf60db886288131dac39e815b0ea10c6e18d84088ab701ac2ad4491874e291a20dc6bd0c010b4e24884fb09fa15ac2a882d30835264608a80ce8603123c06c83010ab5057603583a902b908661a48247043125a64b48990946b28d40a54a1b87de10ba4bac975143617924bac1bf038616ba45dc381070e0d0a400c801022d204e19c833307191fb619a832f07190a563f688bb11160554409412787620a52023c127008d114e24783a508a623021edc48f037e25d427d83db09f128361e282b693cb101416d43f187e20f9c1a140eb86da08d2073c0eb01cd26de223834304ca0bca4bfc0ed089a078a475c8eb04b1039e0738024889303b44bf4447888e11241a1498985721bda4c0c2b90dc9133e4c486f684bf133c12f4259862a0c4412c42b1878a0c4418982b086170c441878451061525ce25382b292c726dc159422b862a0c4c115425980ba09624a2c0f306190ace188831300e60aca299c2590a9a14ca116c04304591fde1c8825c89cf01bc273457183fa101c242426f80c609ba298c04d0a6107be0f784608093012409d45478fba05fc3fb453186ea08e2170c40d05c10f2e1e683cb090914b624a85710409131e22281e6880701bc298410989320422200c40308020d0a229c46b08a511b6202842882c7058c0d14385898e08021bfc37f0709099e133829c870b0e144b342e7893a116a169c46d077d01661d8831109f613fc27b852d1362151c17382d280af231447c817f10e9000602c800100ad1a8e11a89450aff0dcc242416180de05821b5c36b0719002e1e2800a887b10f40804579812e0ef2270c2cf13ca0b2a1dec97b01f505861d783bd09c205822abc491149d139e1d8898f09ce0582085c3ad09220de41df85570aba14b408544f182560ce419989628217149408544e3875a230226dc1bd036e136a0eac3ed13d9042609185788203051c24c83af0202057c08181090d450406271896f09e213dc0ea81010afd253634f898f09cf149427348c1893225cc0ff485f929a091449b434f86ae0d3a42ec3b11301148620885208d3307b434c40f1805203c22b6c56d14191bee0ad885c895712ac37d47ed8fda056c0ac885e8fdb1fb40ab87d2905f229c460882e91730da41db48b782220bc2048c0f30122002403647f18fe2298243bca4d10c50c8624b83210779218e45c82008aeb0d2c12280430ae9201e04d80d28f1321dc4038155116d1dde3c487768fe31fc443181590fb51e260ac815b0f11298645f882502aa227a52fc37105360eda52ec8b90afd24b63bd82470ff9032e08f80ca917315645234779901221ec0aa88b8808f011c006434f869e0d24453435186960d441ab892c8eef1de40ab877694b706e42e048c182aa23023cac7810f2a1e4a52cc0410ae91fc60ab87f094af0d441a2889c8aeb00b42ba813094ab21a406848b3808601044594a5386a204c2520c34f1119275e15f819c8c2b070c2f0456d892e275a2b0c4990ada248208cc11b023106ee0dd856089e7290430a44e589e6139434f4a4183862902528c1470d3d293e1bc83be949b048c08f85d293d3048c08f8582938b27a44e281c30b85292e0dc81c30b7d292635b81b70bf5291e24c83bc8d7f1afc36b89850c9d2916091811f02361662174c43901b20c0417446158c2a))) (q (ReplayFast.packedGroup 6 0x23b6476877a8857295421548ef940a1c0a357ca370d5e089a476c15b09b9200e47781bd11d91ff640187fc8c2b185438048ef844e070c2d948ed837e17f20bac175033d1ff647788ed050e1ff2400ca6f04d6005c40049b38a6226ca506c07f02e102ce059825293cf0b6414e49df928e208644d815b1041273e1b6829c90af04b442b47d586da1f524d9c521046a08dc1b981ae934b26e404249559296273c3dd490b8f1e0914447486792161dfa205c40b035513963f184e510cd21be2f183a50bcd17661ca83990add0f8e2ea83a50bb10f7e1d286dc864f0f8c19383de8313062443748e780fe05ca46ac7fb10de056c47347958402081424a872a80e701c403988d48cef208c506894a8c8719dc33986430cf61e5433a48f9922a23e44044831913e213c0be88da8d2b125434a869e8ff320c43fc87e0879322641e4886a92670d544aa4607875e0eb430348c9834e076408b487188fa21c23fbc32d126503a60b98a1d0fed01fe03f80e8872f243c14e416f940a19e2041ca3d07a2020c03f89a502dd0e4e1c9839690f711ac4c544eb833e13ac0ce442988f211c4214473d855e0a74137897f02a11af601689b28953046c25446bb823e1aea1e9c11507a50bee18282fa8833125420c42bb87a2279a05bc0b7057512a618884a88d770ebc39e4613823e184a05ac1ad142e02d2357c1bd0bad120e0da84828b87170c35786bd0cd51abe0df8a150d5d170e38081bf0d0516f62de85b3036a170a2dec1b7037a19b21eac3d5036a06f42de44778bfe06dc35d40218802008423b40e98106045a00ec01d01d2277a08cc66d044e046430845f5908621ec0be88c881030b2c04084e08bdf17bc2ec85f50b52049c2e44889880a222218dc31b090929c608f83da82eb06740f5817494df01841354a6d83662812535c49503fd26560b885818b0207e2072c99501c9292e1b887d4948703840f94a418222019405a4a3b83fa02d40128117010606c251ac17113f126960fd811690b700b44d240b3809602cc11e47e98fd2216a519ca0d10451fce0ab815b0fe528be0c989e281cb03940fb4a2b83f207dc0c5844c84130e640a640478412011a506c15b113921963ef815910c926860a588bd121910860fd81d70ade10840ce48f78afa1b72478c531046a08dc4d047eb882214c434347cf8f1e056c3bf47898f76252c44f857512691bee3c487cf02b21bea3e7c7cf02ae1faa28bc8f70a2e21d2197c14d02960cbc4784239907e26ec0fd83711376076c11c4a0b809e26524ddc14d02960cd451546ab8d56175c0dc85bc93371b6c35481190c3d1aae0db81c30d5524b638b898f0ccd1a4e50286c88d1b292c4dd4647913e28cc4a743578c8e19bc34681270d250d4e1a98357148222aa1b5c35908ae0daa15ac77f056a2052478c011044913ae0b481f685c311f423a842c841b0db4170407580ea13ac106487188f221c23cfc8ef0f3e090c47847ff8ffe243241fc399107d21c61ce840a87a701fc1e9444d889a21c245ec0171179245e3a0823c907f07740a647d58e820842206c49d0ae10c6e18d840d0685060641f87d503022282489ca430efd242e1228814910322043dd48fb8752266a205c40f08160d0a073c44701ce0bca1cbc397090923a620f8425090922163c7889d048e221245ec01d017d1e8e03b80f90f4521860ed81f08fff076c08b47a590c21e923bdc77b0ffa090c3ff42d980960b62325c8e31226105448b44278c9606dc2d342418482109c47d480f904628bc4074805925a2012449c07901092206062884e90c303144214817893a11723d1c0bf022d109e48582470f4506264748189108110062008426830f061c44040e181c203ea3f7c3ad0ac114461f985108ea70b0416e46bd8372089a359c0e705e116de223827088371af451d841a8a3306dc359447788fe11dc21644cd87e21d4a1e9c3d302e10cfe0f9833f03ed0cae2db832b102e055445e432b82ae056c3f7420b888e0bca004c34d0722082c17283c5099a0cac28c84a70011098e073826300c91f5641f818902fa23722dbc7d51126056443040e581d2039401242d985b216da504c1fd0162045a501c3571415269e456809d13e921ce02f81168dc321cc36583a90dc1267620284308e831d0450441c78e82071a1b8c74106e1215e3a08856932f1d0450148018e822002486c74114691fde3a0890c86d71d041b543cb8e820f2a351c7410d4501263a080488ae31d042b843d38e820f4a3b7c741132d02063a0808088431d0421044278e82109a2b7c7410add01de3a08076890b1d0424241178e82045a3a9c401085908e63a08a09047118e61cd8063051a09b2311c6390c4517ce1e885f28a0f00b44d34055805a2674283802d00a9006600780188e831d4c3b7815b0e8100263fb800914191bf628089208c5715f4312462385f618ac17c862285f70bec18386fc8d131a0434446618606198252ac3ed1039112618184ca81db03b422681e503c626e44b084488d031a0434182fd0d2d293e18188f2949b101421644e582b222aa0a3c14709ca035a434c869019d282602581169347265407d457f875a29aa19cc33906de0db4027802483bf077c0fa41c7838a071c50140a5814a268a1f2c11d149d08c6118813486e30dc42bf402180420f92291c0210a4522ee01088ba87e3) (q (ReplayFast.packedGroup 6 0x2c4027833310d2015c031828e80af21a406780af015a26a413184e0809f0b3c15d828f13721602024c04f01c900de14a811904321dda006c037130e00dc068806901a60b0c04d800d04a2087415282ad085e034c05881150222050c024833700f6015c230817b0c9603dc09dc2fb1221015e21781f10b0203dc31c8057044e097447a8a2d0349015e217836b02e204c42e1805680d300dc03481b9041e1d44068832d06b602c409d41b9806e034a094c1190eee0914195411b866e0cc41c6813a81571f5429d814280d300dc00682a1055603444b6828d0aaa034c16182ef013602c447c81f9103a0354055857d00d102ae241857d015501a60348128815301bc2544069823601a41bc81b90152042c3584129823604a403440378af200da169c34b068e0d14455417f8f361e4c0bf87c2843f217c169821f11390b4e485817f0f2e091446742939282225c0bf88d284bb183c17e860c834b0694414421f82fe23620d2c8a302b625420d1c8a312a605fc46f417d91a222440bf893a82e3235c4a4817f113500de47c8037019b026c06681f103f605963ff87f082630a1c13e893c81b32814322869d00b21842055c6a913361b5436c80ab01b104a6535812786f20b4a08dc7130cc61adc093871c806f23e40e58036823320bc43287f3105d043e1d783e4806f043c11f80cf015a26a400680c1028207e40f8844f03a604644c689b90056060401b87b9000210cc268811b1152229c41c886d069a04a208dc13114a624ca01bc2cd00560f0411d83c3006e1e3c44f8001068a12cc2a483e1114100de1a5812509aa134c25a854900020f843ce80370f0d04664bd8a09001a26bc2c0410f819e02bc4bd8a0913522644006810f03f219f408c832d06620844506858113720abc4f7829c823307e40f88445019e02b44bd8a09135200341128011059a25842c0814f0ad2276a087ca6712f628244d481b3001a0aac166896105420604113816f140a0d5c1bc8118808b07e40f8844505cd00b617381f8801b0b1c06982c7077a073c0e5800d058e0d744f183f90b8a0f344bd81f903c605343bc400d858e0ef4016867d07d20fdc1f6800d03660b1c5368a2102e205041ae80cf014625ec4d489911442011206cc11b0e4e18f4332871513aa0364087411b892a0de436b861f0c9e1b4406c8a1f021f046c51f40a98c66197402cc3af0ac101161ec80450bea116422b8a4b00b21cac35b863b092a249202cc8310bea21341dc81f1098e04b44dc839700b21b6c034c71f0d721994093871480b30de436a86d70c3e193c36883fb1242046c02c4045844e1a74308866d0cf2046c1fe83790f5d00b616082c712f60c62006c2c712f6140c00682c712f6087c160802d057a0bbc0228199066621a40318778808b0d74310402d855a0034536821d001200b40cc893f123500b6006821d14da0b1c156800912f6282406780ad0576299c01680450d05003653682c712f6087c10e82c107da0fdc18c867d0a0625ec50480cf015a0aec05189a903660f6412e80450d061bfc38086ad0b1a1894377858f0b161bdc0be84950236287c1d0839f07fa21a418980d909f613fc02d829309da15ac0878069015200340d1404582ca089c30880450d2d05960b283a702f9059639587250c76011624a855a801b069420b816506ca0114006417d914a214c0be88e084bb097424a89dd0e01097606780a304ba189437b811b143e036427f82a50ca626c4373425d85fe09742ad872485ff0bfc1d384e3054a18ba17fc2a50c610bf617e82ff0d2d18c617f870f023615fa016c1f9005918860e783f8860b0c143768620860b0c1417b86308c6b11840f8844508b50a0614182810fc1188e4dc87788a331ec43d6827f0ef9129e07c80a0878b1e443e0817f0f310dd63de879702fe1e3a1b5c8270fea05fc3ed42fb85f61f42194c30f06260c5438642fd8c1e1842129c37504a50bee344868105ee1a6a004c0090c46189431f82fd0c690b5617b8660856f132c341416d82da089a12ec6370c7500b6422887d02fa232a013c1c30a31002617d82d4800f0d5435e400589422672001c02d005200bc3e9802b0fbe094416387e305861f641e28005004e2334112828d0fae1f7417282b7094e09cc00180070fc20024194851b04b907f622c836a838f07f40e3417b831201ec0bd4841875a1962032c11100c91e9e2ba87a68a1700442854025813a025401247fb9082239407987fa906b25ec12989a9122d06260c481879092061c41a447f88e611fa4eec63d05fe1c9a325c9dd0c9521260c18185109128560d58a0b88e60c5a4d7c96105991ca609f85208c9705ec3258226816702cc068416d8386164a03fc07f02d90b5616a87288c1f183417b83050c1d217e42f87bc83bf07d40fd811703be121203ec2c900fa08ea394c70305fe1ca203ec07d059d181e29d895b135d0f5e1eb82c88a87181c2a14907942a027407f48c7862e0aba456c3af1181019603288ac90f321e4463817f120d1aee33686450b661aec34e48c385a625e20c6c47303191f4634086a08eeb17843ba86ac8637038c177418d88f211f418d4171831a05c405680ce88ff11e423e847f0635111e43e883501e61f4217ac44705e919a607e823514151176461845c889b07dc0c8844c8907120c11381b90cd128563d98a0b01f9) (ReplayFast.packedGroup 6 0xab425088c680bf050402f40b98246047c2d940a5801a19bc34e80a50b69017e09e805f005a02e405e828f019b26e43f840bd8552003404f81d1012a027415082ab05860a3411080bd0666118433887b304da128c0748242817b0c6c00681d112b60a840d984a7022e069c0d482370fe220fc05e880d08b6121c0a940bd83661fc441f84a303e612140e983ab017a02a447b83a5118102f6006821f0f1203dc11380cb120102e6006802d00be04f40cb81d1132e00ec47c84e903e223241478445103a036202fc14100bd01c6199802480bf098c00681d100be01c401681b3027a01dc05c8779008e09b44dc850b029e052c1cc897f03c604440d8845f0012015e48e80568173003401d80a1013709b43bc407d8732053a02fc263001a07440388461055a0a9c016813d00fa1de4023805f0b8e0344370887902fe026c10c891e80fb0ab4153813d06660b0c01d8225038e256c3d9832d0cd101c6131802d001a04f40e8820b013a03e408b80b9017a069c0d487f1025a20fc4dc8a3b12ae033407880710d32053419d807c80e3003406687f1137200b4105813d01f2045c13181d1034e06a405c809d025a28ec02d883f12ae03bc03840f180b620fc4dc895701de098c0d981490d320cbc11f824b01e21e240c08a05074e1a720a4c05b137220fc1318071836607cc2518149090a297c038821f01e30dac1ba8171026200a403688b1096101c617d8070819b04f4131800d03a200b410580f9022e02e404e81a90fe204b451d805b107e26e44ab81a70146022415382ad00be033404285c701a2173c0e786ca819b0ab415389b905860cbc33e81d301e2033408ac36b026205c2066c227019a1e2408a80cb023503c60dc823b06d60dd410f817111621b3c37080f107b508ee066868506f219da105c02d00ee098c00681d1027a142c05084e903e2005401d88c906be104413a8861029e26e419a833b041608ec164427583e2111440e8a1884db1ecc338890c84c700b40cbc19711f1094e08b804b05ae0b22121c871036101d64a7894300ea236a11cc00d0c3e166431e80cb0c6507ee421880901e62442016c141005907861ad8224839718240d2c3af14b9062e4db82be8303281434140d993722862025c04b017d00b601688f880bf074406c805f081e08d206cc1d100be011c11b81b0812703643c5402d805a024c12582ce812700b404981cd03aa127411c849d03c10366513818a81270694016813d03f606cc0e581c504860a8414b87f10ffe011c08881810ac603ec113816f04ba03641bc809282a728140ff84f709de1afc0a986630e4a26143614153824e054a121c7f10ffe017c11b41cb801a07440f581cb05421fc419782ce83f7069401684a303f608e614d87f1107e1ffc16c848483f7128c0f0c2390fe1075652181f8839f126430941a5834a00b20e5c9bb0fe106e600685e50cae1c14384811f075e161a0d2c2a7055a1fc43ff823705ae0b320bdc3ad074a27620b2c16f06ae04261d281090d41011e0d3804680af015c15b405f882202f4023c05f022d00b647c813d005a011c0b28180808f011c0b2c1a702c900de1958777008600da068c00d0ce616b433d8675023e15fa016c02b001a03440e8841302f620fc3ff81110059062e00684cb0d7500b607d802c82f704a419581190eee0d8c021805305a62722068c13d031605dc023c789008e28cc485815b10cd02ae373869f0ca501c606880aa808f00ac3c487f114ae26e40bd815b10b221ac4508837111e22541e3807100ba0e44023417b8fce1dfc52c87da82a728143328727087a1b1208dc00d11f6003443741158f121b8407bc78910be03dc03a886b119e23642ba879681ef207c0ad889881db0ab44e540e58e2a1a7c33240d1899624fa067c9ff06f90336370864280ff075c03f40c186e20842059c2770a3102c620a84e4815f0d4c44640ad921224643d3887c81571efc45289390aea2542054c57d0db10186030826c81331ddc14a82470231017e02f81e102a6239a049c8f30d39016623f82e2801b15e400688f8809f188c147400d809e003433e880703f10086368864f0c3e1b5c05486dc801b288c006401d8eee0a54121832a801b0334049809903e207ec0fc80ad009e003408b8a090a5202bc058801d054a02ac096807912ce0524059837707120e0c1db8343057a008404280590b86132c0918305092612aa059c0b304a6050a055ca0903e207ec08b8581025e283413a833b057a09a200ec1f103f6045c0578529141207e405582af003a1444170849d02c60f4c14e826f0b01007622284f10236259c00e89b9018102c60fc82a901620a3c08d89b91329033602780d281830a74509890e8163295406a40ad809e155202cc6250dfe0164329409b916605fa047c37f102d020622f81d480d329540ea404f91f20334027405791fa023a027c1cb009d015648186ea809f015c06780b1015a26444d4800d028201a402782a5106a0cd40a680ed09c1013e03480cf028204f40e78057009e02c4056897b132226a400680c1010219f447f86e110fe24143d58055115d020604084e1094603b403f82091452026a040c9b90101026e525873c8103158c04040698ef2015e0e580cf016225ec4c889a9001a07e40f882cb088a25842c089b905e60202027c1cb001a00f44bd80cf015a)))) (q (q (ReplayFast.packedGroup 6 0xb14116895b0466043414b89e5137a0b6c16e847902220bc435a8727037617da086c22b006a0b14044822d04660c54187871312b61ac418a830f001a17a40db810d070908ce18a8311057a0a5c0d482ab0dc906a618b8473035108b618a8313045a0aac15386e2845b0c44189830f06521bbc130871a845701d439f821d850a0a0c3b940918eaa09dc3a7407580ea08ac10e873f006a0b1c3a387390ece1da413b82450eba02443ad4075806a08ac10e823f045a0a340f0801500ea108c20e83e7040222ea03ac21d047e08ac39f822d051a078400a803506ba0b041bb82c7012205043f680a101a601d43b382870ed901d618986f10de601d42ee422d845600d4163873f045a0adc0ad874304ee1d52116c035058e1dcc3a482770ec106a623881a8843b0874115c29b0e7d087612d8311061e0874116822b07fe1b5a115c9f5006a092c115422d843a27d418a8311062603ec071822d04960a8c18b89ab0e1508b601a831106261b4c1608a63062d08ae3a982a50651087639f822b0e8e0a3413980350582087413e80f30eca1d7c47582b2845700d439f823304960944160822d0e661cd439b8963045508b63a3875b045a14344b98762846700d41ae8225058200541198747056303cc3b34233806a0d7418a831106260c3c30c861f0c3618741648233012216da13ec315061e186414f861e84b71cfc14d82c7006908ae115822d0e7500d601a873e845b0c54189822c806b096c3b8876d006a0d34142895d0a1214dc13e426f82b21d5a12dc76d04b60a6c137828d056d09be3b6825b05620adc3b3876d0ee20c4c228828702b605643a5826f0576055c13f42b782b61d3a158c76d0ee21d8c15885270a6a09f615b827c8593282c4cc42bd94160b6a15dc2b90de9096e3b8825b0ed909fe1888313061e2624377425b84fe0c5412d851b0a6e0c2c13ec15b0ea909de02e8315062209f42998276856f0a1c185429b8eb2056c3a64293862a0c4418989810dc509de188830f04fa251213ac47f133109b62508a4c84d715f449f4263944e1a141d486a484af00341f5856d0b79074e0e9852a84a70eb44bb424f874a0c82117c22f008612da123c95502b624c2121c05b02b2056c419423b909e1f240ad883682f31e140bc878082a710240a9423788120c7205bc409016d028620480a08183102406040478812011a10fc4091191086620489a084271024473420b8812215a104c4090bb10806204839283fb10243ff41f1881207f20f1c40911d10776204840083a710243a041cf8812265a0e3c409079506e620486a2836310242b741af8812121208bc409022d06a634782b9116d069e0c2885083471f3c3dd419f84020bb437f418d8b5e06d42df417f88620e1c2664007893a0fb42048405000e10b20bec409000d059e01d8166819f299443a4027804e296c2f64041801a16aa017c041005e0d241b28247019d05c60b8884682f303cc3df4171901603cc48d4053848a010c0294161874e05820a9c9b9121a08245148153090905be107819e82cb09cc08d4163872a22e203ec07d0ad1055e24f816282a711f44f3414b8666241a0a4c2ed0f2904560ee8420822711340fc410989120ff423740fd833a222c4ac40f782f22372078c23313c903be49381aa81d327c44e7838c81bb16942ff84650b95036600683e281a3044408987fe817b027c0ce40b7917a21ca056c3790f410296164820f059902860c682da8137290443881ae809b013429d400193c203142578000812b0ccc24e8381070e1172049c0dd0671006e00d81d0811f116c2158441087e22ea040c26f053e084a038c0fd01be01c203fc37900e901ee08f83fb0386270a03bc9b30d0d01d60e188c280bf093c295405b8f8e1f2c0ab87c480af095c221404f888615642bb404b8246047c2f0403f8d3a06f42fd40378bc206f4341402d801a292200cc1b7037a19aa003c00701360064003802d001a017c0e689970076013a003c141000e20744f6805e800f017c0e68019005a03440e481b300ee03e4006800704a60a3c4dc8036800f07cc3b782a903a60aac15080ef04e6104c04482c3085227ec3f881d7007e0b44202846d134e11a4243805b06c2012c1b58375005201b425e84b9097e152425284d500ae227c4a7800711b5015e5198a5702b60dec45083c9074a0f72025c0750212029201fc00d009600fc0b788f7010202a201fc21f02ca1e2200cc1410032026c02f803f08520b9a01fc01900be00b44cf8429039a07cc01f80f9039206cc03b8057010a26e451a83d703cd015e21487f1137201fc179808f00ad00fe00c802d00be07240e681b308520b9c00682c313ee267c209809500ae01ec11f82a5049627943d18801007e024c03f87f0812727e40a2808f0126151c0d183c502fa0b4c014805380a6153c4e64093812624fc13d830305ee0b544a6871080f700ec112833100f628d44dc8115011d024e3fc827d0525023e47781710df202061d2864680af0bec0494019805a017c0e681c9017a034400680810666023c2148019054a142c0d982c912c2015c2b4877880af0024135805680330ccc0068019058600ec12581670d66002405640818852020405088ff0dc22452050c333001a0064161803b044a02840b386b3065a02dc0048211015b247405640d180be073402240bd854e) (q (ReplayFast.packedGroup 6 0x42e1ad838c81d329ac27d856b0831038e34e81a50c89028600686df020e1752049c19102cd016602c8593036e182a02cc1bd036a165201cc16d01c6070401c403d91f2042c1ac813f001a050406f803d00b2204c3f6840b0a2e02062be89c480b3016412882a5040a1fc202cc00d021600f411582a901f100f6085835901be04fc0068141007a066c50a85ab0a2d00f6156809302820d64085813f007a148406f800d00b20ddc40987ed071a07c413a820d03ee044418b847103ce02040748517083613cc3f7802681270d64085803d00b219f415688130fda04ec05081e90582024a01ec03d0556004201ec10b06b200f4518810b055a07c201ec10b06b2037c0068059027e050404981eb055a204c3f6840b007a012408b88bd1059012608880488127042c1ac82ad007a0e340f881f7012603ea085c7f1070210742118141025a08240bf404f863e2914027822d02161642119c48f040613f42a880570a3a0eb42d0422d8c06015c2d4422b8282145a0d8c7ed088206c210ec3ad12d624aa0fac199012207d2108c6cf006a19cc53886cc8317062c17482e508a9083e502864e84170d6c12689be80c7018c14e42018f4a238a0fdc00d004e2714503841a83b3070c36f41c78afa1caa065c651006a032c32b41ad903a0fdc0068473062e071a087c00d021e1a320d4c1410e51063610086008317086c29782ea831316cc2c983070b7105c62be8700827327f428b40f781ee1ed2049c1110125047624c822a81bf041451740458a220112049c0df012503b643d8a5c806b00d4076410b823a0c1c1d2824f08d6118a01ac035055a173a01ac5e3054e176c1d6899f0bca042c2ab85dd0abe15442808a6b036600d2076c57d0bc100d60d485df0cfa179c21c80350b7e1a1c2908139026e03b207cc57d0c29034e008842f14d227ac1638115035607e407c826302e103163bb86fb018a016a00cc011085e0d7416383f3044a004c21780d3031211cc28b8019031627d407f81ad0be61fc20c5c1ab0a2207ea0c4c3510e0e15c400c851682df04cc2c440198032063201cc1bd0b3500ce01c80330f1a00a43e9416b8f520ecc1da83f082771dac4be40f99086111c0c187fa814b1a2c2bd869c80eb03e408b4011845a267c116838104a20354157814106b6089400a800f0022084414e8075044a00540478225001e084414e89b9041e0b3405283ff13ae0452052c20f059a089400a877903f207dc0ce816b03b2062a008c22d04a205041ad82250022083c00380a50702035408a81f9043a082c03e81890275045652180fe814b09441ad838101aa050410783f3033a0cf40528215022a0e6c3f8411586b60fcc0b7820f022a0cbc1ce40a587e60292116c25106b61fb41128011105908ae24a848f0e61016e121805b1076055441e421d83f21de2103c17d0285043e0d784f30836043c4e241e19082297207bc18501ed063e0f086a6822b067408a818f05990816139889281770b7c16d80bb00bd080630285a708ca17320f7c7e50fd101d6211841d040201d2077c573047a0dcc07741e1838616ea00fc1e107da12740d9867d03de10ac40e8377040a007c4f48a1707d60ebc12b420583c20fb40d9808e83fb091c489414d829a1fc20f0c5850cfa071e2be8802837707f43f8407180e203fa0d7c59d084d06ae0d5800d0b2e070c24a811f040a06bc30b81270c4d06be156862a835715f4314899f0c49069e1d2898a82c708a4289824881ab035415582a7034d03560d580d502c61de20d5c13f05320a840a081ae81ab05041b4847d03560b840dd82a112ca0fcc06a41bb827e0abc14c81ae835704fc23e800d0fda11ec51c8299054206aa06ac0d51326290c28841af87660da423a81af147207841ad8015099906be1d9836908ea11f400681af02fe06ae04288f90fe2145c3468a11035506be09687f0834f11ec4cf82ae832b19fc1d2867a831f0e7410a410d913e0a1c3ed40838306069a023c18f008e020a084c00d031e0fb40e880470ef204161e881930a1e04140f6819501f504164c687f081c7166c0df8592806b00d4084409188b2115c0d7408f893a023a03ac359038e0d0a02cc35906da270201ac1050e8e00d402c81a9020a00d402c83ff01220a7c39f831506260ac43164059806a1db402c873f01020ac403a873f040e142429b828506220c3c186826e81231cfc03a876d050a00d4153810500ea085c14982ca80b31cfc086805904b21534282810500ea280c048874280b3043408280750e7e0c44187875f0e8a03cc18685370a12280c3a7403586220c3c01a83150e1e0a84188830f006a01d439f821d0ded00d603a8217006a08cc0dd4035862a0c3c11586e7061e08ac37f80e30c4a00d413f89d3125e08b201ac30f0456038c3128265052e08b449f8313061e1bbc2c6803504fe0fd418c811100b108ce130828e845b041439f874901e61dca071c22d054208b40828311061e27d411586f701c608da116c311061e0c5438781bb8652041403a821705720b2a082c22d0376041401a8313061e0b14086827105de11e4088868f13261bba116c1bb020a00d4188830f021a264c37b41bb854e04140868315062606ec0d482ab0dc506ee082810d062a0c443728035020a264a086c0750e7e09e4141875e820b08ac044803507b20c440828467061e) (ReplayFast.packedGroup 6 0xb1c00682a1002606cc1a88707003e127450d8889081a06e41ea800b00b1004e009857d001e03fc07d80d101c200440d982a1000a003400b80c50bf5005e00a811f01b900560d281e08027003c1508013001a00145228015039618ea00ac543091a1902009c57d001e0aa400280130db2260c3274013801e000c00881b305420aa4002800b136600b44c182530cb1002e42a8179003203cc42540078702023c0d881dc80070ddc008800f05420aa400380eb007a04fc005810b06c2253c3dd889f116222d41aa8003030a136c42d400b807a00440d980130016023c04a849d14aa008c1a0812b008a26b40ba400b8026003c111803d002206cc002800d001607e40e781870402062448d400b802604fc01e80110366002c46284eb03222452005c00d001e0a3400881b30552001c01e82a101d61fc409f8219016e222c0a782c3071e253c49a893d104a251c44f88b512860d541b3800a802700f400881b3001a007c19e8013025e02f44fd4013801e0aa4150800701d604fc0a5800d0022007c111835b06ee06cc1468005009203ec19f809f002a0fac2de80130776126c29c8120802b026c0eb88c480270a841548005001a0fac2de85ef024608ca003c01306ee0044002800d035201041f585bd0776125c2ae8325024210141bb800f05420034003804f01760b0c08a401386b6003c15480d5002206cc14682a1027e148401e801307021014234833d058603f41ce82150339004e00881b3001e0aa4150813f0a42088c1bb828d001a204c10581af004e106c1dd855312de1a7c5288145031e1de403281eb0092045a008c017058e145c4128947002203cc4274011801e05044a58273104a227c0aa88bf051a24f402e82c7005601b425f84d5024a011c418400f8022004c00a800f02fa033a007c01300220054019800f02b6208a007c013002a003c02687bc801f003c1258013002a00ec2ba8937009b105400b403b8022004c00a8033001a05dc0be851701ee0704041811b012e059a019c17d0271005600780130022092c00a801782fa145a00ac005036610bc00a8171074e071a00ac94f113e06143c44013858e004c4fa81bb11f1004e0028013002e005416388f9047606ac045851107ee089c0838682802b004c163800f04960a9400888f9020a277c3f88015050e09ec03c8818802f001400782a5001a291401a857d0065004e163800f0496004400988f903f2064c00b4033801a17ec2bf85e88027004c16380fe80270d7400982c7001e092c00880df002f0014135801590621e22009c2c707e60452007c011002e00cc01d82c106ba0b1c1f983ed044a003c0098015022a0014157816b084a078c1f6841f009a044402f89e501e2148c14b82f5089600240fa891080bf00340e480be809b077c47c403b82fa005a019c01702fa00cc00b82c106ba0b1c112800f002a00144ad82af038a23e40ea845907d2115c060890f019a0a72019c017003700340be817303a100664a882451271005e00b80110286001400680d30fe205b4197851711f2075c4e881eb009a09ac4aa40178022005c5348143000a0abc006851711f2006400f81ad058e00ec1618093021e27bc3f8860700c602d200cc017001a145c00f88f9000a06b408787f113be08ec4dc832f01a204340c185631022097200bc0050fe2277c4dc813104d62092002c0190556001400b8033054e244c0db807902510066156801700360a9c2988142800b005c019801b055a0a9c155805f09420064002405f8556017c01982a701960aac02f800d054e006c34682ad00ed017e00682ab006a00cc00d82a70df60514030805f12f1018632a86e90e0a047c34a405f89ee049c4b786570d3e1baa00ec12712f1005e00d82ad054e0aac006809d0fda00744d9805f002e053c030868d0df50186156809d0fda0aac153801d03a601840088084803b0aac0088033054e02bc0428079003902be15580110066006c05784dd0ef6056c3cf40af813a0aac01982a7001a1a340d480ca813b128415580110066006c15682a7007a0cf413681b9125228040ad82b4800b00142e38707037100ce15582ad0066193415386c70762027433e86e0813b1b2c0068035023e2972019c01b054e0aac09980330f0601e437d4033801a0ab4019859f054e1744037899f0902175400d809d04aa139c0b7821c813b0ab4006899f0066175c0df8133054e220c059809d0a0e02ba019c133010a0ab44cf803305560a9c3f6803d0036003403c826902ae1bec06287790d5e027c089403382660d3c019899f055a006c15382ab001a02143fe80790d561abc0628779136605dc0cd80b08267267c00d82ad054e0aac0068011028604cc29880af0a2e1abc0bb81d9074e1e22057c00d0ba217542cf848102c10276057803d069d021e42e82310805006e15682a70556021c0be8141001a267c33e831708e223e40cc87f70b8a08d40fc89fb022a027416382c500361acc2e382690dc2021410841b782621502043c08702fa05ce0cc88f8810f267c156817d054e00340e8895b0fd60f3c0438173043e011c3bc419f8fd207bc3e6417f801a007c08a40cb801a00d40e180cb0de61c14375811f0932080c5128a60816304643bb832b0aea02c402940c9801a00d402580c9098a13ec0cf416d92ea145a04bc097003d04ee1ad836f0719))) (q (q (ReplayFast.packedGroup 6 0x4e50280050e5a22b4333401180061ff2005ca050dfd00060008005002602a400980110fe205140008033000a005c30f802b041e002c1d782a109221a4a009c01100261fc40a28033001a00145228019140a0014006803b075e00140a4886309ee049c1d3896f01ca0a8438040198022004c3f88145006600340028a45002e26e400c82a100521bfa00bca050023004c00280110afa005a008c0110fe2004c0a280330afa00340028a4500760ebc002800d0932297402b8203074e0de427b861512de0a84072403b8cca01fc2d240118026000400680050021004e0e687f1002604b41f7808e802f003439581c30bf500063f882a900020e2c002800d002e03e41528003040900a60018084802f00040a2838b06ee0aa41528033002e0a9415480790026000c1fb817d0f05006633187130d3e25c40a44017800a00340d5803500c2005c083805480030aa41528033000600140068019027a27ac000814500f200a43c181ab006a0184502801680530a94154807900060014006808501f1000600c813d13d60aa40198005001a00ec087813701f20aa4002803313d6043c152823f00061ddc14a811900020a0401440018ef205dc000857500b60cac0c880ee8077006409e86fa8033004c1fb8206802f02ac4b88920802715f400280170e5a00cc31d8177001a291400980190e26257c27b896f0076051434f866280770014019800d148a004c2be80170e5a18ec4af84ff09ea062c39284f709de17ec01d86c301ae198a01dc1e5022628ac062401992be13fc27a818b09f2137c28f84c9000a0a4415086ff00d60c240ae898b00ce0a2414589c7086e097a00bc005006615f4009800d148a005c150800514ba069423586530cce182418481a6802f0014019857d002600345228015800a0052009c57d000a24fc154803b07be00ec002893f05420aa40198003002e07144d98013074a0eb431f86670ac224841bb84ff048214940fb8a61141e1c8200bc005002e00ec49f82a1001a004c00c81cd0a2d00ee002893f054200cc331872d0c761c4c10d814709fe13dc361852512de263c34f825502b20c041e08724806700cc491819902f900ce0068517003e00cc49181e90afa0102019c033001a145c00f8003000a00b4150828f04aa00ec2be8013023e080c27f8525131e24b41d286628077126c24784990e5900ce28b8033013e2202019c00d0a2e007c01d8041006623ca020c005001a03742fd403b83d219c2019c00d0a2e007c019860305f217e404f83fe8067003428b801f0063003409181a5148e16a42d08303054200d2016c00504d500ae37e855e805322943ee8285110d009e006817d03a20424011c13d08210086044800500ea028c0644019874a0eb42ff872f023e02b2009c713074a1c5a007c57d0bfd001e01e817c8007001c0a0800f04e6000c0038013003201a4003817d058e075447c401988260fcc33b8019104205dc22883270ace135c010877f136a1f6a010c17708a20c9c2b284bf098600c40ad8197106d006e50285f10a5a17f2009c00702fa003c00d801312b6088447c80df0046003c154800702fa0b1c47c800503661fc406880fb0042281411c4021801e000c00382a902fa0b1c47c801b038a075422b82a108b206e401081a30282277c11d808b01e619dc2ba87da8047003c00381a300060aa40be82c711f2006c0e281d508ae256c150845903720084021802b0342014425684b313be08ec09e84d9098201cc09a808d01e61f9a009c2c102f9001e0038516801700342e9864f0db21b4425d8978800f000c002800700160ddc01e8013067a0b9c2be80168033209c0ad88a0802f003401683a508ed004e00782a1000a00340d78027083627141d7806f092e0efc2a9896f02be05143f8400b800e001400680810006003c15082a9085e0b1c0a184130a6200ac0d1802114ae014c5194007801e0aa400980d50016101c50b835b000e0ddc15080771366000c00b8019004220ac29f855101b200342f584430b461682010c81502b6223a00cc00f05420aa410b8005001a16942f485fb0ba600642f84017801e0a3415482a100ee002c2038a1700260d6c06a800713e60e0411180e70346000c00280c3002e00f409f88c5057e0b340de857d032a027c0104017801e0aa415080770016101c50b801306ee0d6c06a80070346031c0018217002e126c191853d0a7e151428a85510a0209240118443005208a41d2865a80530e9432f4023804608a44af87228047257c38c4019875a006200bc005042e003c15082a900ee004c1bb80d50016101c50b835b000e008c0d180c7002d008e33187130e3a0ec400cc06f02c5005e0018005074a015c33340138016101c50b800f13e610bc16382231346144447c400b801e0aa4005835b10261dac3f6813b0816004c10987f103ae23e2009c1690299002e00782a9001a001400580118afa1eda005c00f05520a844d981fc8007003c15082a9000a003400881b30006002c0098a45002e26cc49a894b0f7620944aa80290f6e08bc50380a0802f00340028a45054207ea009c00b000600440d9800f05420aa40068013013e16ac35789b312a9004e00881b30006004c09c800d003e002c44080e10319004e0078011000606cc15082a9058e05fc0bb81430a621e22005c00f055200440d98003085e) (ReplayFast.packedGroup 5 0x1b0437d814502a2036c2674011801e2814003849d0012003c001800b0002001437f82e70c6a10ec21a86c10202194a007c00b000e0004006801f001e127431a40038016000c0be87fc8017001c1f683d900120014006800f001608fc1528011006a012c0a484ff09ee14944b78a050e021b9c03d80e9010e194a008c3d90026004400780070002000c002800d0bf61cac03d871d004e1ff2009c00f00160a940028011074e138c456865880232814007c009000e0004002800d003e200c4ba881b0071002e0078009000a00345028011001600d4364801d0e01003e1ec81b3000200340e8800f000e0424011800d000a291450280090002052427f84c909f6131411c801b002a01ec34880130ddd00561138701002701ac07a400f800e04240048005055e1a64007847302a61fc2007c0070d321fc447c8a29012100262be8007001e002415082a9000e00040018005001a05f40e883d9021205043f588f10b8e174c36a807b0db5003e0038001000a003428b85bd12d2200a004c3ed02f9001e0038001000a003c0de80090afa1a82004c00f023e001c0098001000a00342468037002a0a84004400f80260004002800d006a0a8400789010b6616d452385b0801f003400980350542001c0008005036a003c1f585bd0b9205ec2e0400f801a004c01a82a10552001c0d989b300060014006857d001e00542e983a5125100560008005001a00fa004c3a50029001e0018009051e000400381f90c450026000800703f200340028a45002e004c01a81ab0116210c00c800500120004006850b03f201f43bc401991e600643814007800204540038013005a008448a401989961bfc49f80ec800f0a841548003000a00341478a050032001c36c86d1075a1b741d288768033000c14789b90df5001e00180071372026200bc025028200641548001002e0654001880f02b62212012c0190552000400b81950542000c37d8025100a056c0018884804b23540f981db03a623b200bc0170033004c00080050301005e0008005001a02e41508a050149004e00082730026098c002800d0172005c35281a50c91005e009800104e6098c0008005001a02e452780e28027005c002800d002606f40b285ff0c0600c44794013837a0ea40098001000a003452785bd1006160c20389f30bf6006424583a314ba15742fb8103148a149403881f30782095449581150bd2009414c829704cd006600683af0b49005e00880138026104c001817d007a04f44d2819f052a04640178776802706cc13980050026281449f4013800205f41ec800d036600140098449023a07fc27c854b08a617ec34e8a710e55)) (q (ReplayFast.packedGroup 1 0x13ec262800b02fa00d40038461002606ac04580a70dde1bec4c685730ee9004e004800f000600142be800d009600440a484f709de002c0be800703da) (ReplayFast.packedGroup 0 0x240028011001e000c2be870100021a0c006804b0292)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14662 : (runProg 6 (evenMask 217) (s14662,get4 s14662 0) p14662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h32 h44 h72 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u88 (R u72 Z389 72) 88) 104)
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u84 (R u72 Z1214 72) 84) 88)
  have u120 := (R u88 (R u84 (R u72 Z1227 72) 84) 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s14662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6974 u70 70),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u127 Z3045 127),(R Z5054 u120 120)⟩,⟨⟨(R u65 Z447 65),(R (R Z7247 u30 30) u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1941,(R u127 Z3260 127),Z5554⟩,⟨⟨(R u15 Z726 15),(R (R Z7693 u30 30) u110 110),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2358,Z3619,Z5812⟩,⟨Z1298,(R u84 Z2682 84),(R Z4062 u87 87),(R (R (R Z6729 u68 68) u70 70) u118 118)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z7027 u44 44) u70 70) u108 108) u110 110),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u106 Z1755 106),Z3106,Z5159⟩,⟨⟨Z506,(R (R (R Z7286 u44 44) u82 82) u108 108),Z506,Z506⟩,(R u104 (R u72 Z2060 72) 104),(R u127 Z3296 127),Z5583⟩,⟨⟨(R u15 Z765 15),(R (R Z7736 u44 44) u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,(R Z2477 u44 44),Z3680,Z5859⟩,⟨Z1341,(R u22 Z2766 22),(R Z4958 u87 87),(R (R Z6829 u30 30) u68 68)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7107 u30 30),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1821,(R u127 Z3152 127),(R Z5191 u120 120)⟩,⟨⟨Z565,(R Z7486 u118 118),Z565,Z565⟩,(R u106 Z2170 106),Z3417,Z5676⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z7817 u118 118),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,(R u113 Z2538 113),Z3762,(R (R (R Z6084 u44 44) u70 70) u108 108)⟩,⟨Z1410,(R (R Z2885 u24 24) u40 40),Z4983,(R (R Z6880 u68 68) u110 110)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7193 u82 82),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1899,(R (R Z3228 u110 110) u118 118),(R Z5502 u87 87)⟩,⟨⟨(R u79 Z647 79),(R (R Z7628 u110 110) u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z2240 u108 108),Z3536,(R Z5787 u120 120)⟩,⟨(R (R Z1154 u24 24) u31 31),Z2594,Z3842,(R Z6623 u118 118)⟩,⟨Z1490,(R Z2990 u42 42),Z5025,(R (R (R Z6915 u70 70) u82 82) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z6987 u30 30) u44 44) u70 70) u108 108),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u49 (R u1 Z1675 1) 49),(R u127 Z3056 127),(R Z5098 u87 87)⟩,⟨⟨Z459,(R Z7254 u82 82),Z459,Z459⟩,(R Z1948 u40 40),(R u63 Z3265 63),Z5558⟩,⟨⟨(R u15 Z732 15),(R (R Z7701 u30 30) u110 110),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2368,Z3637,Z5816⟩,⟨Z1308,(R u84 Z2689 84),(R Z4354 u87 87),(R (R Z6749 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z7031 u70 70) u110 110),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1770,(R Z3118 u108 108),Z5163⟩,⟨⟨(R u15 Z524 15),(R Z7291 u82 82),(R u15 Z524 15),(R u15 Z524 15)⟩,(R u104 (R u72 Z2069 72) 104),Z3325,Z5613⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z7761 u44 44) u108 108) u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u49 Z2514 49),Z3703,Z5865⟩,⟨Z1377,(R u22 Z2773 22),(R Z4965 u87 87),(R (R Z6836 u30 30) u68 68)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7127 u30 30),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1839 u40 40) u44 44),(R u127 Z3164 127),(R Z5430 u87 87)⟩,⟨⟨(R Z588 u44 44),(R (R (R Z7583 u30 30) u44 44) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,(R (R (R u106 Z2183 106) u108 108) u110 110),Z3456,Z5757⟩,⟨⟨Z1069,(R (R (R Z7845 u44 44) u108 108) u110 110),Z1069,Z1069⟩,(R u49 Z2544 49),Z3771,(R Z6163 u118 118)⟩,⟨(R u84 Z1429 84),(R u49 Z2932 49),Z4990,(R (R (R Z6896 u44 44) u70 70) u108 108)⟩⟩,⟨⟨⟨(R u22 Z264 22),(R (R Z7216 u30 30) u82 82),(R u22 Z264 22),(R u22 Z264 22)⟩,Z1918,(R u63 Z3237 63),Z5511⟩,⟨⟨(R u79 Z658 79),(R Z7642 u30 30),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2318,Z3553,(R Z5793 u120 120)⟩,⟨Z1262,(R u113 Z2621 113),Z3854,(R (R Z6679 u44 44) u108 108)⟩,⟨Z1532,(R u106 Z2997 106),Z5032,(R (R Z6930 u70 70) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6997 u70 70) u110 110),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u113 (R u65 Z1701 65) 113),(R u127 Z3063 127),Z5111⟩,⟨⟨(R Z484 u42 42),(R (R Z7261 u82 82) u110 110),(R Z484 u42 42),(R Z484 u42 42)⟩,Z1977,(R u63 Z3269 63),Z5573⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z7723 u30 30) u44 44) u108 108) u110 110),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3651,Z5831⟩,⟨Z1320,(R u49 Z2706 49),(R Z4906 u87 87),(R (R (R Z6760 u68 68) u82 82) u110 110)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7036 u70 70) u118 118),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1789,(R Z3122 u108 108),Z5178⟩,⟨⟨(R u79 Z544 79),(R (R Z7365 u44 44) u108 108),(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z2104 u42 42),Z3353,Z5628⟩,⟨⟨(R Z888 u20 20),(R (R (R Z7787 u44 44) u108 108) u110 110),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u113 Z2527 113),Z3739,(R Z5872 u120 120)⟩,⟨Z1393,(R u63 Z2826 63),Z4971,(R (R Z6846 u68 68) u118 118)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z7166 u44 44) u108 108),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,(R u104 Z1856 104),Z3194,(R Z5475 u87 87)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),(R Z7601 u110 110),(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,Z2189,Z3489,Z5764⟩,⟨⟨(R Z1074 u86 86),(R (R Z7849 u110 110) u118 118),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u49 Z2548 49),Z3823,(R (R (R Z6214 u44 44) u82 82) u108 108)⟩,⟨(R Z1443 u96 96),(R u113 Z2947 113),Z5013,(R (R (R Z6906 u30 30) u70 70) u82 82)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z7228 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1923,(R u127 Z3248 127),Z5519⟩,⟨⟨Z686,(R Z7658 u118 118),Z686,Z686⟩,(R Z2344 u110 110),Z3591,(R Z5804 u120 120)⟩,⟨Z1285,(R u113 Z2632 113),Z3864,(R (R Z6687 u44 44) u108 108)⟩,⟨(R (R Z1547 u86 86) u96 96),(R u106 Z3005 106),Z5043,(R (R (R Z6941 u44 44) u70 70) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7011 u44 44) u70 70) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1736 u42 42),(R Z3094 u44 44),Z5149⟩,⟨⟨(R u106 Z500 106),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u106 Z500 106),(R u106 Z500 106)⟩,(R u104 Z2006 104),(R u63 (R u32 Z3273 32) 63),Z5579⟩,⟨⟨(R u15 Z759 15),(R (R Z7727 u30 30) u110 110),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u127 (R u79 Z2443 79) 127),Z3665,(R Z5836 u120 120)⟩,⟨Z1327,(R u113 Z2744 113),Z4917,(R (R Z6814 u68 68) u110 110)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7050 u82 82),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1814,(R u63 Z3127 63),Z5186⟩,⟨⟨(R u79 Z555 79),(R (R (R Z7439 u30 30) u44 44) u108 108),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u106 Z2110 106),Z3373,Z5648⟩,⟨⟨(R u84 Z952 84),(R (R Z7792 u110 110) u118 118),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u113 Z2533 113),Z3756,(R (R (R Z6011 u44 44) u68 68) u108 108)⟩,⟨(R u32 Z1401 32),Z2870,Z4978,(R (R (R Z6875 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R (R Z7183 u44 44) u82 82) u108 108),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,Z1893,Z3216,(R Z5484 u87 87)⟩,⟨⟨(R u15 Z622 15),(R (R Z7624 u44 44) u108 108),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2235,Z3498,(R Z5783 u120 120)⟩,⟨(R u22 Z1086 22),(R u113 Z2569 113),Z3829,(R Z6563 u118 118)⟩,⟨Z1479,Z2965,Z5020,(R (R Z6911 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z7238 u30 30) u82 82),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1931,(R u127 Z3253 127),Z5547⟩,⟨⟨Z703,(R (R Z7681 u44 44) u108 108),Z703,Z703⟩,Z2351,Z3615,(R Z5808 u120 120)⟩,⟨Z1290,Z2664,Z3875,(R (R Z6716 u68 68) u70 70)⟩,⟨(R (R Z1552 u86 86) u96 96),Z3013,(R Z5048 u120 120),(R (R Z6969 u70 70) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z6977 u44 44) u70 70) u108 108),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R u127 Z3049 127),(R Z5055 u120 120)⟩,⟨⟨(R u65 Z449 65),(R Z7249 u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1942,(R u127 Z3261 127),Z5555⟩,⟨⟨(R u15 Z728 15),(R Z7694 u30 30),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2362,Z3620,Z5813⟩,⟨Z1302,(R u84 Z2683 84),Z4106,(R (R Z6731 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z7028 u44 44) u70 70) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u106 Z1756 106),Z3108,Z5160⟩,⟨⟨Z512,(R (R Z7287 u82 82) u110 110),Z512,Z512⟩,(R u104 Z2061 104),(R (R Z3316 u96 96) u120 120),(R Z5584 u120 120)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z7744 u110 110),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,(R (R Z2479 u40 40) u44 44),Z3683,(R Z5861 u120 120)⟩,⟨(R Z1364 u31 31),Z2767,(R Z4960 u87 87),(R (R Z6830 u30 30) u68 68)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z7123 u30 30) u44 44) u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1822,(R u127 Z3153 127),(R Z5421 u87 87)⟩,⟨⟨Z573,(R Z7567 u30 30),Z573,Z573⟩,(R u106 Z2171 106),Z3418,(R Z5702 u120 120)⟩,⟨⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R (R (R Z7835 u44 44) u108 108) u118 118),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,(R u113 Z2540 113),Z3763,(R Z6103 u82 82)⟩,⟨(R u32 Z1413 32),Z2912,Z4987,(R (R Z6883 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1906,(R (R Z3229 u110 110) u118 118),(R (R Z5503 u87 87) u120 120)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z7638 u30 30) u44 44) u108 108),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2241,Z3538,Z5790⟩,⟨Z1238,(R u49 Z2597 49),Z3847,(R (R Z6655 u44 44) u108 108)⟩,⟨Z1496,(R Z2991 u42 42),(R Z5026 u120 120),(R (R Z6916 u70 70) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z6990 u30 30) u70 70) u118 118),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u49 (R u1 Z1678 1) 49),(R u127 Z3057 127),Z5102⟩,⟨⟨Z471,(R (R Z7255 u82 82) u118 118),Z471,Z471⟩,(R Z1950 u40 40),(R u63 Z3266 63),Z5562⟩,⟨⟨(R u15 Z735 15),(R Z7702 u30 30),(R u15 Z735 15),(R u15 Z735 15)⟩,(R Z2369 u42 42),Z3641,Z5823⟩,⟨Z1315,(R u84 Z2693 84),Z4605,(R (R Z6752 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z7032 u70 70) u110 110) u118 118),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1786,Z3119,Z5164⟩,⟨⟨(R u15 Z531 15),(R (R Z7292 u82 82) u118 118),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u104 (R u72 Z2071 72) 104),Z3326,Z5615⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z7764 u110 110) u118 118),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u49 Z2524 49),Z3704,(R Z5869 u120 120)⟩,⟨Z1389,Z2806,Z4966,(R (R (R Z6837 u30 30) u68 68) u118 118)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7143 u118 118),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u104 Z1845 104),(R u127 Z3165 127),(R Z5441 u87 87)⟩,⟨⟨(R Z590 u44 44),(R (R Z7584 u30 30) u110 110),(R Z590 u44 44),(R Z590 u44 44)⟩,(R (R (R u106 Z2184 106) u108 108) u110 110),Z3460,(R Z5758 u120 120)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R (R (R Z7846 u44 44) u108 108) u118 118),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,(R u49 Z2545 49),Z3773,(R Z6175 u82 82)⟩,⟨(R u84 Z1434 84),(R u113 Z2940 113),Z4998,(R (R Z6899 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u22 Z267 22),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u22 Z267 22),(R u22 Z267 22)⟩,Z1919,(R u63 Z3238 63),Z5512⟩,⟨⟨(R u79 Z659 79),Z7644,(R u79 Z659 79),(R u79 Z659 79)⟩,Z2319,Z3560,Z5794⟩,⟨Z1268,(R u113 Z2622 113),Z3860,(R (R (R Z6682 u44 44) u108 108) u118 118)⟩,⟨Z1533,Z3002,(R Z5033 u120 120),(R Z6934 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6999 u70 70) u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u113 (R u65 Z1704 65) 113),Z3071,Z5113⟩,⟨⟨(R u106 Z489 106),(R (R Z7263 u82 82) u118 118),(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z2001 u40 40),(R u63 Z3270 63),(R Z5574 u120 120)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z7724 u30 30) u44 44) u108 108),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u63 (R u15 Z2420 15) 63),Z3652,(R Z5832 u120 120)⟩,⟨Z1321,(R u113 Z2738 113),Z4907,(R (R (R Z6762 u68 68) u82 82) u118 118)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7038 u82 82),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1808,(R Z3123 u108 108),Z5179⟩,⟨⟨(R u79 Z545 79),(R Z7368 u118 118),(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z2105 u42 42),Z3355,Z5630⟩,⟨⟨Z917,(R (R Z7788 u44 44) u108 108),Z917,Z917⟩,(R u113 Z2529 113),Z3742,(R Z5959 u68 68)⟩,⟨Z1394,(R u127 Z2846 127),Z4975,(R (R (R Z6851 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z7168 u110 110) u118 118),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R (R Z1868 u68 68) u108 108),(R Z3199 u30 30),(R Z5477 u87 87)⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),(R Z7610 u118 118),(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,(R Z2212 u44 44),Z3493,Z5774⟩,⟨⟨(R Z1075 u87 87),(R Z7850 u110 110),(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R u49 Z2549 49),Z3826,(R (R (R Z6216 u44 44) u82 82) u108 108)⟩,⟨Z1447,(R u113 Z2953 113),Z5017,(R (R Z6907 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z7229 u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1924,(R u127 Z3249 127),Z5542⟩,⟨⟨Z689,(R Z7665 u118 118),Z689,Z689⟩,(R Z2345 u110 110),Z3594,Z5805⟩,⟨Z1286,(R u113 Z2634 113),Z3866,(R (R Z6695 u110 110) u118 118)⟩,⟨(R (R Z1548 u86 86) u96 96),(R u106 Z3007 106),(R Z5044 u120 120),(R Z6943 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7012 u70 70) u110 110),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1737 u42 42),(R Z3096 u44 44),Z5151⟩,⟨⟨(R u106 Z501 106),(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),(R u106 Z501 106),(R u106 Z501 106)⟩,(R u104 Z2009 104),(R u63 (R u32 Z3274 32) 63),Z5580⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R (R Z7728 u30 30) u110 110) u118 118),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,(R u127 (R u79 Z2446 79) 127),Z3666,Z5853⟩,⟨Z1333,(R u113 Z2745 113),Z4919,(R (R Z6816 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7051 u82 82) u118 118),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1815,(R u63 Z3128 63),(R Z5187 u120 120)⟩,⟨⟨(R u79 Z556 79),(R Z7451 u118 118),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u106 Z2113 106),Z3375,Z5649⟩,⟨⟨(R Z969 u87 87),(R Z7793 u110 110),(R Z969 u87 87),(R Z969 u87 87)⟩,(R u113 Z2534 113),Z3759,(R Z6019 u68 68)⟩,⟨Z1404,(R (R Z2882 u24 24) u40 40),Z4979,(R (R (R (R Z6876 u44 44) u68 68) u108 108) u118 118)⟩⟩,⟨⟨⟨Z194,(R (R Z7186 u82 82) u118 118),Z194,Z194⟩,Z1894,(R (R Z3224 u110 110) u118 118),(R Z5487 u87 87)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z7625 u44 44) u108 108) u118 118),(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z2236 u108 108),Z3500,Z5784⟩,⟨(R u22 Z1095 22),(R u113 Z2570 113),Z3830,(R (R Z6583 u44 44) u108 108)⟩,⟨Z1481,Z2978,Z5021,(R (R (R (R Z6912 u44 44) u70 70) u82 82) u108 108)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R (R (R Z7243 u30 30) u44 44) u82 82) u108 108),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1932,(R u127 Z3254 127),(R Z5548 u120 120)⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),(R Z7688 u30 30),(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,Z2352,Z3616,Z5809⟩,⟨Z1292,(R Z2669 u20 20),Z3880,(R (R Z6719 u68 68) u70 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R u63 Z3024 63),(R Z5051 u120 120),(R (R Z6971 u30 30) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6979 u70 70),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u127 Z3050 127),Z5056⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1943,(R u127 Z3263 127),(R Z5556 u120 120)⟩,⟨⟨(R u15 Z730 15),(R (R Z7695 u30 30) u118 118),(R u15 Z730 15),(R u15 Z730 15)⟩,Z2363,Z3632,(R Z5814 u120 120)⟩,⟨Z1303,Z2687,(R Z4130 u87 87),(R (R Z6746 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z7029 u44 44) u70 70) u108 108) u118 118),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1761,Z3110,Z5161⟩,⟨⟨(R u15 Z518 15),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u104 (R u72 Z2063 72) 104),Z3320,(R Z5585 u120 120)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7746 u118 118),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R (R (R Z2503 u80 80) u108 108) u110 110),Z3686,(R Z5863 u120 120)⟩,⟨(R Z1366 u31 31),(R u22 Z2768 22),(R Z4962 u87 87),(R (R (R (R Z6834 u30 30) u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7124 u30 30) u110 110),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1828,(R u127 Z3154 127),(R Z5427 u87 87)⟩,⟨⟨Z579,(R (R Z7573 u44 44) u108 108),Z579,Z579⟩,(R u106 Z2172 106),Z3434,Z5703⟩,⟨⟨Z1023,(R (R (R Z7843 u44 44) u108 108) u110 110),Z1023,Z1023⟩,(R u49 Z2542 49),Z3764,Z6139⟩,⟨(R u84 Z1422 84),(R u49 Z2920 49),(R Z4988 u120 120),(R (R Z6884 u70 70) u82 82)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z7199 u82 82),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,Z1911,(R u63 Z3234 63),(R Z5504 u87 87)⟩,⟨⟨(R u79 Z656 79),(R (R Z7639 u30 30) u110 110),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2300,Z3540,Z5791⟩,⟨Z1239,(R u49 Z2598 49),Z3848,(R Z6659 u110 110)⟩,⟨Z1497,Z2992,Z5027,(R Z6917 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6993 u70 70),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u49 (R u1 Z1679 1) 49),(R u127 Z3061 127),Z5106⟩,⟨⟨(R Z481 u42 42),(R Z7256 u82 82),(R Z481 u42 42),(R Z481 u42 42)⟩,(R u104 Z1951 104),(R u63 Z3267 63),(R Z5563 u120 120)⟩,⟨⟨(R u15 Z737 15),(R (R Z7708 u30 30) u110 110),(R u15 Z737 15),(R u15 Z737 15)⟩,(R Z2370 u42 42),Z3647,Z5824⟩,⟨Z1317,(R Z2694 u120 120),Z4606,(R (R Z6754 u68 68) u82 82)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z7033 u70 70) u110 110),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1787,(R Z3120 u108 108),Z5166⟩,⟨⟨(R u79 Z539 79),(R Z7305 u118 118),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u104 (R u72 Z2074 72) 104),Z3351,Z5621⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z7766 u118 118),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u113 Z2525 113),Z3719,(R Z5870 u120 120)⟩,⟨Z1390,(R u63 Z2814 63),Z4969,(R Z6840 u68 68)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7164 u44 44) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1847,(R u127 Z3166 127),(R Z5464 u87 87)⟩,⟨⟨Z594,(R Z7587 u30 30),Z594,Z594⟩,(R (R (R u106 Z2185 106) u108 108) u110 110),Z3465,Z5759⟩,⟨⟨(R (R Z1071 u86 86) u87 87),(R (R Z7847 u44 44) u108 108),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,(R u49 Z2546 49),Z3794,(R Z6195 u82 82)⟩,⟨(R u84 Z1435 84),(R u113 Z2943 113),Z5000,(R (R Z6901 u70 70) u82 82)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R Z7224 u82 82),(R Z269 u8 8),(R Z269 u8 8)⟩,Z1920,(R u63 Z3241 63),Z5517⟩,⟨⟨(R u79 Z660 79),(R Z7648 u110 110),(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z2342 u110 110),Z3575,Z5802⟩,⟨Z1282,(R u113 Z2623 113),Z3861,(R (R (R Z6683 u44 44) u108 108) u118 118)⟩,⟨Z1536,(R u106 Z3003 106),Z5034,(R Z6936 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z7004 u44 44) u70 70) u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u113 (R u65 Z1705 65) 113),Z3086,Z5125⟩,⟨⟨(R u106 Z492 106),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z2002 u40 40),(R u63 (R u32 Z3271 32) 63),Z5575⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z7725 u30 30) u44 44) u108 108) u118 118),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u63 (R u15 Z2421 15) 63),Z3654,Z5833⟩,⟨Z1324,(R u113 Z2739 113),Z4908,(R (R Z6791 u68 68) u118 118)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7042 u30 30) u82 82),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1812,Z3124,Z5183⟩,⟨⟨(R u79 Z550 79),(R (R (R Z7390 u44 44) u108 108) u118 118),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z2107 u42 42),Z3357,Z5643⟩,⟨⟨(R Z941 u20 20),(R (R (R Z7789 u44 44) u108 108) u118 118),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u113 Z2530 113),Z3745,(R Z5995 u68 68)⟩,⟨(R u32 Z1395 32),(R u127 Z2849 127),(R Z4976 u120 120),(R (R (R Z6858 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z7170 u118 118),(R Z165 u20 20),(R Z165 u20 20)⟩,Z1871,(R Z3201 u30 30),(R (R Z5478 u87 87) u120 120)⟩,⟨⟨(R u15 Z620 15),(R (R Z7618 u44 44) u108 108),(R u15 Z620 15),(R u15 Z620 15)⟩,(R Z2214 u44 44),Z3495,Z5775⟩,⟨⟨(R u22 Z1082 22),(R Z7852 u118 118),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u49 Z2550 49),Z3827,(R (R Z6219 u82 82) u110 110)⟩,⟨(R (R Z1471 u30 30) u31 31),(R u113 Z2956 113),(R Z5018 u120 120),(R (R Z6908 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1929,(R u127 Z3250 127),Z5543⟩,⟨⟨(R Z692 u30 30),(R (R (R Z7678 u44 44) u108 108) u110 110),(R Z692 u30 30),(R Z692 u30 30)⟩,Z2347,Z3613,Z5806⟩,⟨Z1287,(R u113 Z2636 113),Z3868,(R (R Z6713 u68 68) u70 70)⟩,⟨(R Z1549 u96 96),(R u106 Z3008 106),Z5046,(R (R (R Z6966 u44 44) u70 70) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7014 u70 70) u118 118),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u106 Z1749 106),Z3099,Z5152⟩,⟨⟨(R u106 Z503 106),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z2029 u71 71),(R u127 Z3291 127),(R Z5581 u120 120)⟩,⟨⟨(R u15 Z762 15),(R (R Z7729 u30 30) u110 110),(R u15 Z762 15),(R u15 Z762 15)⟩,(R u127 (R u79 Z2447 79) 127),Z3668,(R Z5857 u120 120)⟩,⟨(R Z1338 u82 82),(R Z2750 u118 118),(R Z4953 u87 87),(R Z6817 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),(R Z7080 u118 118),(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,Z1817,(R u63 Z3140 63),Z5188⟩,⟨⟨(R u79 Z557 79),(R Z7459 u118 118),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u106 Z2115 106),Z3376,(R Z5650 u120 120)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R (R Z7810 u44 44) u108 108) u118 118),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,(R u113 Z2535 113),Z3760,(R (R (R Z6082 u44 44) u70 70) u108 108)⟩,⟨(R u32 Z1406 32),(R (R Z2883 u24 24) u40 40),Z4981,(R (R (R Z6877 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7190 u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,Z1896,(R Z3225 u118 118),(R Z5495 u87 87)⟩,⟨⟨(R u79 Z645 79),(R (R Z7626 u44 44) u108 108),(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z2237 u108 108),Z3505,Z5785⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R u113 Z2575 113),Z3831,(R (R Z6611 u44 44) u108 108)⟩,⟨Z1482,(R Z2986 u42 42),Z5023,(R (R (R Z6913 u70 70) u82 82) u110 110)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R (R (R Z7244 u30 30) u82 82) u110 110),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1933,(R u127 Z3257 127),Z5549⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),(R Z7689 u30 30),(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,Z2356,Z3617,Z5810⟩,⟨Z1296,(R Z2671 u20 20),Z3881,(R (R Z6721 u68 68) u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R u63 Z3025 63),Z5052,(R Z6972 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6980 u70 70) u118 118),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u49 (R u1 Z1669 1) 49),(R u127 Z3051 127),(R Z5094 u87 87)⟩,⟨⟨(R u65 Z452 65),(R (R Z7253 u82 82) u110 110),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1944,Z3264,Z5557⟩,⟨⟨(R u15 Z731 15),(R Z7696 u30 30),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2364,Z3633,(R Z5815 u120 120)⟩,⟨Z1304,(R u84 Z2688 84),(R Z4334 u87 87),(R Z6747 u68 68)⟩⟩,⟨⟨⟨Z35,(R (R (R Z7030 u44 44) u70 70) u108 108),Z35,Z35⟩,Z1765,Z3115,(R Z5162 u120 120)⟩,⟨⟨(R u15 Z519 15),(R (R Z7290 u82 82) u118 118),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u104 (R u72 Z2065 72) 104),Z3324,Z5596⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7760 u44 44) u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u49 Z2511 49),Z3701,Z5864⟩,⟨Z1370,(R u22 Z2769 22),(R Z4964 u87 87),(R (R (R Z6835 u30 30) u68 68) u110 110)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7126 u30 30) u118 118),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1834,(R u127 Z3162 127),(R (R Z5428 u87 87) u120 120)⟩,⟨⟨Z582,(R Z7578 u30 30),Z582,Z582⟩,(R u106 Z2182 106),Z3437,Z5753⟩,⟨⟨(R u22 Z1025 22),(R (R (R (R Z7844 u44 44) u108 108) u110 110) u118 118),(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u49 Z2543 49),Z3769,(R (R Z6151 u44 44) u108 108)⟩,⟨(R u84 Z1428 84),(R u49 Z2921 49),Z4989,(R Z6886 u70 70)⟩⟩,⟨⟨⟨Z256,(R Z7201 u82 82),Z256,Z256⟩,Z1912,(R u63 Z3235 63),(R Z5505 u87 87)⟩,⟨⟨(R u79 Z657 79),(R (R Z7641 u30 30) u118 118),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2314,Z3542,Z5792⟩,⟨Z1260,(R u49 Z2610 49),Z3849,(R (R (R Z6675 u44 44) u108 108) u110 110)⟩,⟨Z1499,(R u106 Z2994 106),Z5028,(R (R (R Z6927 u44 44) u70 70) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z6996 u44 44) u70 70) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u113 (R u65 Z1695 65) 113),(R u127 Z3062 127),Z5110⟩,⟨⟨(R Z483 u42 42),(R (R (R Z7260 u44 44) u82 82) u108 108),(R Z483 u42 42),(R Z483 u42 42)⟩,(R (R (R Z1975 u70 70) u110 110) u118 118),(R u63 (R u32 Z3268 32) 63),Z5564⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z7710 u30 30) u118 118),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,(R u63 (R u15 Z2411 15) 63),Z3649,Z5828⟩,⟨Z1318,Z2700,Z4607,(R (R (R (R Z6759 u44 44) u68 68) u82 82) u108 108)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7034 u70 70) u118 118),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1788,(R Z3121 u108 108),Z5168⟩,⟨⟨(R u79 Z543 79),(R (R Z7351 u30 30) u118 118),(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R u104 Z2077 104) u120 120),Z3352,Z5623⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z7768 u118 118),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u113 Z2526 113),Z3735,Z5871⟩,⟨Z1392,(R u63 Z2815 63),Z4970,(R (R (R Z6843 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R (R Z7165 u44 44) u108 108) u118 118),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,(R u104 Z1850 104),Z3177,(R Z5469 u87 87)⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z7600 u44 44) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,(R (R (R u106 Z2188 106) u108 108) u110 110),Z3488,Z5760⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R (R (R Z7848 u44 44) u108 108) u118 118),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,(R u49 Z2547 49),Z3799,(R Z6203 u82 82)⟩,⟨(R u84 Z1440 84),(R u113 Z2946 113),Z5012,(R (R Z6905 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z7227 u30 30) u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1922,(R u63 (R Z3247 u31 31) 63),(R Z5518 u120 120)⟩,⟨⟨Z671,(R Z7650 u118 118),Z671,Z671⟩,(R Z2343 u110 110),Z3589,Z5803⟩,⟨Z1283,(R u113 Z2624 113),Z3863,(R (R (R Z6684 u44 44) u108 108) u118 118)⟩,⟨Z1545,Z3004,Z5035,(R Z6937 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7007 u70 70) u118 118),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1712,Z3093,Z5148⟩,⟨⟨(R u106 Z498 106),(R (R Z7270 u82 82) u118 118),(R u106 Z498 106),(R u106 Z498 106)⟩,(R u104 Z2004 104),(R u63 Z3272 63),Z5577⟩,⟨⟨(R (R u79 (R Z757 u71 71) 79) u80 80),(R (R (R Z7726 u30 30) u44 44) u108 108),(R (R u79 (R Z757 u71 71) 79) u80 80),(R (R u79 (R Z757 u71 71) 79) u80 80)⟩,(R u127 (R u79 Z2437 79) 127),Z3661,Z5834⟩,⟨Z1326,(R u113 Z2743 113),Z4912,(R (R (R Z6813 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1813,(R u63 Z3126 63),(R Z5184 u120 120)⟩,⟨⟨(R u79 Z551 79),(R Z7432 u118 118),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z2108 u42 42),Z3359,(R Z5647 u120 120)⟩,⟨⟨(R u84 Z951 84),(R (R Z7790 u44 44) u108 108),(R u84 Z951 84),(R u84 Z951 84)⟩,(R u113 Z2531 113),Z3746,(R Z6007 u68 68)⟩,⟨(R u32 Z1400 32),(R (R Z2855 u87 87) u120 120),Z4977,(R (R (R (R Z6874 u44 44) u68 68) u108 108) u110 110)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z7173 u82 82),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,Z1873,Z3210,(R Z5479 u87 87)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z7623 u44 44) u108 108) u110 110),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2230,Z3496,Z5779⟩,⟨(R u22 Z1083 22),(R u49 Z2551 49),Z3828,(R Z6335 u110 110)⟩,⟨Z1478,(R u113 Z2958 113),Z5019,(R (R Z6909 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z7236 u82 82) u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1930,(R u127 Z3252 127),Z5546⟩,⟨⟨(R Z695 u30 30),(R (R (R Z7680 u44 44) u108 108) u118 118),(R Z695 u30 30),(R Z695 u30 30)⟩,Z2350,Z3614,Z5807⟩,⟨Z1288,Z2647,Z3874,(R (R (R Z6714 u68 68) u70 70) u82 82)⟩,⟨(R (R Z1550 u86 86) u96 96),(R u106 Z3010 106),Z5047,(R (R Z6967 u70 70) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z7022 u44 44) u70 70) u108 108),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u106 Z1753 106),Z3101,Z5153⟩,⟨⟨(R u106 Z504 106),(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),(R u106 Z504 106),(R u106 Z504 106)⟩,(R u104 Z2058 104),(R u127 Z3293 127),Z5582⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z7730 u30 30) u118 118),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,Z2454,Z3677,Z5858⟩,⟨(R Z1340 u82 82),(R u22 Z2757 22),(R Z4956 u87 87),(R (R Z6827 u68 68) u118 118)⟩⟩,⟨⟨⟨Z88,(R (R Z7102 u44 44) u108 108),Z88,Z88⟩,Z1818,(R u127 Z3151 127),Z5189⟩,⟨⟨Z562,(R (R (R Z7481 u44 44) u108 108) u118 118),Z562,Z562⟩,Z2135,Z3378,Z5668⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R Z7813 u110 110) u118 118),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R u113 Z2536 113),Z3761,(R (R (R Z6083 u44 44) u70 70) u108 108)⟩,⟨(R u32 Z1407 32),(R (R Z2884 u24 24) u40 40),Z4982,(R (R (R Z6879 u68 68) u110 110) u118 118)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7192 u82 82),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1897,(R (R Z3227 u110 110) u118 118),(R Z5498 u87 87)⟩,⟨⟨(R u79 Z646 79),(R Z7627 u110 110),(R u79 Z646 79),(R u79 Z646 79)⟩,(R Z2238 u108 108),Z3528,(R Z5786 u120 120)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z2593 u82 82) u118 118),Z3832,(R Z6615 u110 110)⟩,⟨Z1483,(R Z2988 u42 42),Z5024,(R (R Z6914 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R (R (R Z7246 u30 30) u82 82) u118 118),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1934,(R u127 Z3259 127),Z5550⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z7692 u30 30) u44 44) u108 108),(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,Z2357,Z3618,(R Z5811 u120 120)⟩,⟨Z1297,Z2681,Z3884,(R (R (R (R Z6726 u44 44) u68 68) u70 70) u108 108)⟩,⟨(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),(R u63 Z3037 63),Z5053,(R Z6973 u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14662 ok14662)
