import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s39785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 936849882931986480) (lf 57349)) (node (lf 96218610196615) (lf 10469621788) (lf 96218610196615) (lf 96218610196615)) (node (lf 5033730061) (lf 122608834625599) (lf 5033730061) (lf 5033730061)) (node (lf 1080992019110461608) (lf 6936804508817045258248) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5033517067) (lf 3490135) (lf 1098976173398786098) (lf 5033517067)) (node (lf 12617883818) (lf 7896161319033439420456) (lf 12617883818) (lf 12617883818)) (node (lf 51132995625029) (lf 122605479002132) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 891806189405683724) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931262867980292) (lf 11543273516) (lf 8560226106682844512324) (lf 10182836931262867980292)) (node (lf 93696104730989123407855654) (lf 123156980039726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855819) (lf 1004406082942500914) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712114409) (lf 120953527566348) (lf 16712114409) (lf 16712114409))) (node (node (lf 121508719730843) (lf 9664102416) (lf 121508719730843) (lf 121508719730843)) (node (lf 1135011022429847708) (lf 131953878499386) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 843877) (lf 1099000918718709842) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 882796790993518630) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1089541) (lf 3162419) (lf 945863679390810160) (lf 1089541)) (node (lf 57728185999399) (lf 9298140883638609985564) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 882810539452432392) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742765) (lf 7674728314962298044424) (lf 7315742765) (lf 7315742765))) (node (node (lf 5301739535) (lf 3195235) (lf 9002902921859335503928) (lf 5301739535)) (node (lf 26941189365777) (lf 954857684640104492) (lf 26941189365777) (lf 26941189365777)) (node (lf 16443416787) (lf 122606686961702) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028083) (lf 882803388063301644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1499287) (lf 1597512) (lf 936857581392625734) (lf 1499287)) (node (lf 1515577) (lf 1080963973643681844) (lf 1515577) (lf 1515577)) (node (lf 6241869853) (lf 909832140437930040) (lf 6241869853) (lf 6241869853)) (node (lf 16980599019) (lf 945837291111579668) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 119856431841296) (lf 188431) (lf 188431)) (node (lf 1613893) (lf 15033172046) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 846751500762972168) (lf 1876069) (lf 1876069)) (node (lf 17249050865) (lf 7748515307749944885286) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 114356457701424) (lf 4764803079)) (node (lf 15637749897) (lf 8264925063722461151272) (lf 15637749897) (lf 15637749897)) (node (lf 6510223377) (lf 105014769303564) (lf 6510223377) (lf 6510223377)) (node (lf 16040911023) (lf 8117513223126915891208) (lf 16040911023) (lf 16040911023))) (node (node (lf 82209907356971112272592904) (lf 3277173) (lf 8117450201319434911804) (lf 82209907356971112272592904)) (node (lf 32439284441139) (lf 138550008840236) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 105014501408806) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 891816085010481164) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319049) (lf 123158389325902) (lf 1098989367538319434) (lf 1319049)) (node (lf 94905178124558541550600218) (lf 123151745351732) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733455517) (lf 1004413780731969604) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852675792889672658288700) (lf 7231970434992514236436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826959) (lf 9150539902853831098384) (lf 1826959) (lf 1826959)) (node (lf 126458200121538) (lf 131956025983066) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047274567) (lf 666607518889443336) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 882798990016774186) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9740061023700435124228) (lf 3391821) (lf 9002857882564526833714) (lf 9740061023700435124228)) (node (lf 1053937981860438154) (lf 116559507521576) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 50033618214931) (lf 114355585286156) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153054011731804368) (lf 990873288056143884) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570453523) (lf 3506557) (lf 9003056046445689634876) (lf 5570453523)) (node (lf 64325255864371) (lf 9298239971626505338924) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711950549) (lf 122607492284464) (lf 16711950549) (lf 16711950549)) (node (lf 66528306077753) (lf 936857579513495564) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 8855193839290336739344) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504349) (lf 12214452278) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843423) (lf 1004423676470984774) (lf 1843423) (lf 1843423)) (node (lf 1153060609204125884) (lf 909808495837659156) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 15369347241) (lf 9297915703657241051164) (lf 15369347241) (lf 15369347241)) (node (lf 12101532530700077023240) (lf 1117015860944044104) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 66528037642313) (lf 828737101985349640) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326229) (lf 882798992701292586) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 1098979471933243440) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 123155772080156) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241787973) (lf 1004384089891045384) (lf 6241787973) (lf 6241787973)) (node (lf 1925227) (lf 8560117987306438590472) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 3440987) (lf 9002857885863061717048) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 9298113868637915480104) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 1004406080929234964) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 1098971775351734284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840616371454885892) (lf 13087653934) (lf 8560235113882099269700) (lf 83418980840616371454885892)) (node (lf 101717107957927) (lf 95662746697774) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 1004411580500721714) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956185273) (lf 134148204101644) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 846764701413228692) (lf 1080943082922737680) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 516143) (lf 8855419042361449857082) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 122610311331932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 1098969576328527910) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 1098986069003108400) (lf 1409392645)) (node (lf 57727649128457) (lf 774711498374479912) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583965263) (lf 1004413776705437704) (lf 7583965263) (lf 7583965263)) (node (lf 8389501029) (lf 882780301003620360) (lf 8389501029) (lf 8389501029))) (node (node (lf 11745239183) (lf 3211625) (lf 8560226100085774745656) (lf 11745239183)) (node (lf 62125695688721) (lf 8264961094718503436332) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470319253) (lf 1004403883113906214) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028053) (lf 97863783038988) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159239) (lf 14228676692) (lf 990900776921169990) (lf 12282159239)) (node (lf 66524279119913) (lf 1135009369000722484) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555767837) (lf 122607895412792) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 1098959680723877908) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319063) (lf 138548129792016) (lf 1319063) (lf 1319063)) (node (lf 116561454579844) (lf 117661971955796) (lf 116561454579844) (lf 116561454579844)) (node (lf 7852630117) (lf 936823494652559368) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 8560181054193896308774) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 1098993765584617520) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 92364211650600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843385361) (lf 105015306240012) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 9003001974662858768392) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82209907429036952849055752) (lf 3408249) (lf 7674737350748855124028) (lf 82209907429036952849055752)) (node (lf 92487031319405306755432466) (lf 1116987273641525292) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248573974) (lf 122606955397162) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130791) (lf 990895278289027084) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 6715317483540607893520) (lf 1044949470007853136) (lf 1269787)) (node (lf 103916399583387) (lf 131948912164916) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218653) (lf 1004418178778546244) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245789) (lf 7305793440084505690132) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6509830173) (lf 9298140877041540218896) (lf 6509830173) (lf 6509830173)) (node (lf 44535120453701) (lf 136354475212896) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 7231871349203642138632) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 1098971775351783466) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152083120300038) (lf 3457359) (lf 7748515314347014651954) (lf 9740205152083120300038)) (node (lf 33538393350187) (lf 131952670539816) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605361361107) (lf 120952655151116) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731804368) (lf 91262686642188) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161191059) (lf 3408255) (lf 7748524331441874059332) (lf 14161191059)) (node (lf 33538930286613) (lf 1008901980485484590) (lf 33538930286613) (lf 33538930286613)) (node (lf 136354475983060) (lf 122608163455024) (lf 136354475983060) (lf 136354475983060)) (node (lf 13872496543863466164280) (lf 936859778536783884) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18143888187405) (lf 774698305577123856) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860061) (lf 123157516910646) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695248) (lf 1004423676739420234) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1007735) (lf 9002947938064399990804) (lf 1007735) (lf 1007735))) (node (node (lf 15302230184) (lf 95667980976156) (lf 15302230184) (lf 15302230184)) (node (lf 7181295691) (lf 1117015860944044110) (lf 7181295691) (lf 7181295691)) (node (lf 108807751488355205487820872) (lf 909801896485978120) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3473693) (lf 990885383758381098) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3359023) (lf 936852081955274800) (lf 1597573)) (node (lf 1035923583082487942) (lf 954848888547246108) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6241787917) (lf 1004396184519131144) (lf 6241787917) (lf 6241787917)) (node (lf 8255266891) (lf 7305757404690416893960) (lf 8255266891) (lf 8255266891))) (node (node (lf 1946263563) (lf 3375457) (lf 7748515317645549535288) (lf 1946263563)) (node (lf 131403384971431) (lf 9298140890235679752232) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 1004417076045676564) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867061) (lf 107756703318028) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537312389) (lf 12214255651) (lf 990899677409542212) (lf 10537312389)) (node (lf 135802102669479) (lf 1116988373153202222) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817045) (lf 105015306715186) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056315) (lf 747678909252026388) (lf 2056315) (lf 2056315))) (node (node (lf 990895282651873428) (lf 9150404794865009737744) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 565315) (lf 14630469704) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 134153237332076) (lf 1876163) (lf 1876163)) (node (lf 2105473) (lf 7674674288259443916838) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122437) (lf 3408183) (lf 1098987168514752560) (lf 1122437)) (node (lf 12416524455) (lf 774711499716657192) (lf 12416524455) (lf 12416524455)) (node (lf 44535523123217) (lf 105012488142856) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 8560181037701221892104) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3195245) (lf 990893080339775544) (lf 1187857)) (node (lf 62125695639569) (lf 11543314476) (lf 62125695639569) (lf 62125695639569)) (node (lf 16443416773) (lf 1004410480183771174) (lf 16443416773) (lf 16443416773)) (node (lf 1135043461982863588) (lf 891813885987192844) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237141) (lf 14631329882) (lf 1098987168515063878) (lf 1237141)) (node (lf 16711622825) (lf 14362001460) (lf 16711622825) (lf 16711622825)) (node (lf 8389369941) (lf 1004411581171810364) (lf 8389369941) (lf 8389369941)) (node (lf 9298289549712696230074) (lf 7674647256766074994708) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269911) (lf 1080943082922901520) (lf 1269911) (lf 1269911)) (node (lf 47834058006599) (lf 136353669906516) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 6124985639985762959368) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 936839989206581286) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208417415) (lf 3342661) (lf 1099005860212703280) (lf 11208417415)) (node (lf 129204361732267) (lf 100066832859176) (lf 129204361732267) (lf 129204361732267)) (node (lf 15034097808) (lf 122608163454988) (lf 15034097808) (lf 15034097808)) (node (lf 62129454063665) (lf 747678904554258444) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114358941237384) (lf 3506553) (lf 8117504244514963456060) (lf 114358941237384)) (node (lf 133603213598867) (lf 9150539918246993887276) (lf 133603213598867) (lf 133603213598867)) (node (lf 14430036119) (lf 1004406082405629994) (lf 14430036119) (lf 14430036119)) (node (lf 16577880247) (lf 891820483057057804) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107144219) (lf 6346436645261274316816) (lf 9003056058540317540434) (lf 6107144219)) (node (lf 138001260109979) (lf 1135023662652096564) (lf 138001260109979) (lf 138001260109979)) (node (lf 9298167940976811344028) (lf 1044957722250641476) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719037) (lf 8560172037099036901396) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15100813469) (lf 756690502795198492) (lf 15100813469) (lf 15100813469)) (node (lf 44535120453641) (lf 138555109113976) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 9002758780282980319240) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 7231952432688632627242) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9731907717) (lf 3391829) (lf 7674737345251296985138) (lf 9731907717)) (node (lf 59927477723179) (lf 954855485617012776) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605092909203) (lf 12818677772) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679219) (lf 936839987327189004) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 3539327) (lf 9002902928456405270596) (lf 14161240211)) (node (lf 11363716799950966136882) (lf 8855256906177794457646) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 104576584825608357357961242) (lf 122608834625584) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130805) (lf 945870276460675084) (lf 16712130805) (lf 16712130805))) (node (node (lf 85835946946058649289785356) (lf 8855211853688846254096) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570745373) (lf 1008906378532159542) (lf 68723570745373) (lf 68723570745373)) (node (lf 12987084341976450596896) (lf 1099000918181838922) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105595) (lf 9003001981259928535060) (lf 2105595) (lf 2105595))) (node (node (lf 1368103) (lf 10469408796) (lf 1368103) (lf 1368103)) (node (lf 128656485138570) (lf 9298276023513268551766) (lf 128656485138570) (lf 128656485138570)) (node (lf 132506789404841) (lf 74774038839304) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440927) (lf 846774590507466800) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3178801) (lf 1098981670956531760) (lf 1204363)) (node (lf 31339370061863) (lf 1134992876326420508) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315431437) (lf 1004400582565707784) (lf 7315431437) (lf 7315431437)) (node (lf 16846250187) (lf 846751503984590856) (lf 16846250187) (lf 16846250187))) (node (node (lf 3020136461) (lf 3490145) (lf 9002893914660080746552) (lf 3020136461)) (node (lf 1071961176664260750) (lf 95669054717996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262509879316) (lf 122605479493652) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 112434676557187077582389332) (lf 127550328537100) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1237015) (lf 12482723875) (lf 1098986069003436100) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9150593962542034059310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869909) (lf 882810542673657912) (lf 6241869909) (lf 6241869909)) (node (lf 8389615675) (lf 846758097833033748) (lf 8389615675) (lf 8389615675))) (node (node (lf 270351) (lf 9664266256) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 16912449608) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 765686706262343688) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 846767996659007526) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1613957) (lf 3359035) (lf 1098989367538040880) (lf 1613957)) (node (lf 128105521160359) (lf 8855211866882985787432) (lf 128105521160359) (lf 128105521160359)) (node (lf 6510223433) (lf 105013292728332) (lf 6510223433) (lf 6510223433)) (node (lf 16175194347) (lf 909801898767892488) (lf 16175194347) (lf 16175194347))) (node (node (lf 44533509398541) (lf 3457393) (lf 1098979471933669432) (lf 44533509398541)) (node (lf 11216124826914795126800) (lf 119858310889516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 1004418176765280294) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135043461982748884) (lf 1044936275599491084) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1319061) (lf 16912449571) (lf 8560280153176907939914) (lf 1319061)) (node (lf 67623924949019) (lf 16643981364) (lf 67623924949019) (lf 67623924949019)) (node (lf 123709890978005) (lf 1099000917242314812) (lf 123709890978005) (lf 123709890978005)) (node (lf 68727329366077) (lf 7748461254658811691028) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237135) (lf 1116971880478785552) (lf 1237135) (lf 1237135)) (node (lf 56630687948871) (lf 131955757547606) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876165) (lf 7305577260705321746440) (lf 1876165) (lf 1876165)) (node (lf 3293443) (lf 9003056034351061729318) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1122313) (lf 3424585) (lf 828760195219259442) (lf 1122313)) (node (lf 102816082649227) (lf 102265856147496) (lf 102816082649227) (lf 102816082649227)) (node (lf 131956429430928) (lf 108864469516300) (lf 131956429430928) (lf 131956429430928)) (node (lf 111225898279995991730552880) (lf 882786895388639244) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1204243) (lf 3391869) (lf 9002956967253887303740) (lf 1204243)) (node (lf 133053390676114) (lf 8855446056262632734764) (lf 133053390676114) (lf 133053390676114)) (node (lf 1761493) (lf 105014769844266) (lf 1761493) (lf 1761493)) (node (lf 9150697582724241866934) (lf 990899676335603724) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550643867) (lf 756683907067609104) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 1080987063388209204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 1098986074036666436) (lf 794719) (lf 794719)) (node (lf 1153060609606975676) (lf 7748524305053594992660) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 319523) (lf 8043537106642709839900) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 1117009263874179144) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 8560054936911655288840) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 7305793452179133595690) (lf 3522833) (lf 3522833)))) (node (node (node (lf 756683911430455428) (lf 3359063) (lf 936846586276347954) (lf 756683911430455428)) (node (lf 59926672416781) (lf 1080956277062434856) (lf 59926672416781) (lf 59926672416781)) (node (lf 8929188018558074372242) (lf 134155384815628) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846332147) (lf 93461709930508) (lf 16846332147) (lf 16846332147))) (node (node (lf 29139004465171) (lf 13087408144) (lf 909834884116725828) (lf 29139004465171)) (node (lf 11363716799950966136852) (lf 11677581358) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 138003542139091) (lf 12818677808) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130745) (lf 1098992666072973324) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127663780156267462668) (lf 7895990169053459496976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100905906333) (lf 116560715481146) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709890896033) (lf 122609506025552) (lf 123709890896033) (lf 123709890896033)) (node (lf 2105535) (lf 765703199339659302) (lf 2105535) (lf 2105535))) (node (node (lf 88859811120685952419553314) (lf 1134992876326256668) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7315529803) (lf 9298240000213807661152) (lf 7315529803) (lf 7315529803)) (node (lf 136904835899561) (lf 7305712368694143107080) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211559) (lf 97863783039024) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3506473) (lf 990893079265738800) (lf 90117)) (node (lf 127005338443943) (lf 116558702215196) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315628107) (lf 105012487356424) (lf 7315628107) (lf 7315628107)) (node (lf 1117020816129425576) (lf 7231952413996934955016) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476787339) (lf 3539287) (lf 7231970454783723536440) (lf 11476787339)) (node (lf 1433647) (lf 8265096200508301541416) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 1004400583371014164) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 936842186350477324) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981046450943836164) (lf 13087637548) (lf 936856481880997956) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 131953073193006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407790235) (lf 882810542271004722) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905641238713) (lf 1098999263142838284) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506840682645) (lf 79169669464080) (lf 121506840682645) (lf 121506840682645)) (node (lf 138551150084252) (lf 136351925076026) (lf 138551150084252) (lf 138551150084252)) (node (lf 876647) (lf 1044957723861254236) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 891803990382477350) (lf 2023663) (lf 2023663)))) (node (node (node (lf 872488965) (lf 3277107) (lf 990899676335603760) (lf 872488965)) (node (lf 57727112241161) (lf 9298167905236374257692) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 1004410478170505224) (lf 1712209) (lf 1712209)) (node (lf 8389533805) (lf 7748515291257270468616) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301985295) (lf 3309923) (lf 8117477220718175928376) (lf 5301985295)) (node (lf 62125695688749) (lf 1080958476085526572) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916693) (lf 860285396503117862) (lf 14295916693) (lf 14295916693)) (node (lf 136905641320661) (lf 891810587452260364) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1761431) (lf 1597518) (lf 9002947965552190685254) (lf 1761431)) (node (lf 31339772813353) (lf 12482723892) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 945860937456959544) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 990873288056373268) (lf 16980599003) (lf 16980599003))) (node (node (lf 778263) (lf 123154966773776) (lf 778263) (lf 778263)) (node (lf 5704851525) (lf 16107044942) (lf 5704851525) (lf 5704851525)) (node (lf 7315726437) (lf 882780298318807048) (lf 7315726437) (lf 7315726437)) (node (lf 17249050849) (lf 8560172046994641551398) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 1098992666072973360) (lf 4765048839)) (node (lf 1044936279962468488) (lf 819747494782468136) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7583965201) (lf 122606955347980) (lf 7583965201) (lf 7583965201)) (node (lf 1080995317913796782) (lf 945830695786921992) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 82209907429028706310520840) (lf 3309941) (lf 8560172059089269456956) (lf 82209907429028706310520840)) (node (lf 30240126951443) (lf 94563235069996) (lf 30240126951443) (lf 30240126951443)) (node (lf 65426781003847) (lf 122606687453222) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896983) (lf 909830483788398604) (lf 7986896983) (lf 7986896983))) (node (node (lf 1515681) (lf 1008923977362178134) (lf 8560235120479169036368) (lf 1515681)) (node (lf 103916399648939) (lf 131948912115764) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766813) (lf 936856487451033668) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672121417788) (lf 7674692292762348781588) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627507527822) (lf 9298113855443775946768) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 117661100425350) (lf 136354072559706) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047274535) (lf 9002677715489687502856) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 936842186350526506) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205138888510980100) (lf 3359055) (lf 7305793456577180106802) (lf 9740205138888510980100)) (node (lf 1053944578930204810) (lf 117659019165736) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 102158438002440724053245970) (lf 122609505796108) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541480) (lf 1044916484389896204) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10134659219) (lf 3539325) (lf 1098981670956924988) (lf 10134659219)) (node (lf 33538661834773) (lf 9298276000423524368428) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843413) (lf 105015708942384) (lf 1843413) (lf 1843413)) (node (lf 13872528070710259515496) (lf 1044943972181000204) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698111115) (lf 6420241635954756255760) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860085) (lf 116560447045686) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 108864469827654) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 9002920916466635718676) (lf 1056891) (lf 1056891))) (node (node (lf 15369314437) (lf 94568469331996) (lf 15369314437) (lf 15369314437)) (node (lf 12101532530700077006856) (lf 1135030259721961544) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66528037642281) (lf 846751500763267080) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 8560181056392919564330) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 882808885621522480) (lf 1106053)) (node (lf 127005875364007) (lf 131951865233436) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315529797) (lf 860278797419986952) (lf 7315529797) (lf 7315529797)) (node (lf 7449976939) (lf 828737105475076104) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3490139) (lf 7305793459875714990136) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 8265105207707556298792) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158293) (lf 1004410478975811604) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 97859890708492) (lf 2007157) (lf 2007157))) (node (node (lf 10182981059645553156100) (lf 426019) (lf 945863681135755332) (lf 10182981059645553156100)) (node (lf 101717107957911) (lf 1008901980485648430) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 1004417078058942514) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249018041) (lf 747678905225494548) (lf 17249018041) (lf 17249018041))) (node (node (lf 990879889489084564) (lf 100065222246416) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564859) (lf 639048) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 1098999268176199772) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 7231925408891845099558) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 936857579513495600) (lf 4630618117)) (node (lf 57728185999369) (lf 6715389554328785485864) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436465169) (lf 1004417075240370184) (lf 5436465169) (lf 5436465169)) (node (lf 7315693613) (lf 9002893888271801679880) (lf 7315693613) (lf 7315693613))) (node (node (lf 11745222795) (lf 3309929) (lf 936849884811231288) (lf 11745222795)) (node (lf 26941055115281) (lf 9150404810258172526636) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832804037) (lf 860290894061338662) (lf 14832804037) (lf 14832804037)) (node (lf 136905641205973) (lf 1098976173398310924) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429642887) (lf 14362001443) (lf 9003002008747719229510) (lf 14429642887)) (node (lf 12416639145) (lf 589876) (lf 12416639145) (lf 12416639145)) (node (lf 8389402717) (lf 1098983324787834936) (lf 8389402717) (lf 8389402717)) (node (lf 16846250203) (lf 6789203541226405904404) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319055) (lf 79170072281104) (lf 1319055) (lf 1319055)) (node (lf 125357547602052) (lf 119860995244116) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315693637) (lf 1044909887320064008) (lf 7315693637) (lf 7315693637)) (node (lf 1157563659344281824) (lf 891803992932794406) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 120953527566384) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 963862685005807656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192721) (lf 122607492284428) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 1044909887589253128) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114908697059465) (lf 3424633) (lf 8560181066288524214332) (lf 114908697059465)) (node (lf 102816619585683) (lf 1135001672419442732) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430134471) (lf 860285396771553322) (lf 14430134471) (lf 14430134471)) (node (lf 16712130775) (lf 1044938474622779404) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378259) (lf 85771570872336) (lf 9003056057440805912656) (lf 1946378259)) (node (lf 138001394393259) (lf 981901273039798324) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053717661) (lf 990899676537126980) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067245757) (lf 7674728321559367811092) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6509830161) (lf 9298167898639304491024) (lf 6509830161) (lf 6509830161)) (node (lf 57729259987013) (lf 138553498501216) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 7305658325498614562824) (lf 15638257863) (lf 15638257863)) (node (lf 3260685) (lf 7231925411090868355114) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205152083120300036) (lf 3490127) (lf 8117450195821876772914) (lf 9740205152083120300036)) (node (lf 26941055131661) (lf 136350717116456) (lf 26941055131661) (lf 26941055131661)) (node (lf 133604958691475) (lf 122610311200780) (lf 133604958691475) (lf 133604958691475)) (node (lf 140753663492304) (lf 801731996492808204) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 12013723795) (lf 3441023) (lf 8117459212916736180292) (lf 12013723795)) (node (lf 64325524332597) (lf 1135002771930906670) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398278219) (lf 107764957872176) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 990902974870536204) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 33537050976269) (lf 774698305979777040) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 131953610063926) (lf 33538661785629) (lf 33538661785629)) (node (lf 12986944728738600452128) (lf 1044957722653294666) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1007727) (lf 8117513229723985657876) (lf 1007727) (lf 1007727))) (node (node (lf 125355869667460) (lf 783712101901647900) (lf 125355869667460) (lf 125355869667460)) (node (lf 5302214667) (lf 9150666041026793046100) (lf 5302214667) (lf 5302214667)) (node (lf 108807456308923179341512744) (lf 936823494652854280) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490077) (lf 1044928579286925354) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3408175) (lf 945859281344233520) (lf 1138823)) (node (lf 1035927981128999046) (lf 1008892084880998428) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7315529741) (lf 105012487651336) (lf 7315529741) (lf 7315529741)) (node (lf 7181262891) (lf 7674692286165279014920) (lf 7181262891) (lf 7181262891))) (node (node (lf 24740957921293) (lf 3408225) (lf 8117450199120411656248) (lf 24740957921293)) (node (lf 131403384971407) (lf 9298167911833444024360) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 1004418175557320724) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306044981) (lf 111055640854540) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14295474325) (lf 12214362166) (lf 9003002007648207601732) (lf 14295474325)) (node (lf 135801968418983) (lf 8265105211006091182126) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321755) (lf 122607492759602) (lf 6510321755) (lf 6510321755)) (node (lf 8389615731) (lf 9002758786880050085908) (lf 8389615731) (lf 8389615731))) (node (node (lf 990895282853224596) (lf 9297978747454954586128) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 581699) (lf 15033172040) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 134155384815724) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 8560118003799113007142) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 936859778536783920) (lf 13221568645)) (node (lf 11342766217) (lf 774711500119310376) (lf 11342766217) (lf 11342766217)) (node (lf 62128917192783) (lf 122604674187272) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 891787500258377736) (lf 7584211023) (lf 7584211023))) (node (node (lf 26939175854089) (lf 3244397) (lf 9003002001051137835064) (lf 26939175854089)) (node (lf 11215841098488869093392) (lf 11543363628) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295802005) (lf 1004411579695415334) (lf 14295802005) (lf 14295802005)) (node (lf 1135043461982863572) (lf 909828284765110284) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12416376969) (lf 15033983072) (lf 8117504252211544850506) (lf 12416376969)) (node (lf 136351858475176) (lf 14630469684) (lf 136351858475176) (lf 136351858475176)) (node (lf 6241820701) (lf 1004413780195098684) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 6936804515414115024916) (lf 2072701) (lf 2072701))) (node (node (lf 1269903) (lf 1116971880478736400) (lf 1269903) (lf 1269903)) (node (lf 56630151028807) (lf 138552693194836) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908965) (lf 666607514862911496) (lf 1908965) (lf 1908965)) (node (lf 3219847) (lf 9002956955159259398182) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3162439) (lf 134148204101680) (lf 13355901063)) (node (lf 102815948431499) (lf 819747495990444072) (lf 102815948431499) (lf 102815948431499)) (node (lf 16107839632) (lf 107764957872140) (lf 16107839632) (lf 16107839632)) (node (lf 111225898279995991999184976) (lf 81367081844748) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114359947894926) (lf 3187075) (lf 8560226102284798001212) (lf 114359947894926)) (node (lf 102266796662930) (lf 9298113870836938735660) (lf 102266796662930) (lf 102266796662930)) (node (lf 9076798001593970114710) (lf 882810541734133802) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 909834881834975244) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 6420223621556246741008) (lf 1044956067077619804) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 1008923970718318644) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232520860) (lf 107764958199876) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224522429) (lf 882786898073387028) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319057) (lf 92369446043676) (lf 1319057) (lf 1319057)) (node (lf 57729259986953) (lf 123151745400904) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 765686706665242632) (lf 16577781959) (lf 16577781959)) (node (lf 3440913) (lf 828755797172748330) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92918464454789) (lf 3424597) (lf 8560181060790966075442) (lf 92918464454789)) (node (lf 59926403964941) (lf 963862685005971496) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361344659) (lf 7248535564) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255332435) (lf 1044926379994693644) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161436819) (lf 774698305241579536) (lf 7674755369545411149892) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 102266258800686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357895706) (lf 122609103093808) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554745) (lf 990906273405468684) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127537679366701088780) (lf 9150359758868735950864) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399599773) (lf 9150593966940080570422) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101305041) (lf 1004418179583852624) (lf 15101305041) (lf 15101305041)) (node (lf 2105591) (lf 1044916484659019796) (lf 2105591) (lf 2105591))) (node (node (lf 30239724216359) (lf 954848888547082268) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 9298167939321234718810) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835915945) (lf 1098953083654111240) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490079) (lf 882803388063301680) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3211569) (lf 891820483057057840) (lf 1597579)) (node (lf 26940786663433) (lf 8043735265026314502172) (lf 26940786663433) (lf 26940786663433)) (node (lf 7315628045) (lf 860288693024784392) (lf 7315628045) (lf 7315628045)) (node (lf 16846250155) (lf 9002857859474782650376) (lf 16846250155) (lf 16846250155))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 7674737348549831868472) (lf 80999653353768227677749252)) (node (lf 1071961176664227982) (lf 8264925065921484406828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509764628) (lf 1099000914557960212) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 112434528969722038816768052) (lf 7248150540) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5838921751) (lf 12482797626) (lf 8560199086184591867974) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 9298167915131978907694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605909) (lf 1004410481391730744) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255266907) (lf 882786895388868628) (lf 8255266907) (lf 8255266907))) (node (node (lf 221207) (lf 9664315408) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 14227767374) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 74770012012552) (lf 1925315) (lf 1925315)) (node (lf 8658034785) (lf 7305793449980110340134) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 945870276460675120) (lf 1006706695)) (node (lf 128104447402121) (lf 783718697629237288) (lf 128104447402121) (lf 128104447402121)) (node (lf 7583965257) (lf 122605478772748) (lf 7583965257) (lf 7583965257)) (node (lf 16175194343) (lf 8560226073697495678984) (lf 16175194343) (lf 16175194343))) (node (node (lf 26940249612297) (lf 3482023) (lf 7305793462074738245692) (lf 26940249612297)) (node (lf 11216124826914795094032) (lf 123156845821996) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 134705007206549) (lf 990896932522786854) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023543) (lf 101162317971468) (lf 2023543) (lf 2023543))) (node (node (lf 1220745) (lf 16912449603) (lf 990902975944425546) (lf 1220745)) (node (lf 94902964506261946789871642) (lf 16912449588) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103322218715) (lf 891820491177246788) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329235005) (lf 8117396136133673811988) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1564823) (lf 1134986279256702992) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 136353804124246) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 7674512142180183867400) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 1098969576329019430) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338247) (lf 3457353) (lf 9002839868166017318962) (lf 40133315338247)) (node (lf 129205167055019) (lf 837761894499958824) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 122608834625548) (lf 1728595) (lf 1728595)) (node (lf 111225898279994892218925104) (lf 909808493555515404) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1812111379) (lf 3416479) (lf 8560280145480326545468) (lf 1812111379)) (node (lf 1089973376620322962) (lf 9150593961442522431532) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16711950551) (lf 122606955888682) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 1044942872669356044) (lf 2039929) (lf 2039929))) (node (node (lf 14698127515) (lf 756683907470262288) (lf 14698127515) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 1135030259721961524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 1099000917779185732) (lf 778331) (lf 778331)) (node (lf 9445872513900345000124) (lf 8560181044298291658772) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 352291) (lf 8264898035527627112476) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 1135023662652096584) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 765686710691774472) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 7453367404769078444074) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138699) (lf 3408215) (lf 9002947954557074407474) (lf 1138699)) (node (lf 59927477723149) (lf 954855485617061928) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206032956583854226) (lf 860278798225293332) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662547) (lf 801734195516096524) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465157) (lf 13087506460) (lf 9002920942854914785348) (lf 29139004465157)) (node (lf 1499191) (lf 116559910174766) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 14966161456) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283625) (lf 990907372917112844) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736230924) (lf 8043564121643404345360) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916332482716) (lf 117660227125306) (lf 103916332482716) (lf 103916332482716)) (node (lf 17248821457) (lf 1098992671106433104) (lf 17248821457) (lf 17248821457)) (node (lf 2056439) (lf 801731996492890150) (lf 2056439) (lf 2056439))) (node (node (lf 88859811084653856798556166) (lf 100066027552796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436432397) (lf 9298276037806919712880) (lf 5436432397) (lf 5436432397)) (node (lf 136905372803241) (lf 7674647250169005228040) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227943) (lf 846777889042399280) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 1044936275599491120) (lf 155653)) (node (lf 100616656707719) (lf 117658213859356) (lf 100616656707719) (lf 100616656707719)) (node (lf 6241738765) (lf 122604673400840) (lf 6241738765) (lf 6241738765)) (node (lf 1117024664621465768) (lf 7305739390291907379208) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13624270987) (lf 3359067) (lf 7305757431078695960632) (lf 13624270987)) (node (lf 26941189349415) (lf 8855392010868080934952) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995624981) (lf 860288693830090772) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 1044928579017981964) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981059645553156114) (lf 11677319203) (lf 9002947964452679057476) (lf 10182981059645553156114)) (node (lf 93696104730989123407757334) (lf 136351119769646) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 1004410480989077554) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712114361) (lf 127550597431308) (lf 16712114361) (lf 16712114361))) (node (node (lf 121508719763613) (lf 954842291477315600) (lf 121508719763613) (lf 121508719763613)) (node (lf 516155) (lf 138550948364346) (lf 516155) (lf 516155)) (node (lf 942183) (lf 120959097733212) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 936839987327270950) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 1044942872669356080) (lf 1409359877)) (node (lf 31339370061833) (lf 9150666010240467468316) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436465225) (lf 891817738707189768) (lf 5436465225) (lf 5436465225)) (node (lf 68727060930605) (lf 8117450172732132589576) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956875) (lf 3342691) (lf 909828287046959160) (lf 9731956875)) (node (lf 26941189333009) (lf 1135001672419278892) (lf 26941189333009) (lf 26941189333009)) (node (lf 134705007206611) (lf 1004400584578973734) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664576213) (lf 936846584397053964) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159251) (lf 14227767331) (lf 9002956972751445442630) (lf 12282159251)) (node (lf 66524279136309) (lf 954865381221548084) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321749) (lf 1004418177973239864) (lf 6510321749) (lf 6510321749)) (node (lf 16980598971) (lf 1044916484390125588) (lf 16980598971) (lf 16980598971))) (node (node (lf 86441664369572614215221262) (lf 131951059927056) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 97926681115941660810297348) (lf 16643981390) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 891787497707765768) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 882796793678037030) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 990907372917112880) (lf 9597689991)) (node (lf 1400875) (lf 11274715176) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 12818186252) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 9002956938666584981512) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 3252619) (lf 882808888305942588) (lf 82209907429036952849072140)) (node (lf 63225878437907) (lf 1008900880974020652) (lf 63225878437907) (lf 63225878437907)) (node (lf 12618104422856248672326) (lf 1098983323579875366) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986667575) (lf 936852081955274764) (lf 7986667575) (lf 7986667575))) (node (node (lf 1515657) (lf 6420169578360718196752) (lf 945870278205522000) (lf 1515657)) (node (lf 103916399648923) (lf 138546787188788) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218709) (lf 936856481008582724) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852565098911132447113276) (lf 846758101054357524) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1318945) (lf 9150548910053085855760) (lf 1318945) (lf 1318945)) (node (lf 126457193447558) (lf 138553095848026) (lf 126457193447558) (lf 126457193447558)) (node (lf 6912794663) (lf 6567788562548890320904) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 1044928579018031146) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605864921497911300) (lf 3408207) (lf 7453367409167124955186) (lf 79791760605864921497911300)) (node (lf 1053944579064422538) (lf 119858042454056) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 102158438020455122562727954) (lf 122609640030220) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507124957392) (lf 81371108376588) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10403094675) (lf 3359103) (lf 7453376426261984362564) (lf 10403094675)) (node (lf 64325524299827) (lf 11677368366) (lf 64325524299827) (lf 64325524299827)) (node (lf 2040021) (lf 122607894986800) (lf 2040021) (lf 2040021)) (node (lf 113643749955258445950943288) (lf 108858899480588) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698373275) (lf 774698304234946576) (lf 14698373275) (lf 14698373275)) (node (lf 33539064438813) (lf 117659958689846) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 122608834936902) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 8560226080294565445652) (lf 1056887) (lf 1056887))) (node (node (lf 15369347205) (lf 774704902646890524) (lf 15369347205) (lf 15369347205)) (node (lf 1663051) (lf 1135039055815114824) (lf 1663051) (lf 1663051)) (node (lf 62129453998121) (lf 882780298319101960) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391773) (lf 891806191956049962) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 891816085010481200) (lf 1138821)) (node (lf 819750800968704134) (lf 136349911810076) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 5436383245) (lf 1004393985495842824) (lf 5436383245) (lf 5436383245)) (node (lf 7315742795) (lf 9002839845076273135624) (lf 7315742795) (lf 7315742795))) (node (node (lf 909820593553129611) (lf 3539291) (lf 7453367412465659838520) (lf 909820593553129611)) (node (lf 91277957943849737030778894) (lf 9150548923247225389096) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045637) (lf 1004411578487455764) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306159669) (lf 101158828245004) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10537312403) (lf 548916) (lf 9002956971651933814852) (lf 10537312403)) (node (lf 135802102669491) (lf 1080959575597318190) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 1004418177570586674) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712016057) (lf 7231871355800711905300) (lf 16712016057) (lf 16712016057))) (node (node (lf 8117414157133615939732) (lf 8264961079325340647440) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 14227767368) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 127556167499880) (lf 1925349) (lf 1925349)) (node (lf 1827007) (lf 801732000385220646) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4630683653) (lf 3506485) (lf 1044943972181000240) (lf 4630683653)) (node (lf 89464347826477860678582280) (lf 6862963506918730334248) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 53331750412361) (lf 1004418174752014344) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389500973) (lf 7453376393276635529224) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745222791) (lf 3342697) (lf 9002947957855609290808) (lf 11745222791)) (node (lf 62125695672361) (lf 102266124582956) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443482325) (lf 1004406082137194534) (lf 16443482325) (lf 16443482325)) (node (lf 139104664461525) (lf 846777889042399244) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429905047) (lf 14362001475) (lf 1044943972449714246) (lf 14429905047)) (node (lf 136901614297257) (lf 639028) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321693) (lf 1099000916973879352) (lf 6510321693) (lf 6510321693)) (node (lf 16846250171) (lf 6936777493816350752788) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564833) (lf 954842291477479440) (lf 1564833) (lf 1564833)) (node (lf 1026937276495052932) (lf 123159530176596) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 74774038544392) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 909818391442309158) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 1098999263142838320) (lf 11208351879)) (node (lf 102816082665643) (lf 981877083783725096) (lf 102816082665643) (lf 102816082665643)) (node (lf 132506252353681) (lf 105015708942348) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084186161) (lf 9003056017858387312648) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 114909770817673) (lf 3449251) (lf 891816087560699964) (lf 114909770817673)) (node (lf 133603213631667) (lf 1008900880974069804) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577650899) (lf 860288695306485802) (lf 16577650899) (lf 16577650899)) (node (lf 16712130743) (lf 103361341259788) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946378251) (lf 702640711539064848) (lf 1098992666073202768) (lf 1946378251)) (node (lf 102816351084699) (lf 1008922871206674484) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520916) (lf 1004423676336767044) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 139105067049149) (lf 7748515297854340235284) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319069) (lf 9150666003643397701648) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 136355548954736) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 7674593206973476683784) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 801734199408476202) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9731907719) (lf 3539279) (lf 8560172053591711318066) (lf 9731907719)) (node (lf 59926672416811) (lf 138549740404776) (lf 59926672416811) (lf 59926672416811)) (node (lf 133605361377491) (lf 127556167467020) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 828753594659684364) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 3473791) (lf 8560181070686570725444) (lf 14161207443)) (node (lf 64325255864341) (lf 100067235512366) (lf 64325255864341) (lf 64325255864341)) (node (lf 67626206978131) (lf 122608700391472) (lf 67626206978131) (lf 67626206978131)) (node (lf 13872528070710125199416) (lf 111057922768908) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 51129237020685) (lf 7895981161854204739600) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810925) (lf 136351656640566) (lf 68723570810925) (lf 68723570810925)) (node (lf 12987084341976450695200) (lf 111063493083210) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974959) (lf 8560235087493820203028) (lf 974959) (lf 974959))) (node (node (lf 15302197380) (lf 8855220867485170778140) (lf 15302197380) (lf 15302197380)) (node (lf 128657491845314) (lf 9298239993616737894484) (lf 128657491845314) (lf 128657491845314)) (node (lf 108807751456828358694338600) (lf 990866690986606600) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522845) (lf 1098971775352274986) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 1044938474622779440) (lf 1204359)) (node (lf 1035927981531652230) (lf 1080949679992668188) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315628101) (lf 122604673695752) (lf 7315628101) (lf 7315628101)) (node (lf 16040943819) (lf 8117414143935113560072) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946296333) (lf 3440993) (lf 8560172056890246201400) (lf 1946296333)) (node (lf 855780147877691534) (lf 9298239969427482083368) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262509879364) (lf 1004423673115541524) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528305913909) (lf 114354578391052) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295408773) (lf 13087719478) (lf 1044942872938086468) (lf 14295408773)) (node (lf 135801968320663) (lf 8855419035764380090414) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057755) (lf 1099000916571226162) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615723) (lf 765693303735009300) (lf 8389615723) (lf 8389615723))) (node (node (lf 270363) (lf 102264245534736) (lf 270363) (lf 270363)) (node (lf 614467) (lf 16107044936) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 666607512983797768) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 828753598149492774) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1220741) (lf 3506487) (lf 990902974870536240) (lf 1220741)) (node (lf 15637749927) (lf 7895981175048344272936) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412305) (lf 1098983321566609416) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584210991) (lf 9002902895471056437256) (lf 7584210991) (lf 7584210991))) (node (node (lf 26939175837705) (lf 3285391) (lf 1044936275868319800) (lf 26939175837705)) (node (lf 11216124826914795126824) (lf 116559775957036) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16443416725) (lf 1004413778718703654) (lf 16443416725) (lf 16443416725)) (node (lf 1117027414004498644) (lf 936849882931986444) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1237129) (lf 16107724912) (lf 936859780415881290) (lf 1237129)) (node (lf 1531963) (lf 15033172020) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 1004418178241675324) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727732084797) (lf 7231952420594004721684) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1564827) (lf 1134986279256653840) (lf 1564827) (lf 1564827)) (node (lf 43435608825863) (lf 119861129461846) (lf 43435608825863) (lf 43435608825863)) (node (lf 16443547845) (lf 6936642379230459625480) (lf 16443547845) (lf 16443547845)) (node (lf 3260675) (lf 990883184735125542) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 6936804531906789441586) (lf 13356032135)) (node (lf 129205167038635) (lf 8264961092519480180776) (lf 129205167038635) (lf 129205167038635)) (node (lf 131956429430928) (lf 107758515421196) (lf 131956429430928) (lf 131956429430928)) (node (lf 111225344864161882050265136) (lf 828743699054886924) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 936836693155233928) (lf 3219847) (lf 936852083834486844) (lf 936836693155233928)) (node (lf 133053390700723) (lf 8265105209906579554348) (lf 133053390700723) (lf 133053390700723)) (node (lf 15101255893) (lf 1004410480452206634) (lf 15101255893) (lf 15101255893)) (node (lf 16577781943) (lf 936856480001851404) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 756683905725431824) (lf 1098999263142969436) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 1008926169741606964) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232471708) (lf 107759388057668) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139104664395965) (lf 9002893894868871446548) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1843361) (lf 756690504137375772) (lf 1843361) (lf 1843361)) (node (lf 57729796874309) (lf 1008922871206674504) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 7231889363602151653384) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 846770195682263082) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11342520453) (lf 3490133) (lf 909824988512075826) (lf 11342520453)) (node (lf 33538393350157) (lf 981877083783888936) (lf 33538393350157) (lf 33538393350157)) (node (lf 8929206034056162730178) (lf 14966161420) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7718199347) (lf 91266713174028) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 79168327147536) (lf 8117477227315245695044) (lf 7748434236364146507923)) (node (lf 11363716797751741530132) (lf 8264979110216524578862) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 104576584825607806998102042) (lf 122609505796144) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130793) (lf 1044949469739221004) (lf 16712130793) (lf 16712130793))) (node (node (lf 85837127663781805736280084) (lf 9297933711458680799248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021037) (lf 12482838586) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248821469) (lf 990906273606893648) (lf 17248821469) (lf 17248821469)) (node (lf 2105583) (lf 9003056024455457079316) (lf 2105583) (lf 2105583))) (node (node (lf 56628540203047) (lf 1008892084880834588) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436432453) (lf 9298239996915272777818) (lf 5436432453) (lf 5436432453)) (node (lf 136905372803301) (lf 6936777487219280986120) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522847) (lf 936846584397054000) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597587) (lf 3244337) (lf 909834881834975280) (lf 1597587)) (node (lf 57727649128487) (lf 9150539909450900865052) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285802430476) (lf 1004403881100640264) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 15772246187) (lf 7305793433487435923464) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3539297) (lf 8560181064089500958776) (lf 1171471)) (node (lf 8781505959233624260750) (lf 9150368781461153497132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832804051) (lf 860280998456541222) (lf 14832804051) (lf 14832804051)) (node (lf 112434676543674628493180980) (lf 134148203610124) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1237139) (lf 13087752250) (lf 909835983628353606) (lf 1237139)) (node (lf 9076653869361651826838) (lf 12214255668) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294557) (lf 891817741928415288) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255135803) (lf 909808493555744788) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 116557896908816) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 14362001486) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 801715503818178568) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 7453367402570055188518) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1543577607) (lf 3440955) (lf 990906273405468720) (lf 1543577607)) (node (lf 12416524425) (lf 95668786282536) (lf 12416524425) (lf 12416524425)) (node (lf 5436416017) (lf 105014500835340) (lf 5436416017) (lf 5436416017)) (node (lf 16175194287) (lf 936823496532164616) (lf 16175194287) (lf 16175194287))) (node (node (lf 44533509398537) (lf 3506545) (lf 7453367414664683094076) (lf 44533509398537)) (node (lf 11216124826914660876304) (lf 131952938975276) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 134704470204565) (lf 1004423674323501094) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147507) (lf 1098979471933243404) (lf 8121147507) (lf 8121147507))) (node (node (lf 1515669) (lf 16913031292) (lf 9003002010946742485066) (lf 1515669)) (node (lf 94905178124558541550665770) (lf 5235081268) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123709890977949) (lf 1004411581708681284) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 828743702544842772) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1826967) (lf 8043735258429244735504) (lf 1826967) (lf 1826967)) (node (lf 98531217785703672605851654) (lf 138552827412566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 7748299118475156291592) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 828755793683021866) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133315338245) (lf 3490121) (lf 7674692309255023198258) (lf 40133315338245)) (node (lf 837765199746654346) (lf 11274879016) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 50033618231379) (lf 111063492804620) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507192074449) (lf 936830091722391564) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 3441021) (lf 990895279363031100) (lf 3422724115)) (node (lf 33538930286643) (lf 9298167914032467279916) (lf 33538930286643) (lf 33538930286643)) (node (lf 1843415) (lf 1099000916034355242) (lf 1843415) (lf 1843415)) (node (lf 66528440295481) (lf 107759387836428) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12550627475) (lf 7822176171160722800656) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 102266795671606) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 1004417079401119814) (lf 778327) (lf 778327)) (node (lf 1153060609606779068) (lf 891794097328144404) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 417827) (lf 8855193845887406506012) (lf 417827) (lf 417827)) (node (lf 12101532530700077023300) (lf 1008926169741606984) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129454243881) (lf 9002776794681489833992) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277077) (lf 7674728333653995716650) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2885787659) (lf 3424599) (lf 990889781804892210) (lf 2885787659)) (node (lf 11068532865974057410572) (lf 1008898681950814248) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8929206034056095482002) (lf 1004393986301149204) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 828755793682972684) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 954855485616750627) (lf 7748569367438147846212) (lf 46732801187861)) (node (lf 31339772796967) (lf 117659421818926) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 134155384815664) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018101) (lf 1098993765584617484) (lf 17249018101) (lf 17249018101))) (node (node (lf 103914386186389) (lf 9150368766067990708240) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551150198956) (lf 119859250413626) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101206689) (lf 1099000918584492112) (lf 15101206689) (lf 15101206689)) (node (lf 2056431) (lf 828753594659766310) (lf 2056431) (lf 2056431))) (node (node (lf 88859811120682653817520134) (lf 102265050841116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241738821) (lf 122604673818632) (lf 6241738821) (lf 6241738821)) (node (lf 1117024664621465828) (lf 8560090965708674318344) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3309863) (lf 882806686598234160) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155659) (lf 3195179) (lf 101162317971504) (lf 155659)) (node (lf 127005875314855) (lf 119857237147676) (lf 127005875314855) (lf 127005875314855)) (node (lf 7315480589) (lf 860268901815189512) (lf 7315480589) (lf 7315480589)) (node (lf 1117024664621449384) (lf 7674674271766769500168) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 11476885643) (lf 3391835) (lf 846777892263657528) (lf 11476885643)) (node (lf 26941189316623) (lf 9150539916047970631720) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135158341) (lf 1004403881905946644) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 93465736462348) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981059645083369476) (lf 11677491246) (lf 8117513256112264724548) (lf 10182981059645083369476)) (node (lf 93696104730988573316399126) (lf 138550143057966) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191345281055680184474) (lf 891817741525762098) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018089) (lf 1099005860212703244) (lf 17249018089) (lf 17249018089))) (node (node (lf 121508719730837) (lf 1008885487811067920) (lf 121508719730837) (lf 121508719730837)) (node (lf 516151) (lf 1008908577555415098) (lf 516151) (lf 516151)) (node (lf 876611) (lf 120953527591004) (lf 876611) (lf 876611)) (node (lf 2023615) (lf 91266713255974) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630585349) (lf 3375413) (lf 107759387836464) (lf 4630585349)) (node (lf 57728186064937) (lf 6420241649148895789096) (lf 57728186064937) (lf 57728186064937)) (node (lf 6510223439) (lf 1004411577682149384) (lf 6510223439) (lf 6510223439)) (node (lf 7584194605) (lf 8560172030501967134728) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956871) (lf 3178857) (lf 9002920936257845018680) (lf 9731956871)) (node (lf 62125695688745) (lf 100067101294636) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330785941) (lf 860288695038050342) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028069) (lf 1044932977064558604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642899) (lf 14227767363) (lf 8560280150977884684358) (lf 14429642899)) (node (lf 66524279136297) (lf 1008908577555300404) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057749) (lf 105015709368376) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 81371108605972) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319067) (lf 136349106503696) (lf 1319067) (lf 1319067)) (node (lf 125358554259650) (lf 16912449614) (lf 125358554259650) (lf 125358554259650)) (node (lf 7047258181) (lf 909801896485683208) (lf 7047258181) (lf 7047258181)) (node (lf 17249018081) (lf 9002893904764476096550) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 115455969345584) (lf 10134560903)) (node (lf 32438747504683) (lf 92363808997416) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750363153) (lf 14965669900) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856913457) (lf 990866692060708872) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 82209907429036952849072136) (lf 3375481) (lf 9002893916859104002108) (lf 82209907429036952849072136)) (node (lf 92487031301390908245950482) (lf 1080958476085690412) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 1099000915765919782) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130803) (lf 945859281344233484) (lf 16712130803) (lf 16712130803))) (node (node (lf 828750302433935496) (lf 702640710196887568) (lf 990906274479308880) (lf 828750302433935496)) (node (lf 138001394393267) (lf 123151745400884) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890928797) (lf 1004417079266902084) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792886373586534460) (lf 9002857866071852417044) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214830097) (lf 8265123208911926280208) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575395639430) (lf 131956428636256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 6789149491433807593480) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 93465736511530) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152082650513412) (lf 3440975) (lf 7674728338052042227762) (lf 9740205152082650513412)) (node (lf 1417261) (lf 123156577386536) (lf 1417261) (lf 1417261)) (node (lf 120410953392339) (lf 120959097602060) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541456) (lf 1098959680723648524) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013707411) (lf 3383707) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 64324987412501) (lf 954858784151732270) (lf 64324987412501) (lf 64324987412501)) (node (lf 2040033) (lf 105015977410608) (lf 2040033) (lf 2040033)) (node (lf 13872528070710259515448) (lf 1098987168514752524) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1286173) (lf 94567664025616) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 119858981978166) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 1099000917913403462) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 936830093601931284) (lf 1056879) (lf 1056879))) (node (node (lf 11544100996) (lf 783712100559470620) (lf 11544100996) (lf 11544100996)) (node (lf 6107553867) (lf 1135043453861691464) (lf 6107553867) (lf 6107553867)) (node (lf 66527500509225) (lf 891787497708060680) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440925) (lf 9002920928561263624234) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3506477) (lf 909830483788398640) (lf 1204357)) (node (lf 1035927981531660455) (lf 138548935098396) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7315628113) (lf 860280996443275272) (lf 7315628113) (lf 7315628113)) (node (lf 7315742763) (lf 7231970428395444469768) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140957195) (lf 3318163) (lf 7674728341350577111096) (lf 1140957195)) (node (lf 96218744414351) (lf 8265123222106065813544) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 1004413777510744084) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 103358119936012) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408787) (lf 1597492) (lf 8560280149878373056580) (lf 14295408787)) (node (lf 101717107859607) (lf 1008901980485697582) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1044940128856637490) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 7748380189865518874644) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990895282853224602) (lf 8855256889685120040976) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564847) (lf 14362001480) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 127558314983528) (lf 1990885) (lf 1990885)) (node (lf 9445859000902036996286) (lf 7231952430489609371686) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 108858899480624) (lf 10000343173)) (node (lf 10920940896786848227336) (lf 94569274638376) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 62127843434569) (lf 1004423672310235144) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016824881924623630630956) (lf 7674737322161552801800) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 783705509597364358) (lf 3178861) (lf 9002956965054864048184) (lf 783705509597364358)) (node (lf 62125695672337) (lf 8264979109117012951084) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832803989) (lf 882810541465698342) (lf 14832803989) (lf 14832803989)) (node (lf 9298276040563618513108) (lf 882806686598234124) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12416376981) (lf 14362894422) (lf 9003056051943247773766) (lf 12416376981)) (node (lf 16711622839) (lf 14227767348) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 1004410481660166204) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 7231925398996240449556) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826977) (lf 1008885487811231760) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 131955623329876) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1098953083653816328) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 8560226090190170095654) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 127550597431344) (lf 13355835527)) (node (lf 96218878664843) (lf 1008898681950601256) (lf 96218878664843) (lf 96218878664843)) (node (lf 16107962577) (lf 122607894986764) (lf 16107962577) (lf 16107962577)) (node (lf 62129722499121) (lf 1098953083654602760) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 87970662170760) (lf 3473785) (lf 909830486070214716) (lf 87970662170760)) (node (lf 133602945163411) (lf 1116987273641574444) (lf 133602945163411) (lf 133602945163411)) (node (lf 16577650887) (lf 1004403883382341674) (lf 16577650887) (lf 16577650887)) (node (lf 16577880279) (lf 1098981670956531724) (lf 16577880279) (lf 16577880279))) (node (node (lf 3959660571) (lf 8855139796094808195088) (lf 9003002015344788996178) (lf 3959660571)) (node (lf 138001260109995) (lf 1080980466318344244) (lf 138001260109995) (lf 138001260109995)) (node (lf 1008927827197329564) (lf 1044942878508122180) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304224719069) (lf 8117450179329202356244) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805813393) (lf 9298239956233342550032) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874311) (lf 138554572243056) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 747672312182259720) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 9002812842170206535722) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11342520455) (lf 3162451) (lf 882803390747803698) (lf 11342520455)) (node (lf 33538124898317) (lf 92364211814440) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410953375891) (lf 127558314950668) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679251) (lf 846767993437601804) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 3506559) (lf 891820485607211076) (lf 12013756563)) (node (lf 64325524299797) (lf 8264961095818015064110) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278171) (lf 108864469516336) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775554793) (lf 1098989367538040844) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51131384569877) (lf 8264916043329066860560) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810909) (lf 138550679928886) (lf 68723570810909) (lf 68723570810909)) (node (lf 106390194929471084095471648) (lf 122609103372362) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 115457138689183988937637950) (lf 9002956945263654748180) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15302230148) (lf 9150368772665060474908) (lf 15302230148) (lf 15302230148)) (node (lf 119860392116362) (lf 9150593984532266614870) (lf 119860392116362) (lf 119860392116362)) (node (lf 136905372803303) (lf 1044909887320358920) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 828760191729549360) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3522863) (lf 103361341259824) (lf 1597575)) (node (lf 1384489) (lf 1116978477548503068) (lf 1384489) (lf 1384489)) (node (lf 6241689613) (lf 860285394489851912) (lf 6241689613) (lf 6241689613)) (node (lf 16040943787) (lf 8560136001704948105224) (lf 16040943787) (lf 16040943787))) (node (node (lf 3020038157) (lf 3473761) (lf 882806689282687032) (lf 3020038157)) (node (lf 1071961176664260774) (lf 9298275998224501112872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544200348022960848916) (lf 105013293449236) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329169461) (lf 120952453464076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954848892909928580) (lf 1008913531129298998) (lf 9003056050843736145988) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 8855446057362144362542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 1004406083345154104) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 828743699055116308) (lf 8389615707) (lf 8389615707))) (node (node (lf 270359) (lf 8855274904083629555728) (lf 270359) (lf 270359)) (node (lf 680003) (lf 16643981384) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 747672307484426248) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 7231970444888118886438) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 111057922768944) (lf 13221666949)) (node (lf 101716168335497) (lf 8264916056523206393896) (lf 101716168335497) (lf 101716168335497)) (node (lf 62127843434513) (lf 1099000913752653832) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 8560199052099731406856) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361882121) (lf 3441009) (lf 9003056044246666379320) (lf 44531361882121)) (node (lf 91882494582086001678942224) (lf 117659287601196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134705007206597) (lf 1004417077253636134) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980628) (lf 990893079265738764) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1515671) (lf 16644595832) (lf 8117513259410799607882) (lf 1515671)) (node (lf 33539064487979) (lf 16107044916) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369885) (lf 122608163848252) (lf 8389369885) (lf 8389369885)) (node (lf 68727329366109) (lf 7674674278363839266836) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826971) (lf 1008885487811280912) (lf 1826971) (lf 1826971)) (node (lf 56630687899719) (lf 123159664394326) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007269) (lf 7231790284410349322248) (lf 2007269) (lf 2007269)) (node (lf 3285391) (lf 1044926380263669798) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 3375433) (lf 7231952437086679138354) (lf 7305658333200028598407)) (node (lf 129204227498123) (lf 9150404808059149271080) (lf 129204227498123) (lf 129204227498123)) (node (lf 131956429430928) (lf 122608700391436) (lf 131956429430928) (lf 131956429430928)) (node (lf 111225898279995991998988336) (lf 846758097832804364) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 114359947894920) (lf 3375485) (lf 9002947960054632546364) (lf 114359947894920)) (node (lf 133053122240658) (lf 9150548925446248644652) (lf 133053122240658) (lf 133053122240658)) (node (lf 16711868629) (lf 1044940128319766570) (lf 16711868629) (lf 16711868629)) (node (lf 16577650871) (lf 945863679390810124) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 92368640737296) (lf 1099005860212736104) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 1135026961187029044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 122608700719172) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975708) (lf 7674737328758622568468) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15100813457) (lf 7822176177757792567324) (lf 15100813457) (lf 15100813457)) (node (lf 44535120437257) (lf 1080980466318344264) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 7305676339897124077576) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 9002857878166480322602) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11342585993) (lf 3539285) (lf 8560226096787239862322) (lf 11342585993)) (node (lf 59927477755949) (lf 1008898681950765096) (lf 59927477755949) (lf 59927477755949)) (node (lf 8043744303020015894674) (lf 134153237331980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577896691) (lf 1098969576328445964) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 9663963152) (lf 8560199085085080240196) (lf 1220629)) (node (lf 11363716799950764785684) (lf 11677532206) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 121510733439179) (lf 122609640030256) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456441) (lf 114356457701388) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736280076) (lf 95667175669776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 12482887738) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101304993) (lf 114356457824336) (lf 15101304993) (lf 15101304993)) (node (lf 2105567) (lf 1098959680724369428) (lf 2105567) (lf 2105567))) (node (node (lf 88858040197222780681601030) (lf 1080949679992504348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6241787979) (lf 9298276025712291807322) (lf 6241787979) (lf 6241787979)) (node (lf 132506789388457) (lf 7231925392399170682888) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162407) (lf 1044932977064558640) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 873778601320824964) (lf 3326257) (lf 936856480001851440) (lf 873778601320824964)) (node (lf 31338833174537) (lf 8265123215508996046876) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 1004406080123928584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1126030764498567338) (lf 7453367386077380771848) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154255887) (lf 3162467) (lf 891813888537444408) (lf 3154255887)) (node (lf 26941189365801) (lf 11543150636) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916741) (lf 105014500917286) (lf 14295916741) (lf 14295916741)) (node (lf 112434676557187076642734132) (lf 828760191729549324) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1237127) (lf 589859) (lf 8560226107782356140102) (lf 1237127)) (node (lf 9076653868811560468630) (lf 1008906378532012084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 1004411580903374904) (lf 8389369947) (lf 8389369947)) (node (lf 16980599027) (lf 936830091722620948) (lf 16980599027) (lf 16980599027))) (node (node (lf 778267) (lf 117657408552976) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 14630469710) (lf 1728707) (lf 1728707)) (node (lf 1089999768121016514) (lf 828737101985054728) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249050873) (lf 7674728331454972461094) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 1044949469739221040) (lf 2617319431)) (node (lf 15637881001) (lf 783718698971414568) (lf 15637881001) (lf 15637881001)) (node (lf 7584096337) (lf 122606686879756) (lf 7584096337) (lf 7584096337)) (node (lf 16040943791) (lf 9002947931467330224136) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509529617) (lf 3178869) (lf 7674728343549600366652) (lf 44533509529617)) (node (lf 1466419) (lf 136350985551916) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1044940128051331110) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147479) (lf 882808885621522444) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458889) (lf 123158389325896) (lf 1044946171472969802) (lf 12416458889)) (node (lf 94905178124558541550665754) (lf 116553870278708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 909834889686761540) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852675792889672658419804) (lf 9002839851673342902292) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564815) (lf 8265096187314162008080) (lf 1564815) (lf 1564815)) (node (lf 98531217821732469624815622) (lf 123159932829786) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 8559955857719852957704) (lf 7986815079) (lf 7986815079)) (node (lf 3211529) (lf 846770192460939306) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926016521) (lf 3539273) (lf 846774593728774194) (lf 40134926016521)) (node (lf 1053944579064430763) (lf 11274928168) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 63228026216531) (lf 122609103093772) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303419314385) (lf 945837291111350284) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5570207763) (lf 3473789) (lf 1044938474891575356) (lf 5570207763)) (node (lf 31339638579221) (lf 9150666019036560490540) (lf 31339638579221) (lf 31339638579221)) (node (lf 2040023) (lf 105015306240048) (lf 2040023) (lf 2040023)) (node (lf 70926621122665) (lf 1098986069003108364) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111123) (lf 8264898028930557345808) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504365) (lf 12214403126) (lf 33539064504365) (lf 33539064504365)) (node (lf 778319) (lf 1004418178912763974) (lf 778319) (lf 778319)) (node (lf 1139548161054572732) (lf 9002902902068126203924) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 11611218053) (lf 9150341751067296202780) (lf 11611218053) (lf 11611218053)) (node (lf 12101424440460528091144) (lf 1080987063388209224) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 66527500754985) (lf 801715503818473480) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293461) (lf 8560172049193664806954) (lf 3293461) (lf 3293461)))) (node (node (node (lf 5033271307) (lf 3473751) (lf 1044932977333436466) (lf 5033271307)) (node (lf 12684992683) (lf 1116985074618318888) (lf 12684992683) (lf 12684992683)) (node (lf 1744981) (lf 1004396185324437524) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 846770192460890124) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801122309) (lf 11543085091) (lf 8117504248913009967172) (lf 46732801122309)) (node (lf 30239992635415) (lf 119858445107246) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 860288695843356722) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283577) (lf 1044956066809085964) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572230805) (lf 9297942718657935556624) (lf 121506572230805) (lf 121506572230805)) (node (lf 138551150198940) (lf 123157785346106) (lf 138551150198940) (lf 138551150198940)) (node (lf 9445746397716005126304) (lf 122609640243282) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2056415) (lf 846767993437683750) (lf 2056415) (lf 2056415))) (node (node (lf 100617059377319) (lf 10469572636) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315480645) (lf 122606687084582) (lf 7315480645) (lf 7315480645)) (node (lf 9150666052579048063144) (lf 801715507710803976) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326247) (lf 891813885987192880) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p39785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ae60e980d4a56f05640c452b582d636b2959c20d041e002c2c581eca5631a6c957c3a5109e230a789c0dd24f13c367868f12a55b1f7c46152ab8baa173438752a980aa175c1e352a7815a02ac00f43a587220e92952c0110b2207aa8b2c38d0d9a048418d4fa182c24592787c2ab055a269223cc39f08f13c367868f0f09263e82786c48b090e3c32951c38f01524682950c03124be4a7e2c581eaa20f122c88351098926122c884529d82c64a6e05281c2a5331e6c2949281252f072444e81750fdb21143f6529582a61c7422e84f0a527074c0a352918e4a0d522b8c5590ae10eb601983aca51f15942b084e8a51b1734301528b8c7618e42cf5289871a048418b52878ab21e6c2b692858dc64a0e44a88cb919a232a940c559039214a42b64bc1975e2ee422e8bc0a4ff17342ff527d87fe106477752058b7248128a7cf71222612248a7527b8ee61dec3ab5279872200b40839207074911e63438478a4ef055c0c44fb38f421d62789cf131f6612247d35275993636042448d5aa4e73d1c86c8489218d49c68148f290912412223cc0f308f149be3d091c124b6167a763cec71cae122475f435787160d5a936c1a70362051a935c60f00fa162412488a51017210c4055269835e06f40a35267a4ae49960e681b10319498e074847aa4c3496c92fc049042549762b1856508e9496e2ea85d10f1d49661268354858f07741635257839a051a92ac2a91609494e3928356a3831e848e05251873e11e2927c5c1008217b4926c067249722ac3e1c88f0f854926090831ca48f0e6c2e583c4a48b17341075243813e0a2a1acc38b06b149061c5872506b148fe0ac818ea47b18740458262a477152422c52398f261a443a05237839e034a14dc38f053548d62db81eea43f01f4307809b243e489273fd23504d239fc1368ecc84d345641348e86a46b39e474782711d3545ce13a9172a467169c2f65231816a255a917c60f0c2643e2916c2972457190431f859ea44b076c03e824aa447488c9128ed907fe3c02912d223244a0ff476e522987b2169c1d2522784620c6c10a52258806488e7768eeb082a3b4a910c411081a0fec87a521f900a1f1a90ed21d1bc202dc746521d817202f46cf521b8452086c73952199b9e37c410e8e4aa42f3e041119024a42b0e2c33c867d06b5484e2028401222148460ed80810495213e447884ea41f16e401c81eca41b16dc35847df911e1f7a905c755241312b4359520790a21f8642187e0a40b00e40f54e419c8239242438e24a407105420b8daca403164c2ca8730a2ef175c8bb51ff81fa05d28fec63507120aa404f8288a3f702a406951f98ab21e74225856ea3ef035c3ed51f5a3ba1e7c3c74821873615941e346f78dee1c243c740d791a62082068c0d7035603428f9c03503d947c61538976a3df03cc23e4303870e0c0a8f6c7bf109147ae01380231da947a62d981eaa3cf0e6c02783c6a3cb0c248bb42cf803e45f4167831aa3c7056c0ab83ee9023239c40851e19126477e46d87e4a3bb1c8438f859ea3b718543215033a0820ffc81951cfa26a440c8e790f2a26b44d420083ff1ded44d689a84191dd1476630c83ed0e4e167a8ebc5af0e0617fa8eac19d0189474e39185430eb947460a884f2a39f101c1ff8ed4a39b150c1bc875ea397388471e84191b5147268e49103082e3bda8e4c41508363b528e3cef3228e106487f4899913622628e2c71d02a60cfa8e1c38b0e5a470631c878ea37f158c1c5872f0f1d46f634380f305ad064e33b859f0d921ad20c8c191034e064a8ddc2e70926037408451b98b8a010c1df47bf91aa1efa8dbc63d0ccd46d60208066a3671c943c751b18f421d5a8d7c5910b160f128d6c349038522ce46288b2a3571b5c096831aa353191422943ab803600341d551a78916037c08447dd916a1f728d2c6ef0df61e3a8d1c1ab03520a6c3c1831ca34318f414d519f905e239c463519d8e4614228cdc5b303d146662fe91978dea1c1c3c74855873a2152454c5cd04720c3c335c0510425199633287750cd5215630e808b07e11ffe84382311f31038e07280e303851fde45487f68ec30e3c14c475f8ebe1dc43b047bb8f761ffa429c88f10a91ebe3d788529153234c45344bd873212f2402c8d31009208e09181c28f671ecc45447b78f6e208a8cac39909660ea23fcc8d50ff1464e2d985b9222912f62da84bd07590a561c78294a3231fe446a8806a31f12cc8c6c3990759462e46987f6a31316cc2dc90f6a30f0e641d5518581d2128c08b51838192460644b87d591761f528bfc1cf031504ae093812b003d45f60948125003d45ee08f811d003d45e6391815b0a1145de02a82128d73039c16b46b38d72163c3595175a2ea2db41918a6aa2eb0c941948a50a2e709e41358fd4a2e3194432790b4a2df039c851c67d05ad423684690930802428a846c405082e42328b6c15702b60fca852d16d214a1064846516d880e100484b50bd883242f28b5c1ab0366063a8b4d1691d9a105c86e51698832105476451678b2a0b3410a51658ef21dc41298358a2c71de43b8815906ad458649a88f9055224228afc0e7003e167416c4649a2be193c3249014a2bf405c32890de97bf45744db8bdf088226c24dbc439087a10944db515d887610fc2148bd2a2b7013402881c2a2b309ec13b82711cf1) (ReplayFast.packedGroup 6 0x8d496b537f8802409a9bec6cf0f1d4dee1f393798c6e107a9bbc72906ae4dd6340878e851318dc1445373806a07ba9b0c15926c140d681a8417080a407281ad023080240d29b8c61b04c94dbe3968358a6db1c8c29d875ca66b0da499a536b912215aa9b4c035028d4d9e29793658f2e15ba9b1c24d0ee21dd41ac81b326514d8612693290efa0d629afc71906814d763d4857ea6b716d48c648238aca208a9acc85b112d4d5e088810d003d4d5643e84c8a6a701dc0685351852a0a6c31f8262a69f053c9a6c1772697477c449856aa69320443e7534780ee074c99993458372051a9a1c71d07ce13ca039c07301a14d068be831ca67f028c210533d81524cca99dc1d50afd4ce6397850c8297052c0ba530d8392112c157809323f24c3444b819d0faa031299bc3b10d8a046c2645335829e14bc0e4889323be02540bb533380ee4cc60e980cea65f048418d532d8b1e0b5a995c72902ba0b441ad5329849a1d82989c6230f2a14dc0a8871707ce1d0c98984f2a64f22143f1532582ca142a991c74311c71fb44715237815248da990c04904214c7e130835aa5774aec2b7531da3aa05da98dc5cd04214c660e885490afd4c5e0ad850aa62b122c87e531390ba2382986c1c92619196e0e681130315195632d87670ca94c460548760a61f00c40f6530da3f24c2e8f08176a61302a497553078b5e180a982d023081a3a5a981c40b1d214c060bb91e10add4bfe31983b108414bf63d68846a5f700c492c52f9826a070a97bc3b107c14bd60238078a5e7054438b845d09e14bc644c88bca5df218c3e752ed81520934975c63d0ec14ba64318420a5cf02a403c52e58b96180a971c14501a11fa60e387e8a5c316c41d347e9812a05dc06487d50fd14b7e96d92bb8e864a764608892a52b213c3f9480b90161fd2935c03524b316cc0f6524fa00e3ff420c8e8ca49322844484047808a011c0e1524380121fca8c1c44b230647e2452c1a5114948b62d692b0a4531c5c44d52278062079a90fc4871e35374e6cd8df104e6374a7e2ce99209e09cc7e2521381560a528f8c63d052d2276420889ca3b320e419f51d181e61a1c16c51c98016005408b51c783b649aa8e0d22704210b3e1c682cea3770e3492451a3871e48b2478c3d3249d23be139921e84d309d4134456d8f3615b2476d1c9238d23ae1c592ba91cf158c94e48db8ab64a5246cc40724252356013922891a71c848e048cd8712490a462c38f24b122ee15891f09137156c8e8488f835a468a445c39d23b1211601691ba85130e24144424b83b6092a124c1db049115be2ac856e877f0e4c1df4305870e0c120fec1d903f907e60ec81f883f707640fd41f783b207da145c38905150c1e1c3830686030e1c180433d870a0cf2146c38905190b260ee82c888c70e5c23143bd87260ef2279c55b09e5107e2af841e8fe321143f84841908a210241bc845106d205e42288168fb321143ec41a59136069243ac89b10e91fae44d87ea90d7226c435485d9136222a3ebc89b0fad210e44d885c903f210c40f47c590861f12004c88f00111f3644787cc917322ec45c4869917621a242dc8bb10b5203645d880c90e72334439482b919a20aa43ec8cd10f9216646688589183236c46c488791b6221a438c8db10e1218646d88609077236c41d482991b620a2450c8e711411ee647387b8910b239c442487991ce21e2431c8e710c520e64738838905f239c41748b5916a230240ec8c510391f2646287c89037235440d489f91a6227a3d6c8d30f5921be469886e8edf23b43b748e991e21dba472c8e90edd2296477876e914723ac3b748a191ca1dba2c4c8a10b11227e44f85888feb22942c447f3914616220d2c7f303491fc63fa81a48fdf1fc40d247b98fde0692004c7b900111ed63da80088f631ec400447ad8f5a00223f2c1c90ab215bc44988db0fca053c0ba88d90e321d0444888e710720b9c19f52dd806e12e48c6433b870a0cea19fc385067d0d061c2834089eb156c27a44f18ab613c2262c55d0989131e2ae84c68993157426444218abe1082232c39708c94b6e2ac856c8ad315642b4456b8ab215aa950c23325414a461c59290875b0e641d6519d8ac64672929c38b24a5498e1cf9262a3cb175c8f251f9839647e2908c6132421478e1ce91e2a3df1a1c8f752d9809646ba8e2c385238946e61c991b8a3430e3c8d0518f8b62463a8bcc54322f1465601b9194852f0e3c14b429d871e0a72282c5630a090ea61cc83a8874f0e641d343ef873a0fba1f6c39d07d90c661c68318863b0e3418e431f871a0c7a23ac39f08e90d6e1c5835a86ab0e2c1aa435387160d4a23ec39f08f911de1cf847689a715942694317871a0c5a18dc38d06350f1e1cd83c6878b0e6c1e243c187360f021e1c39b07850fc61ce83f087e70e741f9447b873e11ea286c5630a1914262b185088a0f158c283450b8ac6142a8b6c39d22d915fe2b0857ea5530e6c9545165865e459292ec39f24b94b5e2db91f2a3570e348d544bd806e12f296ac5af0d614b4e31e8668a5a3037416391f702114b3e06a804d04214a6e00f816125350a6610682130ba20a62966c02d07494b2e90383a4a59312d435952c781be49e2962c5af0bfe4b0e2ca86b0a58320d4440c89b110120ce4668832a57f01340e152bd8c7a198a95dc24d06a5)) (q (ReplayFast.packedGroup 6 0x104a365475808251baa39c61d01160992a38c64b0bd551be42887c500cd51b63e18066935f16e44d7546987e235b2a32c60f113d518e11891f2a89f003c8c649b78b260fc24d7c039230d26ae4d589b717a610ac4d752dd871a0e3c956c5d700aa08528c7c5930026085225cc03709720ea2662c04b078d33062da83a6997f00341324cbb81e61a1c16d4caf8b625172655c037231d328e40b88e8993f269c1508b0498f700e41d44c3d8ce20374a2f83271817041c956869a96532ca463d8c3d193e3304a27878b0ef2328c05a8c0b0482519465f4ca3993e3304a27878b0ef2328c1208cbf0cc6192ca314ca39946329e0dd81ad028d328e61e8c9f1982513c3c581bf0ef206b411e823f1816033c65f8663016a192c4c44c7b987a327c6608c7b289e1e2c0df8779035a328c653823d047e302c0678cbf0cc602d432589a499470e2c1c682df05da33146518c9d8cfa0b52594ccc128d233141c6838b2796328c3c0877928da51a4594838b289e1e043bc837f06f61d5c0f08c3d08324b746574b29a8d20e341c593cb194600d43c08779071e32ac0f7858d04be330464e8b29030e1d5c1be4cab99820e341c593cb194651a4a378c9d1652061c61e841b19752ca6662878107161de4655875905ca1ce419b8b28a8df33143c0877904fe3304a36c75919560b94a35c739167551a666084bd195e106461e54678b5e1ad2a32c6630c962cdaa31c077131151861e985c100820efaa2cc5b5075951561e585c12465514e26594518b960f1aa27d451071a513ca248ca3241e32bca288cc528a631eca2c802d09265154338945f858e20943ef8106a8ab51241738ca2a8a733141c5838d279600d4a2a8ca303da0b842d98ca728a60ccaa27d44f163951760199186a8b719c434d545987160e3406c80dd05a6328aa2bc5b107595146a2b81bb035a514496b85b703da00c43828146a8a3483c657945728a23314a2a8c7b092651643868cbf028a139460583d9167d5166a28945528ae06ec3bc81ad0f0e1c3c2d981ed0062051aa2bd451071a2ce41998ca7064e2912a2accc5071a00d40f685b3197e514c59c83330dc2329aa29c7790f0e04f43875451a892328ca278cc505ce0b8463d813d194d513ea248ca3071a4b5c63d82df194e1c14199544d8062512e2db81eca8930e2c1c682d505a6511e2c7800f03d951161c6838f2887012410653db8c6a4f6aa20c3850e322282a1fcb2b06c62dd2238c595078a11c4269543d8396266aa1dc39f124624bc498892908ba0f9c28c9136a8731e942fd8662a6eb1a149ba543796d22d7c223898aa86b1b041608325060150ce38c8742a86315cc22853b7803e4a9c9db542f812a071c0bb542d8f52075c226857ea8571d8414d82510406167aa14c6bf0dc5509e3d687db020d4de60519378a84b1dcc3c18662a847145438b879703924d9c1b793c6a843072c05093d30ae11d9e050887f10f221a444884210ece502aa0fc1650e5e14229e4c7972791507605280a7003d506e0ab8155029b01c4036801e812302440a68176a833053ca0bc719067d50561ba9240a8271b5418f54118f2e14542b7540f8a260f9c2139132a81b072c21a939aa817072c2238570a8131b1408d8304907b20cc41e53238a6e4c8aa03c83b11c9501681683cd2049500e94e8746a6470da4991489d913a4b6a985c1c902a2145c98592daa8031b0418253ff825a134a9fec717257544ee35f86e6a1eb05540c440f1a446236487a8419227503b607880ed03854fee313862315c52886295852d0a2628825c4c7190e2e2e229fcc5f70cc94fde1c5815903854fd629e857ea7e705641ac53f189c646329f7c7710ccd4f0608d93c0a70f0ddc9c349ab884e110421c89aaa7db056492953eb8cfa1ad2303c1510a3a47fa1a0c71d06811816302858b0c0d4c760e387d70fd64c729f4c095038e11049b393e7a30203129f2c24d06b1069608d86c5034a20d41814115815a082414d410f821e045400f53d9a7b2057c16953e3807e07f29f0c11303194f668de93d905a94f7e30d8262a7bb072421f9366a7b70aa432b53d98d0a14229ebc29504b245f29eac2cb254d4f4e20f93d190d2225a9e7c2c123894f36160833ea78b046c9e253cb81ce0b4a9e4d2db278f4a743a053c58aba0e1436282c1060620dc4744b118142027c58852bb8f2e4aea9e1d29d0add4ee6953829aa3fb0e7c1ce85068683091c8fe93b906814f063628302a77f1a5c07e8f70a6ab4d5443348a582361b1445253bd82be070a9dac7730eea4ed29ddc7eb107d4ee641d8812a647053c38c932302ed1f9629787e4a76f093c3b053b383fe0a5c14a878327654ed60ff829b276706e418e414b8012202207cc0f902954d760e8935ca7631cb412a8358a6ef0e2c9bb402f805e011c00f53afa53a4b6a9d6c03307514eae05280d2a75305941ab5033a066407a9d3c58d0b321ad29d2c5b703d14e8e0f381e9001a4e862c68260a71f094c9c7539f839a063a9cec88711254e6e05080c4a733090433253198f464c629cbc1cd03114e563d091b6a6531df49945393912215c29c8c12309a54e3e165801e8f6f16cc30147b58f6e1ed29afc14f26bd4e360aa8157003d4e2e1268280a6bf0da49af5389910e21929c3c15924814e0e3d19382a70b3a5c74883fd1d254e0e392875ca703) (q (ReplayFast.packedGroup 6 0x10646a88d83095653826c1c41b1b0553963998552a9c7101c63754e18ac60fbc1f6800d0b1a4632a6fc34306f953762b285632971536e2b2856307820f0c2c9801307e553661a1837a8513028c14454d7863a0b52a6ac0352469534e9038102a9a31bb4a67d2830ad14bc61bc875c8cb34bc432c54078e3a501c9e754cd832e15c2a65c2af156d53261e183c10016162c8c354c7850a07eaa62c5650ac6036406f80dd18ca312c343847ca98715942b194baa98311fc249848918f23194a5fc67b24b952f60c4854ea97703a423b54b9873e47ba68ec5eb1a3a0192a5bcc5b255230faa5ac04b078552ce3cb8746a70b1cbc0b28358a06b40d49c24f1d9ca63c742008f1aa9631564293868f0ada52be94186e6a3671e848d954ad86560c728fbc0dd0ce20b9c08391f7059152ae2be80cd08ad52a61149470a94f010c0fd54a18b9a5152a4ec83b067d526e3c18660a9271c8c282548d84c2164c10854858c3a0fcaa3dc573089d51e60a18137038551d62a6815b0aa951a60ad850ca8bf183c1399224a8ab0c2410953ff8b864f8a9b4c7f90f614b7618482d6a53f188c5eb52958c1a490a8f6c08901160d628c7c6d727fd36362c6858b078a35ee00983f09ac707ec15b881d0ff5356617e8c4c9a571c149054d2385fa349a690c3ff18e1001e00382c89a3b0aa40fd4d198e0a1ad266fc7050d6531de02b801e98db13ac2324c4581ba00b4a2f4c418f76214261cccef18ee0e2c1c682d305aa16641c7801904ca32140408c6d18723104622828505da0e3c5724c6d990a30e41c5838d05a60b542cc838f00320994336944918e2337c6298493072202040ec8c4d188208f411f860f180631b446a85c32529337e66f85ad0b52354a66fc38b071a337c2d58c9d1b21341e33682d49a07199c3024cef87160e3464e4cdf857e340a642c38b071a4f2a15ac28505691a6e370869a984b17046124c5980ca30d692585ea984b0f3c32885ea980f139c22b4b29914e17aa47bc2a11605184e2e085ea895319ec928408196520e341c78081046a4912251c7010bf90efe8da83bda3da0e92162c0b500c106ee01383a523da0192040c9af16524b741c6838f293a3634a4181bb04ce0ef460382170462346460d8d1d290a0e4461285c1008233fc0ee8c350f5e0efc26080810c12164c2cc889f042a19c433a80151a56348c250925081034b7468e8c1b00821ebc1df84c103ba34640138391071a0e3c2518d2b010201ec00987ad042a03842ca8d23095203746424081900a07741c5838f04ca184c1f88ccd113e34840409211058a1eb2251d2dd1a3a306c02087af077e077468c8027072219c447b8c85113e184c26081dd18364b7468e80411a32009c1c8838d071e01ec0098019042a16543d680e11a46128c9284c35914e51ea47bc67103ba0e4406e8493074a211c44f87ad00f6184e1c5838f04ca333430983f11a41202e309880b24210ef61c6838f2566527461a83bd1806106461843bda90a4b74a4e94830f1606fc3bc81ad077a33bc68386631ac6192c0678c59016a0e2c1c68989132e0b044c743bd837652140f08217293a520c61a8d8d037e06b46ac8cdf019e31241de80b511ed356661a8d8d293a520c10b81bb03c207741dec02725ba30948c783a5037e06b40678d59188a0ef46bd518f804e51d21dec0410b82009c1c8847f1b161b6c35a866d00ce1ef43e287af113e22b41de83e90bd6192c8c74d8b804e23c26bdcc770dc223c26acc0410b82009c96e8c251ab248cc2f586db0dc2191403387bd0f8a1ebc42883bd074a11fc2148419082e10048c78d7b28fe362a8c7c38d071e1ad42ca8599042a004ca344d59804e51b44554c35a906527496e8d3b184201041e9822b180e30d467588ab0f86314c011948c980f0e341c792b28377520c6c6949d25ba463c6038217046206ec69d8c2100820f4c61a88ab0f86356401080669ab3334c6758d190f161de43c392351ab21c3c3708d530cc6192c1368ade986b4b7469d949d18420f4c2e08ceb042e36342f5864b1aa506ee96e949d184a515460382310376009c10b8c35236a01ac05a8c58986b009c8da8cee980f0e341c7820d00164a7a0ddd49d183606ec2db81ef293a304c8c78c0f006a301c601948504d6305c16f8a9e8377527460d81bb0ef206b43c3870f186a524c9b494a1293a51e496e8c25253e085c91988ab109e0e94249949aa9435274010802d2937301c0f7858f29362ce41708c16a53f0e341c7929f041d30961e583d9184951563e288ad28aa5282a52d36903dd528e00581eea8ab4b741c6838f0b1616dc1078217046251eca5184191b2251546b154a398b231dca2ac6e128a951ee6938d1d0b8251eaa50d49d294208c40f781bb035a4da2a50c38d071e0834a4fc00b03d5463e1c5838d071e097c8c7825c9b1b527c6a785ab1b19527e2d185a71aa552761199444a9370e2c1c680e705b552661548afaa92f13dc23a549589263c4aa49cc350dc2306aa48c70f291f1b8459c548d816a0192a45c5990d61522605a87ad0f8e026aa43c67b095303a42549250a90b0e2c1c6838f05aa0b4c2ca80150429340e1c5838d1ab2327468154839a9e52066c6841918d951fe2b98458a8fb1064622547b9a3a338c1e59470a8f34b741c6838f0b76170410a8049184951de2c98214a8db) (ReplayFast.packedGroup 6 0x13bca6e8cb901be118c081846502ce054401d85df0d321ccc29185531ac113be2b28d5e807b170c2e0803d094232e42568d610b0a11fc684813d2a56037c34d952507b2009c2c083a5108e21bc23284ef08c621443e287e10e0a2ffc2df85610aae040c0b3803b0bbe54a201ec5c10b86342409e952b0e0a1a6ca9283d9004e2ffc2df85810b0a160c2ab94bf0d6632e4399848901be0e944238851109621bc3f087c51166118c232810302a200ec10b85dd0b6e07a4133862f2a3500ee0358067038e00f401d8d6b0991342668f8a4d80b2230a34dc5c10b861a6c5e08a4d2a4230062588cc0949b0c042ed82ed03f11a6e2dd8c0d0b82170c52643018b86170434d83012a4a16ec6068a4d99661b7e118920e860317042e192c9060211fc2dec49309125484a5f8cb886034b242e085c30b0215942de830125523c4c65294dd258e32e2180d2c9005a160434d85c10b860c04a9085bd074a211c06b85850b7632cc36f8f131a1219f416b80150462084a36fc2fb0612342406e82c68b7b17042e185bd0d350c062e085c30d360c042dec3d9028a2fd2180d2c9005a17042e1869b0b7e16f42c085850b76159495886df0bbe0c041e08cb2860300b41d2884d116a1a741908bff0aca155c9548231149a228c4198f131a120c041848a42949b08c42b1871714992ffe2b28c0125522ffa964c69b0bb62bc211bccb3046e0124a2a51838d520e0a6afcd092552329234dc69b1186347a65cc56519724aa46af4d1f8b8617042ed8675162d230e07b92688d37347ca6e85c129f2357c09d952b2592460c06f85c3178216042b085db020e1f743ef884d11861a6ca90932d2a4a0e94a98845100ee5132996c4b126591a6e2c085850d354cb63bb878528b25402964c5c10b8611fc244848b2a4a5164a9051838b8617042ed81f900522c5a68fcd1f037a1e1418d85c10b8616ec93494f91966362e119925e9a3f176c613c0f703f130362b283c097eb159461392a918192f062b28d1f255232a258bc565296d2c568c587bc95e304f46b4473d992652e464141f983f219d439e8c3a9163072c8c1473d98ea31bc3c487770cc6311c32594c318ca15942b184af17811cde0ed85a328c907e633a8c6f0efe1ddc2b281b71ad21cdc39987570eba4b5ca6a827f042e099ca0a8c4318ea311ca8c860f0b46192c625862f115e22c48c587b3027a313c0fc8c3f255208cc62d8c050b820f4ca5441f98b860a1417e81f88e6f35a433a8bf515e231bc3c481c10eee15842b18c6b18ea1cdc39e8c7918a216dca6a827f28c61d846218663188e30fc142864b162a145458b4af198de1e240e081bd0eee1e146c5831d18d631d46278c3f0e6e1cf463c8c5129aa45bc13f8c4b0ec2310c3318c4705fa0a143258af09b174cb496492d70466085c2db8565255200d463786db096a463463a8c57180a316c2d18d8aa65b31e4635873718e92fe6073932d26e52fd633a8c6f0f121ddc3318c4717ea2fe46354bf58ac653845fa4bf9988e2fe4a70c64b18e92fe62b0851317f135a633a8c3a992b1284a5f46759ad219d4a758c9529c212aca7654e1a9c253b264ac67529d6106c64a54ed8832322a252c4a5297d53ae63786751ad254eca7594c30b4653a42b0856308323354a928d4903b601f4139860f095e0e5ca8184130f8e22bc6a3813b0a9a153c611873302ce008c317951f013553aea9d94ea97db1a545f646759ad231bc64c86750b4e54ec6ab467598de35a464c8d511afe53a466d950d2a36158c1f686090b1a54ec6ab802b0cea211c1d28417090e36246c994e729d919d60ed86752a7f099c9b9553b89665382a9cc2851ac554d600c8116aa3715942e185c12a6519d61cb8805113e489433a866f066a344ca8c8d92aa1b536c6b283d32a7d540e3078805113e517c33a866f066a3414a8c8d5aa9d7106420d8d4c9ad335a4a8d84af2a0635bca9c877f0eee53ac3ac950d2a6954e62b085632a75540e25784072a72540aaa1ccf3080e33eaaa0cb8105522bcaa9fc13b186554f60b3854eaa77061c2a75539a9ce12eca8684191a8154de2e1803f044607eaa9ac4011aad54ce6b292a91985539e0c385610ac612eca73553187b20f2c1ea8d5d29f230aaa61c4a7298554be1e583a4aa5b15842b184b72a165432a8dcc8f080e32626b4cd692a3554ae2b285c30b8231f49548c8caa53285c28b8be0aa3b1594a644d69aa3a35a42599502aa4f08a467b55258aca170c2e0952399624aa469e55218aca331c9548d66aa3f02c43228454aa071ddc3c295029ac315942e185c1197a4aa46b0551daa3612f46b4cd692a3a10046a6551d880a35a66b484171a8153f6a2c94fcaa3732542028c8eaa3319f4a8bc0e705b1545611e930eaa2700c40f755118dc6543e46588a2aa1b15840d781b70ac612f4a5e550b8eaa1532a84c7890eee541e2b08663089d538e23b925d002a16544104d8fa5061baa6b5c87d0fdd31be6378d6b29c6363aa82c04b1041540e09e95018e1e4a3aa27c58f289d53fe2da84b1075a12f4a7ed26929f71c1494754f98aca52d2a7bc4ad29d553d60078476a9e712ac1d354f18b2a0b5a6a8c5650ac60fbc1f680190b3211f2637cd5118dd53be073835b06fd53b614094d4a9d715842b1854ca9d3158ca42c08b2909539e3aa85509b0719f416c4d519b1e)))) (q (q (ReplayFast.packedGroup 6 0x362e3ce862328064f726b5c24123d135860ad85089abf1e0c3be86892515347e02983c288e306c40d4818a824f005409384709a3318541f94d098b9e0f1265ec04f038532e6102831c996f2e842188b929963073c05381c299430abc5584c95996e325465883d31941325665b8c951c420f3c7134cb7997232c465b8ca09973325470e4cb799620f6c8734ca199424402658c3d7196132d665a83cb0792452a65ad12f07aa448a659c5c303f532c61ec83cd223d32861ed83d121d9325664a8e3b079638ba64ac3d5079238c2636c3d9079a3ea2617c24125f506d60db81b5181b4dd416c4bff8a2e4b6a5fec5590aba2fba5e0c2c105e52c5e30e808b0a860fca578c2a9013e112c9f391f89503028421b8633084129ee04484ff07e529363ba877d0ead23f60e988e7029a158c9de48c382a21c6a459c8db273a15aa437c1c902e91e360e5843528211c6e0e481768bdb1e6c89d45bf9ae253a466e45578ce20b1a277c3cb259913b646586e689870d740c444658cfa1ac21dfc5db03f203dc23285db03f2130c1df88b30a46230c2918c23038206bc1188c5719da033c91844c3877e22cc2618523184608a467644c3842e483a232c4b129f90efe5e0846509860efc115803d0796169c45985db03f21a6401680df09d90efe2618465178200f41e585a71166176c0fc8699005a037c1df84ed874a21443f08523183e301417484ec877f009c01e83cb0b4e1a641df44c389862f0401e83cb0b4e22cc01d85db03f2148c34c802d01be0e9442888490fc21f143d991b50bda301436d920b09de05b408144c388ca22cc113822b15e111962ed84c30aae119410b8145116616fc0d783a10f1a1e240e081bd0eee15843c28563019e16dc58b81e900160034331827f0ec247042c983f30ce7113c5ef91ce8bbf09fc3b045bf8cfa0c2416b82d5002a16fa2abcbc10bb6130c09e8d6901be1a643828465042e00f41e588b30bbe00b42d383a510a21f8429192790206155c6748229183d155e0b582e31895130e23288b30a4630741148ce488cb00f41e585a71166176c23281f90a461a6401683bf1809119645984650986148c60e44ed82d60422261c5db149a19d2232c03d079600ec2d385db0cea00a434c83a510921ecc2f685eb10a21f144238bc101be1a2c45983930a4608c48da8bfd08ca130c2568417185d130e3cc85650aae29ec54086330986543c89d446590de19cc23284ed0e3630bc44f84ad11f92f0601e83cb0b4e325445985db18ca19d40148699074a21443e28bc10a4646d46164bf590f2231a5e0cc950a46549c6164b178b6e08c40f64af18a4630524fbc23300f122ce2ed8821aa1232dc61f8413198516fe184878d038216fa3edc24d28291a6611b86990fb611fc07b85650ac620844fb849324ea22cc66349f788fe15942b18cb11a9222ce1188477288e4972425c58f03d9208623f80f7037a15943c28563109632c44108d48909711fc07b81bd0aca1e142b1849324ea331c410c39f23de4974934831b0b2a362a3edc699046e11fca5f8d4908fe52fc6bf869b8832530234cc23708fe03dc3bb81af036e176c2448485091632c46ad8d4d0b6e148c4618705046216f490581ed0b2a19f4697800b042234141718c5703124af459c816b13a2178c4fb45bd8b6e346211bc5b9046d13be617849f804a46d211bc47f074d00f601e85a70d3200e42d0918d007a1694a9085a70d3500f62de8821093e32e425583991166548411b847f007a2fd42ed81f9004a03dc90784ef046249a2277c4ef196632f442594db0fb632d44378c6c9167208425885bc909713bc081816d162d2086425856510424aa434c83910b7a11fc01e8bf511aa21243d983d9007652a465048218d320e442de847f007a2fd446a88490f660f6445945bd8bb607e44108c7b0b7a1a62410cc7b0d320e4401e8bf511aa21243d983d9104222ce01d884b295233c2410c5db03f200f45fa8af119720e5c45995210b6e2ffc606800b0072208434c859511aa21243d98bc10d6930362ed81f9116654842db8bff15e232e41cb803d17ea463434c88d510921ecc5e086b50b2a30325e0c03d17ea0f6401d86db0e0a48cc1158bc097ff2bc465c8489074e1a62459caf11972176c0fc848b15e232e42b292a9007a2fd4459822919412bc62b2856329c522ce2b08565072e22cc36d84e891671a2c01e8bf500761ddc3c285db251e1c3c45985ed1156213c46a8c7b0d3122ce01e8bf507b21a64198920e90971594a99469b89621a662b295228b0b039c08b44ef81be03742c28cb90d0e13ba2efc309066517762ed95088b7f0d0c14c45858aca158c06c80df08fa32e201ed4f9007908de2b285630cde19c465c91ef09dd00f6659803d0b1608cc987403d8eee1e142ed9505196600f42778237178207e429195210e1e1606176948e860310646b2403daa0a32cc02481bd0f0a0afc0a2831b0466084a01dc5bb0b86170401d8bf52a0a00f468f4237aa0a08da01ec5c30b8200ec5fa83010b7632cc119930f0a46163ca9082ed05de0b9c5e0803d09dd148e119944c88c7005416b403d8f1207046598d3106120b5c16a801506861d8410a403b8bb6342457885c10b8600f4a90869b2a4a0f64013830117fe16fc2c085850ac2155c2b1849305ce0e944238851109a21bc3f087c5116a) (q (ReplayFast.packedGroup 6 0x52a6a548951047a54ce0e987faa95316cc4a8823d1c9608c47db803f0b6e464c2d08f05016a259410b91570efa1dd44b58331157e1a543488ab503762b0421787570a8a115c8a449518b6616dc8ab858b2982079c7b9800b00623c1472580b512a254043fd81cf06f652a47db821b145d52a62c5877d295251541ad495192a2259410d82e71f6e515483f4fd59faa2af2a95c1b9019d54a61e983d921dd492e9258064a0bf15143ab4fd5a0be16dc2d987830eea1c3c7ea55278e3a4922568caa115a61a44568505fa0be3f52a92c77d0eea2a7c55f86910d2a2b0455a87570a8a14fc1f68455239d417e198905ea4332a641548966a0bf16cc2db858b2982079c005803120bd433e1149218a0bf28bc54f82291c9e370490c82e728aa37fa3ffc7ff219e417aa91cd8f0ae154860ff9410a19f16dc86747fb8b1a162c06780a90c851f263e487faaa3f1b04375551b82ca1432a87c04b248d54361558a68aa07259c1588a2ea19f1df43ba8759219d53f69418570a9db02a4a5f54db86622b7a867c5b3219e09e413b8ecaa91f05641ab4fb99f72086c72650cf957a188c560505f8ffe417c2db90cf0b66455c85a82eb29b62a7a867c7ff20be523c86754e38f321b0432986eb119622daa70c0a90529523e3be87750eb216cc8ab948f29b709d4782548f8b66163c5608a9f05de0b943488f7320fe2afc19686b8a19f1ffc82f90cf04ea16cc78250cf8ffe433c82f5463912e22e432952138e1a1812867c5b3145e433c7db821b244e392a867c5b32952523c7f59463155a0cdc83f505f8b66437a3ffc5b720be1ffc594877d0eea1d642ed87830eea1c3c13b82790c96433a5fdc62d17f5433e7678bcf179a1a4459b505f8b6e433c3ff85db0f061dd4387877d0eb2417ca71921306da2f442f08b98a4272ce42f08b2aa3db2b941b68b06a0bf176c3c187750e1e16442c7877d21c6421c370822714d6078c59c82e105da417c7a280e72a2e0b5c65c801f02c20d6412c8bcd05462c12867c7ff0eea176c3c185b70e1e2af47eacabf1f5b17845584ea9953e37d65568363158128e655e8a2f0bc62afa3ffc7ff14722ca413b82790b1a16e41188ea91bea3b0e76183ff1d7d3aa613b82791d7e484c1ff8ec29653192c55e47ff8b6e3aa451c877d0eea1d6410b858d0b7208c411e87ff1bea2ca47b0d0cf21891ffe11e82310b72085c19087ff165309d4a7182af054639d476e8f971b591ffe2dc82170b4243143ff8e1929da536c2e18fd5050a2ca4a704ea9947216342dc85b7046208f48f694fd1bea3aa47148e39080236b2754c5b90b6e08c48f68fad29fa1df43ba87590b1a37d42c78a9f1d52446417282ef20de540c7a94ea9807e163c1ec914105ca0bbc7b084011d523994a81c32b0d713d8610b858f0b423bb483a8f61016a1ae40dd832d15c71a5c34a8ae2aa03069c0d980cea28344648a084011e1153f62c78a9f242653f4a80840122320b94177906f2a2e3d4aa80cf0905ca0bbc75495171cc9484e2c6858b247a190c90983f0a9fb450417282ef20ea545c7b04fad8b1e16347dd8fa529fa37d47d684011ce953f654f82e505de3e34a8b8f10a3db08f42dc8217064243143ff8e190b1a47b47ea94ed1bea433aa76d23d219f3b3420090cea3db0a147cb80b51d992ca67cb918b055e2ca27cbc02707b200fca9b8f13962a01926fac77d23da0fc26dac1cf031128e6789864b147209dc55e4a399e26192c3be87750b6e1d6451c82791b6a087473794a91cfd36d63168a949473192c2dc8a39043a08a46da8f97083239ba6dad4c10b6e523ca3181e7154600c470d8db505ce37d2a5bc3cb1d813c4e3be87750b6e1d64a768f13296e0ab4a7154b794da0db45224f13a98216dc2dc85a1218a438c7a294db005a124c1d288471092462c3d994b71e263e642e194e1054617aa789c5b9218a53047a285a10b6e438c249948f28c6417c1738f12a9db2af451785e51561536e1ec83cb29b63862a75c04b07890b2633880dd0591523e2c7858d0efa52a4a478359061203bc16b54b7845252daa71cbcf06da2cdaa70d5371966386402194dba5b24332a54c58d0b1652a2a60c03503cd52fe0e780cea96f489c70c54b181ba155a68ec03f108e2144424918b0f8a1ecc68e54ad855217aaa54c2910422004c130548f8efa0d541ab829128cb021c13054638b1e162c1849455002a0b6aa2cc15501e9202e1ca880a987b0bb461e542ba45650aa0d2c55d03494fbe3be93eea38f09cc8e342cf8b3a0b3a459c5111165511e3c994b0a843168ca5453fd8a2a4ff23b3c4310ecd506621a9420a77f14d49df47e586c61f92930d44524c106d607781b497ff07245ff4af183962bc2461c517118513be2d384eea3670e2c8d9537b81464dea9b0c37326c14d0e0a99342a5ff10bc97f52f38a3a4bca2b6c5590ad94bee13992faa4bb08ec92e4cb9825232e29ffc22327fd504609094aca7eb0da4a0c53e783a24fd29b3c1c926cd23561c888d49ad700c46b551798ac645e29eec1a70366034a9dec37d273b0e0c0ac835aa65b004494552fb80fa183c12452c989ee0fca958c035030e045a071c0e3022d49762d78701251948ce2e385c90f1d38762a08e1ca3df1b0418151b58b66090a876c373049a4e1271dc53d26b938c62b78e2fa7a2108270ec4671ac1) (ReplayFast.packedGroup 6 0x570e8ef8178a43323dc90c55c187460f8aadfccb522091ec603287bf0f6156f6285850502be4942addc3a30a661072adcc8c1119156de3ce8570ab6b1e742b455b38e3a4f12ad8cb8d17360ec45d454cf963a2da45b18b650d2a1494a67913aab5f0e8c07e8f491b6e0f4c7a855ad96be2db458e8b630bc21a541d19116ab5714ec28555a98d2a1b9aad3c1a1084156961ec83d321e1568e47b95a1a4322af2570c2ad15c22af2a31c5e128c5567e9eb81c2ab3b01049258612aac3558471e559b977617845c7559985462c342f08b04a8c71e74a318570ab2f14c43a3559581de070a852d0a51d763abc1ff8eb29c6f392c71b84071b553a16453918b294d3a06096831c90af108443188569b33366474083d31d093f967f58fe107963f92ac9cf051dba0f2c772559195662adc1d88a80ab1f392c88a83cd225956063be877506ee1d72ab0d1032a670f348905503839615c48c0d1810181529e2e294a6a27f423c70383cd213544e62b9922311b244fc87b8415227126c607789b0a957558406752e9a1ba15cc86a417b81fa05e60bc819502f525b626e896ca533119ca0f4fcd89c61aca787c14f1cfb03f494c488f85823f323ffc52f26ce47840bd46259e1e540c55e41d18f2e1f92092c3c5015a0a52059c0b30ffe1894a99958100ee16cc3c187750b6e1c3c11980310f161e2447b93d71cfa0a4c092958f03a252ac97c41258b22163c3c1888f063a4ba4092831883a31e2c3c4959125f207445ef55919d6a09e48554e7d91ee39f49d9958fab1e5626ac48b36ab1f0abcac3958d93160c944c0558b855e2672ac3c2af134d56069139532aabf074c06955338c4a02ccac0955f0b6646d43ba87830b6e1c3ca9988f703fe0a44ac38b371cfa56265e6832516d539f673e8ebb04d63f4aac3c2af131626044d383252b0a1a4434a89a9133a417c22a55859d7a09e485c555fab023c3caaf87fa9cfb09e41368e7cab03034478791b50b7216ccac0558389260bf43388c4491ef23dc15782a312ed45c68b890ab0c9642a2ac0d50d192a3e4e02a8d089b8f3e4c704821d1b8d3e4e114821b1f2555fe0e99566aafb42d470583d9212d55ee25583a8aa1b2e5415789989e1f543478782af12ad18960a28624aadf08f49134b0d972a0a8c57b42adaade0a8c1568a3c94f355ec53c829f161955ee15182ad147d55e65ca82ad14b955de0b2835a97cb18b45f2556faade29a2abac055042155ce5d1842d178d55c641488308fef170ca9b87f70bd5417e3be877520bd552e348954aaacb1a54aa5d4af0ae13776727826d1bb92fb63488becaa8f1b04a2341d183a215dcaa554a9978e2e8c5e681cb014210d43cd842127a215c29ebc1b329520a529eace351c9a0f2c71551e780a613441e349b1868a0b62312c9b10c4a1ffc05995470b6616e4a8688f704622e548f39564a5d34ba40dc93d6a5d31e2c3c4878303864f5418f51e78b6e162c3be877523ce07441c185770ead26c622780b30b7216cc31289b101a24ba2aa9c82b0fcd4ba622b92e891ef23dc4d251e7aaa6479a974c331134a18c45e68b95178e1e6c64a844728160ebc5d1889101424ba24d8c5b30b72162c0f3800b2a6626c2ab7c29f160526c6ab8956f136155c61558a792adf115c1e28c94aa1b54347878960aaab1c649e251e78f161e241e391e700265552ab6c64b220555aeab6956aaac70b048f755538f161e242688d09002602b4aa94625aade02ccab182af0b6616dc2dc858d0b16189499e86428c4b16343be87751302269c4cc85e11336189421789a90eae55c429d83ed08a6473aab8c999134e266c21785e108ae189c8a4556f81660cc4ab1556d8ca2193c7b9556b9ece192c7b25569839e559e22780d4aac70ab41579562aacb114c64a46258c4a1a448ab5563aa66255aab0c0d12abf075c227555d8f261a443734125824a0b62aadc64d157d55662738abe98833104277555790d62342aaac0532aa74d448d68294aaa346440fd554f850a471a565c623159555362b98756aa9729341c1554980aa0f12aa3c1d70ff555166508968aa77136455a552580ee486297bc3b125ee132443c8856a9b7328403b8968a6b34d642b854cb90b6233aa54c349010e4d427eac34904c528a63cd9522816702cc55e49519e0e02d472640b3816625445148fd52952074c03b87faa953079c5708031232702a49984fd58b6616dc3c187750e1e16e455f8a9f1faa2ca4a8194110c993f5654f92190f061dd43878abf2a0607fc3268b29a12a106475c464d864a2a9a05dc78b0f120b5c16a834501d6070a059c95114522ca411e85b30b7202cc71384191b5502ce594823d2a6625445148b291faa19343278967156602cc05d832b154e1b0419086eb11a2226443585711576137465092ff29953f567ea8b28a0ff0ec42644fd586622afa594c1e7006254cca814ae1945e0a9c54c4aa38d821b9a514cb2912a31ffc7ea8abd0b66254485a85b722ae164451481e315462a7c17082ed20fe3dcc073941d26652a8e2d985b722ae1e0c3ba870f0b7216345598967086e5492514d0b503ce00d40188f731c960bb41128a2892a316cc4a88217046208f47db8e4b007e52a4551953b0162536c2d985b722ae464c2d0877d0eea1a5434881bb15c20f5c3ab947b229154ee2d98951047a392c4b880b51e09))) (q (ReplayFast.packedGroup 6 0x3fc52255a5a3da03fc059863d15ca0a844c054d189b22ada958c15b031547b607f8a9e82f71a3c3a040ff816618f407f821702f60fac14f95f7085a2be21f5cab1085a2aca0bdc0b30c7a03fc10b83290f361df4318817b053e57dc57c85e7076a2c1cafe86ed11a2226443585710ad206640e48513083e27a457f83e5262d05ee07f80b30c7a2ac42f383290f362a64559817b1582584c55a86950a4a53420bdc79b0efa18c434886ed11a2226443593670ad24cfc4f185270a2a0ec455a8ab91c3a2ada07fc0b30c7a03fc0bd842307674fe4afb842d14bd05ee059863d2bb2074c07f83b323da1e6c2c5877d0eea1e0c0bd807707d60c848da85b70eb21d5c94d8215009a033a94dc121265e051c480c0e70d790fae03b81d30f361df43ba92b107d615a444888632536240435687590eae0d7429f854b2c324c7c50088c3173d4c7e318933f26f60ec426c8bb4a5371e6c2b4889110c6225446588730c621e0c34a94af0bda1b045b28b5f16c2048c1d1933f092a0ebcaef49018f3601dc0e992b107d615a444888630b1a1e2c3be87750c621e0c5cd9379267e4dec2db83e5075e56c45d587590eae048c269931711ce13ec8de931f06f50fae28785b7149905ee3be86312bee297c1f585691122224c43191df26f24cfc9bd83e507622994531931709b2274c530836b013205ea1f5c50f0a4a29343568a60876747b407f95d903a616442c7878b0f121e0c1d9807707d60c8419281e312022dbc090932f19724a6a480c79b0a5615a444988c12bc50fae3cd83eb076a24042b48895112221cc4318ba70c621e0c99f83af07622ef409184d309b2116c5d9869507461252480c50f0a5a14942898a0f17662f1447fc15b0cb50fae5cc83b586da58821d9d1ed01fe1e6c36d80b30c7a18c43c18be714be1a441b680a30a565694b0e81f1064246ec8ba40ff8ace2b0c05983b32bb202c48f6879b0c8a18c455982bd11fe240455888192c262ad434a8525074615a444a889110e6218c24a849b26f24cfc06f80ff07d60ed43d656138efa1dd435687570a1e14fcb098568a5631df43ba878302420cac99781470b6e039c3ac87570d7b12bc95843b3abb20ecc8f643e984c2020c99943b3816602c41c4879b0ab219142d0863115660af447f890115622b0440c852b0ad222444319379267e0fa41d9889f0e261af44505627913221ac2b4928126f214444a583e5262e2682ad2c5691122224c40888c1051a09b4a5955498392252aa57c79b0d2a1494a5751ed816618f4322858b0c621e0cb1395d90162074cad28b0923da2bdc51e8af9057617dc03b8819231657f41828aed02420caca0881472a9246542db90a127aa0f4c85b43058f361b0437388d1118e2264435882f0ae206640cb8421294e0c12afec77d0eea1a2c34a87590eae2bec1ae850f0a9614fc4f488c315fd2c262b38439161156960e9863d0b22163c3c587890f060c841928a3d15da01dc090932f1972078c94dc1472a2e039c94d51ed8f0618f457b91ed147a2be458385f700ee1a44afe8aed06564cbc65c82bf1a1216e42db95a4abfb1e6c2ac877d0c620e1c36086e711a2231c44c888111424d9c2b493370e2e27a429395fcabb3159c059863d2bb217dcaf255fd95f657f457f5627816618f454c55a9919656a28ecc2c10d820bc48ec88270336589a8ecc2f1104e20a441c88c9067e1d8c372419591ae06548ec56298d2e03f424c5627905e47bab12c52b0ad1588e34a869115115886295961d8f361a44b0e561f8e32510446b9238ac3b586c2b4496b92d610b44b4561b912a224c46588c10dce1da491c48c38392230a437c14f085a0724294886eac332e2c9bd8b90918715ac449809923be230ab0bc45b0a1958560418260ac272ae4b08d3d126f52f9e5608b07053e29b25a2cbe717b61a545a2560fa6864e269c4937aac1b14340d884d296132c2c2138b08ac0b046cb02560b884a5826051935582364d52471c74111c605d2b03c697167158162129354ac072c0414f8a66ac03109c21c8b8a88cf2eec1b6874728661a5c5c18467176157feacb9433165e2c8c233c4672a3557f670e8afca6ab0ec43629354abf7127428655f994d60a7c58255f794ba0a7c57b55a58f261a449ea82f110522324ad286ecabeb098404180ceabe731b47d14ac3958610e42128accabe342a484d83cb211d32d665a9117079e43c2561cac5084e2b0aa57d4af0ad14b3e99092ceabdf2664316899d0d1e0e8caf6c5b90b6e4462acbc7930d1e565aaa6c77d0eea553220ec5310746107282fc6ad20bd57ae29785270a2a252c4ce8e1d13414c5e2a19316937326e421289b29f9f091c1608fce911f091c447554d8b6e5532af4c34304bd579e3609440abcb114433244ed89da2372af1c79b06da18b4348852b0e8d57863cd857093cb02544f255df88b6134aaeec019002a02ba19ec2850679576eaeb95d912ce0a7c4bb55d992ae575eaeb82ab054a2a62aebca2f054228f2aeac12d063d4d2e286849d0aa921be9a5886e8fff0dbc3ff53afa75e52caa01c79b0d22500aae9c8cb1545574608d84c6a80714bc9b3836f2805501e1c39406a52f4a5c2b755cf80fe4da2a71c5e129c557366d48ef507b23b52ae5c69115b9518e2229462ab931e5c29392daa6ab4d5421055c780ee23daae2c1450e1d) (q (ReplayFast.packedGroup 6 0x10fc3ce832106562a9c36095251582152c55885e10dd6548c46381972b0220bcab18aacaa4b1a443ce95b111a2226429595b49f5b2a7c4b68abb13c6072421f8abf2b6e22543ce921903a61914570952501663eb4b12864d2c593eb64b6864515c20cac55386c10642278c55d81c90f3a56dc44a88cb1f5952ce96d93c9112a224c3b488cb11821b8c32594b295472aec55a9569154625b43228ae11562486426f8ab7087e0cc4a9280b30eea1e0cb1089e32c2658bc55386c5023658c42638879112258aab18c45b08ba45e455c562f83a61df43ba8121028e1c043ac81870ead58863ce921912da191457092811122218c999809d2c412a8e55d8aa3153d58b64658aa70d823eb2551cab5157e1e7434a843f2c5a2344551896d157e56c490c81d30c8a2b84a9280b32c4958b644c962b8a4a56d2551caa70c9a2a8aad8c64515c20c8419586e70d822a9aab4c96d156a2aec90c864515c2549456085272b62137c55b8ab1087e56d4448889310c6477cab489e32c562a7aab4cabb0a4e2ac4ada889110c619145599569013a4bfab15c52703920dbc8ff819d2c434bfc55955b1953e25b490c864515c2549455a8ac1157e588429380b303a610fcada88951126232c46095b10c9a589609094a4ac43149c3228ae106420cac55386c12b4a234444c843f2b6950d61608895112220cc41c9435050a0ceab0dc1c92bdd58662cd8642ac27073c38793732a0206243aa917eac07053c1b091feabff1a943ab55f9a5061ba2af7c36f0a5e1a44af1d61b25b54bce2ae92f30e2e577e44388e49f5b3eb437555d9a83a070aaebd0ad0ae642caaddc5c70bf956c63ce868f0a4e569437487690c961cfa90cc64512da4862ad2c7930d1e1b9a8f6c43126a925b64b6863d157925b64b684e723d956461b789e288d311a46b0557f8ae6454a4b6d12b267a25b2aacc3a3222a44042b9910f08363b6aaa2c5732ad525b68f6912b0f06551455f9521153e2a9c36087990bc22acc326951f11a22204435955912da559e08d907eaab31374ac8554d91961bb4345913aa3db47b455d536b8402015a8f6d1ed015244ac31e936aa3db2acc8f689670f3a502c448886315020ebcac88631283202cc320863f1c5a1e0c09184d308da536e1f38ab8a6d7074c03b9566a3db5514054912b0c7a536cabf512d873e1a1c2cf512b816607a288dc0b31c5b240c2cf46ed8d8a046c3be878310fa20cc37644f18e3a054c2784305a3160c12430c4310ecb02849aa46ed898e4f0422d82bf0d111ba637687650dd10a7e3aa86b281ff2bdc1508998816716cc14f912b225a02cc332844d00ee16dc07f8b93166a21845e491ed17962e842c6858b0efa1dd43ab85b926d62eb429f84d907da2efc1e08bb707ce0ec4716911b07b243929b5c5b907461a54af682791dbd47b631686910b6e393c8ab83d92bd944b689580b3053e03fc31e84972c0544ae059829f01fe2aec24bc44d0cc90a7e059863d2bb617dc059863d01fe0a7c7ed849709ce327a24bc0b30c7a03fc14f8fdb225644b424b89a8a25b02cc31e80ff1fb60a8424b8b06a2570a7c89580b30c7a03fc7ed84e32bdd44ae2db829f01660a8404b863d0c5a2b943488f089fb7268c1508b00853f03fc55d9559016603fc55d863d12ce575c2fb829f1582125eaa6866487672ad41d1877d0c621e0c26e8573156e0ec49aa90eb154e1464299832b265e2ae44f184791ac10a7e36d829f0e663f3214fca9f0bee1994348829f15622acc2c584dd07822adc1d8857322550a7e29884e3156903fe14f842301664fe4059829f07d6108c07f863d2bf217d4332429f81fe02cc31e877d0eea18c43c183b3092e085c14f95f915f217d457b8fdb0c5a2c1c35387570e1e143c19784df15da2bf49aa9337033221e49b54fdb8b1616dc57b8af9042e1dd43c1870f028a0cbc26f820f07822bf486783b12259125e1d980ff016647b4ad285f710c22ce45cb8ba508ce2f442db80ff016618f41d995b1174a2e5c3be87750eb21d5c7ed8a0d0392125c2b54fdb974a16342a583770a862ec412f8b8307da2f0c1d1824707ce16e47ed44978c621e0c44a889110e6218c99f937b075e0ec45e18bbb0a7e150c09184d31762283422d83a3092d56c62878525149a1ab45d844678f2e14ac20e862d0efa18c4448889310c623049bc933f26f60f941d884671785569605980ff23da18f41d98a5f14d657dc05185f5148a569434595b10d4e2f9aad8c79706da14ac316874711c2226420e55a58eea18c43c1870f065e137c528935514c547b631e8b05147a17d4430449781fa125a430c7750f060cc42db870e876703fc059863d0eea18c43c18a9915662afc2fa8ab107664cfc433886310fa224420e8ac10d4e1c3c19784df154e4cdc55b441d8f2e58921d9c3b109be2ada07fc0ff016618f41f583b3053e2c221d9c0b301fe0fac211863d076503fe07f80b30c7a47b420e829f15c910768f680ff0f3602cc31e858d0f161df431895a503a62b94ad885f700ee2cb4595841d167657642b488911126218c4309379267e4dec1f283af07622ccc5989317024627c447384d90132098459795bb04da3662aecc50f0a4a29343568b2e883b1e6c3be86310a5618b42b488911126218c43088c126f24cfc9bd83e507622ccc59895ff09b209d420e8b2eab63) (ReplayFast.packedGroup 6 0x2bb440c95fd060913d60598765266606e404e863d03de002c684932d084618e41f481950c621e0c27a8b6917422cd45c99355176e13642698ad5175a474433d8fcf16fd13d60ca807701660ed43b293330c7207bc00683f12a024cb47d68321084618f41f4877d0f3613d4920938715aa0d6c90a835d09d246f4526850d0a1e578c2b488951122218c447954d263e2d82447ca0511862ed227ac79b032a02cc3b2865d1f5a0c8421187750c7a01dc31c83e9076a1df43c181ef0016003c008932d00724ccc68482d303722c24447962b09d2134c22d867b08da1d64526835d0a1e15a444a889110e6232c41c888509ea1a546ee86e907b2125227acb79175613d45cd488f96ea2d7c12382c1111e09e473d4b0996562c8c1238d9904f23f923b2c0b300e50ed631c863b0c7a06540598783076a327c5848765265e2c4c484859f059a32d4b194b138c7218ec31e819501660a844d488f91302167c1b686910cfa0b3465a837d132a091c7eb47658c7a06543b28b1322372b941928aec8ecb065415089a31352266c4c0898b06da0c943b24b0986560c840ca8b09162718f47ed911b0c622bdc26c846696130cac19081950542268c4d4899b1302262c1b6876593321df4318842d0c9a5874af5899e88cf25dc57c8aed16121d921dac0b31f5a119c03b863d0c720fa40ca80b30c620c84195963501a2108c999809d15aa0ed45878aef16164d5458943b5960e2b941da8b0496132c24580446781663eb40ca962f16722e5c5e88467174958be059863d065618e41f486312c6a5764999809d15aa13a4b17963196d22e845c99355176d58be1958321032a1364b179630ac6b18f40ca863907d258ce1be896cac632dbc1da8b1cac5f18c4b1783b5174e2ef43268b98ac5f2cb4595864d16611d963b28afca23725dc5838aed22362beab16c51515fd589616c831e88cf58942338bc8ac571a946af849d149958965d28425172d2b5631c863b0efa1e0c0d981b9014e2b541ad55e393fe2e4c4618b90abb358045d084251725574e006826080e701cc0f7412b89a60e7c09555bf93e21a5450155b1ac0224ca095c78b0f121e0c945812b024e5762a8dc39f073a24c4a8d891cab03109c2b555638352558a7e7c6951f9d363e6c78194aaff0ebc26955278ab2549c5ff5553a49215c2980c6910f36578a8b9c52d2601446e0e595469c5b4c2c57f4d8f9fda09ac7844cb58c2e097a5f3cb8b26262e42566d57f229105c60a7869501fa2f04aa981709573022c1f84aa38ace113a4b6d1731cfd11a62a08468892f578435f8d8e832b06542738abb032a2a8c55c85fb0f061dd419884df0e1e25b43188acd0cfa459424b412d8f0632e48d5812d15ab342489684d2959b2a8c31d863922352ae64b681951546576c05986390c7638b42738abb0c622b3455c81d30c761dd43c1812122ca0c7433e92cf0cba1c3a566c19512da0cbc3188ab989be125a54dc42d07622ae42b8496b8b8e18020cacabf032a138c059819509b244ac4b6896b00ee074c31883eb17ce2a6c5548acd15aa2b1405180d108464d525f3c631092f2acc558842d092d25ae0ca84d912da18c455d8ab1156e1e6c4b58a991566259c1d8946515734f4499f496b888e25aa326c0a3085a4d521f5c121065652920cac195157d0ece2269352832b0ecc0ca8aa3089a4d4c1f543b392da0654558863109ba193455183eb032a1e0c318896d15622ad454f869509ba2ae4997863b078202cc4818ab3156e259c94583b1086219f489183a708462a6455980a307652ae6195864d9566259c218849795322acc55b9609154d0fae0ca8aa30c7625b405995db0c06125a179ccb52b7d065655f8abb153e0bcc5518ab50c7618e44b680b30f060fac190864d265e2a644818ab3057e44b42cf82cd155a06548bc8ab90a224d0c2139388832b2ab434a8ac11bea149c38c9239032a4f221f5c3eb15462ad417980b317cd536e46586e897cf1a545598be7154e1b0421394aea8cb072c853c4350ae12f9e31d86391206167c3c1812106560c6c896867d059a56048bc83ed29b6429a1f5caa3156a0bcc5f39625154e0fac36094ae97cf2ad4b12896d0f3618ec31c80b30efa2a644818ab30b3e0fac5f38525295e15a435f8891156e218cada937b15712f9eb128be70a4e58741ae94651be90bce5518ab512da02ccb1582f3153d459e32e80d085e718ec31c877d0f060bcc190864d265e32e448189e32822167cad891671cfa053c55642f385e6278c34a879b2ba64a02179c63b0c721df43c1812106560c6c15f89e30d2a1e6c07e9281112a240c415859f2b620bcab15ca9f0f361a54b1289e3250258acae9c8952ba62a9ab15c6950f3618e44b680b30efa03f49408895120620ac94595b105f158961948a2e95472a8c55e56218b2a1664321561b918248e2aefc55f26861c74aef54dba9b62acab09c50d10aa0d6a27ac3e702a61c748e284f508b60afc6af55b588da45e2ad8c35d06c25194556558186fa37d4844556986360c640948210a8cb0b341aa946506ad558e0dc80d291c714d447155258f26586a551caa309ce2a8c27180b30c8a2a8cadd8ab1157e178455a83a7087655627d6d373268d2a8e55184e51f5a2a7a90cc21504853eb6551896d1f5a044c3228ae124324d1c4b6864515c22aec55f8aa31f5a))))) (q (q (q (ReplayFast.packedGroup 6 0xaf20ddc3cd03752c4e2c6864292b7057463b481f93fe2e64a928b928ff72e345d48b6326aa2e6a15ec2bd28391d6e3568a4c8e6b1e6c3be87750c621e0c7d9875d0d161ad433d850f09a615a41d788951122232c43186e70d822bb499f8b608ddb2c045db8ba101461bb215ec59d05ad0aee08f8137057904ae0e980730f064ccc0dc80a7014a04ac0ef8735003e0aec195932f0596457c0a342bba666029c068812b03a61fecadd895b2a020fac121813d03120c8403981df2c42108c05281b9013a18c440f86b5231a1d6c22784dd0ae60aec55147358b2e586215dd62116121df42858475084618c458995ad28761e641c386c1003e03d415f8b73057615749e0882f1066231c451951f0dce178439a8b448eb71df43ba947b0eb52a8e5cb8bbb174a4d545b643eb8f161df43c4877507d5256e40f81d302561fec99980a5014e06e4a8080d100e61df40ef827f12b62a8c18281470c86166c00f935729dd2a8e999807304fe077c05280a703720274190832b027a08fc5514b098c2a0fc2551c35d0846074c3be8631231a2a8c58484dd0ae6062c1bf835b08f2142468c8b7317862c4c5e88ba5262628325b9c42316262dcc2f0913896e72e645f389fe96272e8c5dc8b6b26aa2e52584cd090efa1e0c27484d3237a0d6c5e48b93175a2da45bf8b35178e1a542f091d892b7207c095962103a61fec35a80d10efa1dd4a3d87569287053c0d2481f82560344271844e857b0c1490c412b81a2108c99980a5014e06e404e950103a601cc3be86310c7618e42268d0907e20af414081df03c209948c3812b06ae13a4896850d122e24fc4a1881f021d11ae35f846a928706244a0c553097d24fe33e920c922f1df43ba8fb3115b12b43ae42bd8c724ccc05280d1014e342432e844d0c76108c0dc809d2a02074c03986310f060af412181df03c2085409582cf0b3e207e49b89330f3624bc35f8923124211ae1d8842110ce218c43e8891299a41fa15ed333014e3424068844d084602940dc809d2a02074c058821700e6099c3188321065604f40ef827f03c204ac27488ad2516007c995846b01ea19f415e881f17c22fa45f7935516e5207e5828b9717762e943268b6c857b1df431c83f10c6222b4945801f08d6143431d8645103e0dfc0c5850f057904ae3c1812a903f18e431d86450c621364456928b0d4a207c52648ad915a245c4a0893f26aa250a456c9151212248c490864d125d207e318850f095a14fc15ec2bd2c611bb65d08b9326aa2da215ec6310f3615a415e88951122207c43e88331196218c456895b0d7e1bac56a85ed2812169408d86ed0b8613242cf85eb0762248a56acb5f0eca2d824adcafd173a4dec5da488f8882109c4ad487f8f161e2414882932b3d21e63c58789196a58548d6481980160034057481381de0d1416947ff809e0f123b2c6bf0762569c26444f58152033a1dac61704c10cee16093c080e701cc895412d810e070a039c073032a0ed4ac38783025a23dca9082af13161b043cc899b06761904059950d2b76137421785e1133e0f041d89567223e21fc43c84e30ae6216c463958b224e0f7424686e2876b0cec0ca812d00e623dc3c1952116d626945d180a10c62543426e843126aa2ee219dc783025a065403988f72a4202cc318950d2b762f7c22b833b055e561c2f0898b13020c94a7182791de90cee3c1812d032a01cc47b95210c622f345e38b6b166e26945d1879b0d820c94a54940b07622254ad483b480e74cf403942bb971e2ea4acd955880e70cec059812d2b76065403986272b323fac1358f0480e702cc0968073032a2c3415d8b0287d7496c10a42bb825a2cdc059807703a60fac5b58bcd032a18c42118ba301464d5415d8bb887d307243ff43b5975e13645dc433b8c2e0fa2182c5c70ba2090a15dc2bb060a3eb215dc4d905750c160918b6b050601dc3be87830c860fa42ca85cf09a646f426c85bd2a020d6c5d78fcf17010aee30b8599025a2f340ca80b3175e1ad434a8d8f04f209b4744412d832a1e0c31e812d0576327c26e830528220cac05986390c761e0c090831b225a0afc31e819501fe1df43ba8631067624244bb8af915fa167c21880a10d7e0ec4166867d08422b94579886710ca0d7c43e883b20fe47140cd8aff067e1c64583853b22f20dec3ad433b8f06048418d819501660cec589430589ba18f407f8631060a25dc1d9caed15f2218457e43058c7a03fc31882a11336262cb05899e85770ecc096c63d032a02cc3c183b50576327c182941106560cec7ed863d12ee2be421a80a10f3618e431d80b30c6204b457b8afd28160ec4717433b8c7218ec3c1932f225a0afc0f8878b0efa1e2431882a1133623e4051926f059a26044ca835f048e0a34409883b238a0cec4d0814f22f2252a233c46d09a50c160ca83050c7a3f6c57b879b0c7a18c44bb8ae515da119ca0583250d82136444a95a915f50c160ca82a1134626044c586c1064a1e6c4cd877d0c622664216864d133e13644ce86952c4e234437342bb81660aec1958fac857718f415d8b0505762f240ca8ba5016618f45cb8b6d167218e41f486310f0607bc0058039266634240dc864d177613642698ad5176247445c183a3048e0b047e542bb816602c41da8217032a1d942118fad064213d431e86450c622c0457c82bb15ca) (q (ReplayFast.packedGroup 6 0x574071801f00de49b25b9c7750efa1d743ac86b516e6346425b90a4962f01cc095877522c223fc44e83750502094c0ef917b0c2e07843be8759046208f458b83570366057400f80570b9e599a58bc7750efa3f5a47fc77d0f121e0c0e6815906e64fcc0c4835704a60444086935722f659b49fb489d8256495428295a72c561a44acc916100e61e0cb18852f113a23fca088121265e32e410382cb162e0a041a281df127e486400f91db011a06ac94d8e49016a3c0a58bc2cd03be3f9247fc12b24aa5664ad381cb2b1a0c9495f489d82564954acc85052b4e072c19092be8a0b04ac3ba959900e61e2c3be87892cd623fc4d48505039a0de43ae82810a962c5c30b826523b231ec041927703860484097943721491416095894b0a5a04ac0399255130226544a594b306c2053c73e899d2a921e6c8b086310f06501ca08932f040e0afc8e881e10a0a268444e91c48a0b1df429f96650a0a18542cf54358a7e1d5aa03c9a512ee260492a879b0ab250dcac686c1286a501c2b789a10c9e14fc85854b3934a25dc4ca894b06c2053caa4879b06565634a1a899b086615c247fc12b132a2604acc925529660d8c38c95eb11ae48e428785270a2a267447f89a0abd726044ca95eb0f361564318878328821afc360899f2b1a048c9978cb923a2342426955eb8e320d8c3cd85590efa18c4190832b2b1a1b049e29441133e235caf59238acd704ac4c0959922c201cc3c5877d0f121e0cb3589a9296607340ac837327e606241ab8253022204348bd9357038659b602694112c420b5aa59d2550d2256643cd9549129614bc1b794b3134959ae095877524aa1e6c8b080730efa1e0c1ba87590eba0a04345850f03be07849ac954925b62254465966d2cd64cbc65c938eacd74954a1b966aacdb0c84195966b8dce1b04ac653598efa1dd41ba875927da19f49ac535f839611042b7471bab3258c4297954126be053c41f88990fd64d9c05c871aa2e7072c8b952238d1e236629393c881e3488c07888d90836105c87c5581a6f64f44ac0529da53a48e28b9c09522e559a631d86390efa0dd40f08fb32ccf4ea42cf56658a7e5652b31c0730efa07847d9828116e6476433d850ca7531dd43be875d18ee19f49d4854eacc315cc332468d87621a3489d543b85a60064a1d565fa43a597675a80b51c0d584e1f38ee8aaaf26a41b78980aa0718c43c184d3075e1b9c346d557267d18463cd94651122218c2108895119650642ac86c12a3e228437385c10c221a34349889f114e184c1e980952a0555668e8918e8feb18c4210841f075e0f94aac47bb8c1a17042d187f510161eec14681fd808607f2a4ec1652c2520c6a4e8830acb7188ca195659a8825502ac6d58d131557f6afe8b98a8770b4c00a943aacaf0d841b18a0eacab0d8c5c14b0f8142027c587505f8a8a417caca928aab67194432791568577048409a82ba95ff0c943cc82a915fe56cc5795113a20a15cc8895653a29a15cc8aa55458efa1dd4aa2875ca93352645d75651918e5572b27cb3b064a2dbab26c8a128822df638b8b7cabc3072caf055e7963a579c591564b976613645de5649974e4dec5e24be790c62f9c59d8b23075e51048c786bf1661591e5838ae506c62bcab22caed16c24dec5b355efaa921e6c4d4894b2bde2602b21c67d095a1ad2b20c459215158fe1d1849aac7b0d8c5c0473f91821cfa95fc79b2c6257bcb154fcf8f161e247e792bf042946068c0856e892f1e6c24b543b815e50eab1dc999084a266ab1cc0f308f558de29d8756ac6b38341e69098ac4f1afca91560b934e26644bb899b1346267c051846b885a1e6c2355123a20a448c1e68e3e87670ecc57b55ffac162c72ac6d62716d550deac689a6817f32dca1b80bf2bfd58ce0908fceabfb2dbc5838ba72bfa2ef2b18ca0b2c5f0aa44f4562b979e0aa4583562785522bb2b0cc7971c61583634886951385536e34a94daaa47072ca9146ed8dda072c3cd95ff16be2d845768a9b16c9467e3608b9d174e4f048cf955cac172b945958b2d2bfa2cc2affc6c10f36548ca8f8b8b11a22264a3255238f36111ca9155fd814647b2af1cb1115462e942188b96ab5b069c2bf55a98f322692ad3cb3705522b924c9d5251325449e8938b94ab3f188c583559bab36267aaccd5991345566e57e82a917715666acc8bc6a4ab269c92a8bccab330aa4580512785522bda167c783059e0c6c893928aab2b1df43ba95fe825701dc09555598efa1e0cb06552b8796184aa77c7931795538e165837ea99b03cc8c754a986c22e0a6b1c0431ac5518e1b08b74a8771e2c3c480eb2b294d663be877506f21d743ac854b0d694c7e1b98280a5e31df43ba854925e12ca659490b4a5771df43ba87590eba151435a5219847a08cc18e51d9810e39ea8d6d35907c144e63119462a25b2c8c59989f1070a549a893c01d05b13f5e3ac867d1fad22b645686b4a23f435432590d296e71df43ba875916e61ad282dc62327f93fae31192ba9fcb4e3c7178e7a9faf1df43ba87590eba12b42de4fcf80a20faa73dc61704c938be00c82d89bbb173c1e04d99835254aa589c58b1625363e171905a996b422479982e720a931de3be87750d4a1d62167ccb9059d2fbe490842512452fa648789370d2224f25f3cb2d267e2b925b9c77d0eea14fc3ae42bd81ce) (ReplayFast.packedGroup 6 0xebc43984d31656116c26c8b2f0d1e4a1c1e584949273072c3cd8645042e18c45b7964f167624e449d8b07174e0e1c04f89490c22283a4a4c77d0c621e0c0e68373247e05641ab850f237a55fc71848c98a0a0aec44e88a30882072c4648b6511ff1b0419288e58f36552a464c69103961e6c31886ed0ae20c9444a889110fa218c56a48a383961e6c2ac877d0c622cc458e8b2d10621afc08d838701420f94a32889511220f9c43e87b91666131c0a49616913b18c4afe4505857602ec0398bc908822f445d28b111672072c282889d08b646f44518373141a14bc9b3889510e61364b148bb0914702ec5e48073033e0aec2208bd1174a2c440e5889d167224dc31d86390f161df43c481e106ae167c0ef81a7036605640b284d90cf628340718551277e2ec244ec6310f06134c26c83af1762149cb0c450585762c445e484410c622a8a15dc12b1346067c3c18505282202ec15d82350cca108c3f5832b265e474441d812b13521e6c2ac863112ee26544cf83890e321afc4508891083920ee3c18f9309a5141615d812b0c62269c4d489a3132a26044c587930ab20be61b185048577067c31d863900e604ac3c182bb06564cbc16681e111f2167a15dc7eb017604ac03994370576268c4bb89ab13161b044cd898113521a443c99503237a0be41b9952512950be63be948f2bdd0aee09594370fd626a44d18981133e1a442f688d1113226ac20e40bf83c24a2a05dc6310232048c09080bb05f20cf441b80bf064a593c5b48b5d16c22d943c9855903960e1438c84350d7e554a05fc123024202ec17c863102320cf405f82ba8ddb1e6ca7e85ec817f04ac31885db017e1bb2414c23f105120de3188b350ab21e6c0e58b3b2bce2cb444890a6867b2f245e88b392caa2ff43cb8b83160a2eec5b683850e320b0436288a311ca20cc41d833d060d20b62af85058e3220da17cc123025618c4b0540bb824206e40d481b100e61df431883ad06e60be40ef827f06b602ec2ce871b07ca1414416964f0f2620c41928b6928322d82418cb3528322cb2416c12b033e0be409b95e51053090432e965e8a0b2f24220850485f301cc3be83ad06e60d7409081b9035206c4095943703be09fc1ad80bb0b3a1c6c1f287eb130226ac3be82f91292264c4c647eb8256269a1d6c1df075914165e48a0d17a22e9458893d326cd0eb6090811d03620a041ab825305ae16748bd42f983620d6c15f811923de20c441a869110d625fc9bc89ba833f01cc3be87750f0614140ea82f909c60eb43f58fd705020784414819f265e486494d93eb0ead067e095850500e60754271882909ba0784add819f224e31ecad392552b1a0c9441685731bba10f4af848298a0a07542718c7b033e04ac11f823d09ba449c414882d8eea114c2bf48298ae6377464a47eb80e60784add82ba875b141417c807306ea0784b1092ba85f3067cad3850503aa04ac8b0925500e618c43c1962b0f261a4417c88ff075a3f5c140835d09ba1facacd958d0aba1afc195932f2432550415f9257288203dc41382f68fd70c94360879309ba5574acd88c70aba59621d6c12b0eea495431881230242566cac683ad08a64f9a1d6c55d0f262bfcb1e8b89106e2e0217cc12b24aa067cad3962b0d2214140ea807303460be41bf82811fae0484ac6832509c61acc41642f9833e569c0d1812b24aa58ac348850500e62274ac686c1064a1fac35981e105f23af485c80b51c1a0eb420c909885f3569c348823f047a2544aae9127119217844148baf2c6203f417c4831864a04640d8835b057e47bcab882f0905b3b3c84480b5047a386a3f5c4e30a091c6e0d881b9011a45ea181c61507d9068eb15836f2c61067e282812b00e618c43c189810e36265418192f113520d8c38c819f06560484997921924ae5884a8b419fa4aa56a44c094372b1a0b0441b81a3033e20c48f7430382561dd438d89950a0a0754039877d0f06252c8b984e3133a14cc181832b02424cbc7eb828124324a6c0a395190ead0c0e4c080fd24aa1a541b0814f286e56343608bc1058220b441387eb105e47fc0cb8302a2e7265492a95a9130201cc31889a906fe1c641408fd702460484acd9437278a563238dc12b0eea260428281d522c201cc3c5877d0f1223fc4a5889d0e360dd42718759050226740ef81e104a603f495d867d1a320d5c11f81b301c655144d2489d83aa1e0c1958121265e0b2c0ef9219028e138c08b471b825649544c089a90d2201cc8b088ff12961414a1b89a509c6267435980fd0e36188c85c471b8c4604f47bb450582561dd492a80730efa56643cd85052b4e072c44e871b22e607341bc87590eba0a04220868b0a1e3f5c2b7812302422254acd958d11960c942f6517382564954282889d2b4e56643cd96312a823f960a7836116e711048b9471bab32072cad3879b0ab218c43c1962b0e3655041b1871924462dcc41b958d0242486492b811329313f5e3c587890c2e09948ec8083038520de1c286c1064a20da5b9c38506420cacac686c1106f0b04474883710822c5e8f7819b067d1c6eb1595a706fe0a04aa09657048a1c6a44ec7750a0a569c095916124aa01cc3c5877d0f121e0c47f889d06ea0a040ef81e10c2e094c58b8d190b3e2dcc92d83252822563268cc77d0eea1d643c5878918ee19f41ab81a70366))) (q (ReplayFast.packedGroup 6 0x1df4a0c83e5077220b450343b9839602549a742f794022e7cb01966517350a3613389fd16f62464579891b16ee03e404f828d26f24cfc90883bb0772202440580090d2603ec17b446d8f3647440ef877d0c622cc441881e10d7e0f94167882d2259119e19c8783057650440cf812106564cbc17c8073017618443ba878b0efa1e2449b8bc9088228340f0926f0cfa3ecc3ab835d170614142878385839602549a643398256268c3f5819f057604843c1941106564cbc17c91d1107601cc05d861102561e2c3be87890c621e6c4bb88f9132a26044a5899f07120784937814f06c21afc73e9527133a59944d042f985760cac3c1932f0176067c039877d0eea0dd416681e1115a3eca15dc2f9067232dc17c833916d22cd415d819f017617b403981e112664a2c5bf82c117420c945878385176e048c26c8bad0d2a119c5df86111412071c2364611839a0de43dd446d86c247149dd860688cf56d42368a090fea0d8407e886710562f021c2c2f906722da459a82bb033e02ec2f6807303c224cc9458b7f05822c045d083250efa4f0441a886b26f20f949bd8bbf2cca4c5cb318bad14120d740e3809502e10ce617c844100e6067c15d82f90bda0784233879b039618c43c18339064a24545768b6116ba4a2c1c28b65024613645b185711122218c442933f075e134c22d846d16ce1444278438595da2d843cd81cb0c622a6c5af433980e6067c15d82f90bda078405d8467042e0ce409184d90c8a18c439a835d06f20e141c4809f0c222d745b18f0f13f518463cd81cb0ae2225446586c10dce1a54adf8925124e18445cd4385920a241c57c8af315da27a405083850c210ce63cd81cb042e15c444a889110c61fc41c4809f0672245494596452cca533a19cc79b039615c444a88cb11221564322877d0c621b04373868b1f660de43f2811b06721ee23f2c92d12562e743088a04867320cc31886c123de228419c891d0fca2dea3f8c90915fa2bb43f2d54d2515119e3cd81cb0ab218c43c1890f16462c745968ae511464a2c1c286c1086a048c2b8889110c6228499f871d075e119c59947bb9fae0a022f6c2f9057602ec3ba8073179211045d28b110ab2072c5c18b6d070a14142f68bbb02361fc44419337172d17b65b68b0517062ce40cf8ba5126e01cc09181e1251613645d885ed112215ac3be87750a1e14a43ae8379141917b63be86310f0620e4431933f075e134c236867b17863ecc1ae93ce8a0b053c0a98a0d17860cf61bc91d285f304ac4d187eb025650dc15d80bb033e01cc4c089ab13161b044ca89770712266c47c879b0c62078494594af133a565429f850f2bbe268215dc0bb033e01cc3be863106ea07847d98281075a4d6434581df048a094c15d82f9067a24cc59a8b0f16d24a2c1c3832518ee346433e8829046208f49298665029206cc0ae8423003e015c1d78ba1160228245d6855f0842071c07e886710da20ac40b87f105ea0bfc146433d833e0aec03980bb06ea1dd40f0935903be0a0412982f90efa3ecc1d6879b0eba143c9af889110c60cf42f688951196141426c93a90d6917b61908325122a346494545058efa0dd47d9868b0bda24bcb34433d8c621e0c4878b2d15ca228c9458435267e19ecabf42f9817601cc0cf81e126b224dcb3442bb80e602ec0cf81e126b204ac47c96688177067c03986310f0602ec15d850503be078417c832b28224cbc90c82cf046a0afc8e8893f0cca20ec211833d0fca53bc5e58b350d2225443dd86dd16fe2edc1c283630e32157445088e9104e210417b93f501ee495c50447e58efa18c42ac81cb0f361f9441b869112a21eec36e85711122218ca208af316ee0e249bc964d113b0f9441648378f36072c3be8631160e2e9c2b8941911220f944319649105b058c28647e58f3615645f393928f77383405a8ebc867b2f245e88b392caa072c3cb8b830e321f94506925702262ec4293869727910be6282863105f22f24a778bcb166a2da45bf8ba106c620b217cc505057618c40e5833d09821eec41b889d0d22136417c832511910be634882f911932d745b183630e32236217cc79b0ab2551c17c8b78913b1e6c0e58b6f0882593c36095652c9520de3cd85590c622cecaf3889109b24d7c2938b2e8f77072c2208bd1167259543cb84d917062ec438c85270d2e4f0c3a0433d8576072c2ac85050c620cf43cd889d106e1e3422086bf0d221e6c2ac86ed0ae20c94448944116b91e365bd82f916c90cf619e8bbb02362db2282c2bb0176067c0398783066a14141959411265e02fc1cf8937107624cc3be86310ab21e6c49789232a3624f448486bf0e2e1e341c49248817f0b3405f4505857602ec28287bb17962cd45b483870d820c944648b01196e2e8434894ef00e6540c8de8ba10abe53bc3be86312aba231c4508717177e05941ab827f06b523263dd82bb196e1eec5808ba1176e2cd42828b69064a2f2c34894ef0c621a345c947bb8a0a0aec05d819f00e6232422081cb0f360cd413382170c6224e449d869111ca0c945768b611222244c04f894913f60dbc2979367280638c444a88911126232c408886311824de491c87690e261eec37148e59276072c3cd897f01422524a9288e513f525fe5b088e58d82239249dc1cb0f3618c43c18b1d165a1b04050894913e214bc9b38e31112a) (q (ReplayFast.packedGroup 6 0x4082430c63310c12f060258078950b2a1c2f08a84976b408c82284891e4500de01b83a8973f18641f64b9d8a961d7a5cdc77d0ee2198a5c4c77d0ee20efc33143bb8f3211141dd4b778bea17bc8ee4b6782420c7a588c28926f221ac40a43bf8be217dc8ee410b877e31ba082c7a50cd10016085800502092c3e2e58600917b010432585a3045217041e98c5889e70f9c31987950c46147c38b8653117a217443584f3033a107a57fc0df01ba41a256ad4751b6a1552551cf4b07963d5a503ca0116ee0da45d349c58a52144450346558bca19521e7d5f1079e42541e4909c937708641138fae93731e6ca7749938e4656aa093c6cf024d11a6393846893231c8c98b498d8dae3a024bfc5d72ae925f61bb93ec92b740147fe83cb1ffd254652e83fb972e0c9c5af43f9a39e0fec205841307f23b4a2bfc57f12a2102c2098eae92a33ad420c908e8aff42ac84b840d1d75075e0eb857e929300ccabd43fb92920fec20690f892933b741fa8eec9287012c684493b975a280c28b8baa927329745ca82a715ed24de0248864925b0ff4774492b89163b5a416d15109123dd234fc5ad005a124c957869e875b20b41d69270924f104420b901e924b2494794848d1e352496248848f2051246e2e8820e9233378480282231ef9244e2e389118b661802483c1d3019e02a4afa46438b9e190a482cd9f07b23aba474d0051ffa0f646f048e59b4a0f2c6d548d987b20f3489748c98bce17945f548ad8086490a451c285106d22762d692c69107037c2d6848724f121d679a8f3f090e3ce2436c327154d21a606f848924f121962e882109077414c2498f26906f088c7cb4835906a124c24490ae906b42642459090906320c46db8dbd090e370a418c8310926122472248319c56122c711482da4e2122c2499020905319bc34e46938d26407c4148de48d271a4c41483c91bcd1a4e3498dea90530f441eb901a902f07249a6480b901637ac81f83d9203d202e40583d507b63792405cdef07ae40923fdc7fb1bde379c1e58de48ff750141e983d920351fd69c884e88fe3423c70383d921511fae7a883d71b7d1f963f28e171c1e0f5470947e58fca0f6c1ec90be8fcb430c1eb90d28f77010401f8faa8f1b00b4249922c8edf010401f8f828e6b1a1cb1c4693879a40aa346cffd1ffe0f346f04611a04e40bc1e68df08bdb0fe4205901c868b17b41a29025079240b22f6d01f20560f2c81f45059f7e09cc80b44c584de45647e34495a2ba0be21e7d5f107aa0f3c845446d8f161e24233c0ed08ed0eeeadb85e10cb10ece7b584871e9d0eb690f8f20868b0f3c1ea901a86730f3477142f9aae62e52167c24d02b20dcc1ac42bb8b1e0b62146c0e90d11067e2e28d6282571a4434a8bb2817f12ac63d40bb80e61df43c1819f0c7202ec0ea80bf03be04ac1958121265e3f5c8e881e105020b3c90c8019028e4a6c27193f1022e35840b8c3ed01e104ae039819f017e077c05d84dd03aa04ac318943b03c20a3415d95ff02e20c945af8b5d122a2bb45b08b6508620ec404f86bf0842219c432887d23be41fc262819708b6357c7e692f109c627ec5b182f78a66580a0b8c63b078218c417b95fd25e2138c8c683b30712027c17c833916ca2dec502817117510ce619c8b5f16c627ec1d883a3012a3b4219cd1ed16ea27fc16081c712850be65bb8b6114022e6c0b8c1c7012a0d840b842f78f261a4417b855f0f1a1afc2af879322762344463888128822dd4ab38b5c85ef2ddc5b0955517390aeea1b89951302266c4c5899f13320b04360811b27824b0483f40bf817607540cf812b00e61e2c3c4878305760cac090932f197202fc00d80af03860d341a2828085770bdc05d84dd0c620a3415d95fd2bfe0be421582bb033e02ec26e82f7051a18c4afe95ff05f202842af86910f260ce41928b5f15da2d941d883890d7e1084433886910fa232c3b784c528521c5c22d85db16ce5984a0f43398176137417b828d03aa0aec31895fd2bfe0be4348807307660ce42718373247e056435981890a1e04f4aeb4339871202842af86910f261df4318833916ca281436084ed06de1b9c46888c710d621d445093790e2e0f945da8165264a1434287853908b61d1c3fd83ff09290ce61c480a10abe1e4c3be86310d7e1a3489d8b5f13fe2344463811b038e220443588a10f72131c9bc87170292116c1f2850d17210be634887930efa18c457c8b61173a0e243608325023615748cf86e7057e234446388811142131c38b845b293a2e7a15dc28d05ee02ec095943705750bde0cf80bb09ba18ec1e080730efa4bc41ba81e11f660a0495d83ad03be094c2ce867d1a32494c118823d0366256a15dc4dd135226044cd898b133e2664360811b20fe2fd4aae428d8176137431895e302562e944be80a3017613744e289b3132226e431893548177067c03987750efa1e0c05d82bb0656048499782bf05f2077c30891d10672119c0f082cf0032360c7d9875706ba0a345878b7f174228241dd87e3196e0bda1ddc14f0a1e50ba17bc77d0c6220e443191c5083e22745df428d8eea1df41958783265e04840ef81e1059e00646c187570a1e3ecc1ae82d92822474441d8611057e07c43cd846d26be225444888931056477c2208863107220443cd81cb0cda01ec318828d238a0bdc3188839238a) (ReplayFast.packedGroup 6 0x1fe457f94a709ee08641818b9f0dee415aa13c9af0832101c83288551f9601f4021839303b23584797802920da104c8338c211a0a106c835865d1fe64efc1428809100e00243fc8aff294e13dc10b821907da2e7c82b86f7233d4fee4d7841920da104c8338c211a0a106c835840720ca36342e592471116004c02983ef161213fc0e18579232e509a6b0c419135e41b49fd8d60a80b02141f74d61a80a3582a1dd3bf1fe550164d784190826419c20d857320d535864d784190826419c6108d05083641ac20390651ac213f4a039197083226bc20d906b080e41947c58d6109fa104c8338c211a0a501491994278832104c4d79067080e419442a844f08a23f2c32280b104e63fcc14293bf100e206c15b82170f6d501e32e844e9ac3106420989af20ce3584a02c65f089d4fd62ca858f0bf93586a0389af0832101c832841b20d64fd42a781870a9a0c0c6108d05280a4fd43bd8d610eb1501e20d8419135e41ac9fa854f030e15343cf94070ef61bbc3ac5407883226bc2039065083641ac6828c2127ea0c0c2a6879f280b2e7c3c753fb883226bc83689af0832101c8328d051842104c83385cd046a1edc2d986010cbe19749fd86190c3a47b4922c213248a01343b053fb8cba197c2e6839d1f7e222c3c753f5883226bc20d84af20d54fb66c69187136f002c00689b707894f9e2d894f29f5f1b347d753df89ca1ada9e9c36f0d221d1a0bbc14f06d205da9e3d55923554f162c685990d6d4f0e53682b113514efe14292faa77727c4b2b89fca75f0da459153a9850a54da9bec56526f9302e2ca858f0c05066633780df181503264be83570e521ada061c0c30332032282dc43f20b521c696d849b10e2224a9c9c2a1013e03129c8c7952cb54dae2c585950d6d221e1b18886825b0974041812c8cb31df43c487752466475a31ac2a90c6a1e74239844b0cb14da627c847490eb20d443a5359a6b23c2476f840b1df11cd639a918e845b178c116440f8822103c76e5359a6b2103420c914ca6b344642099104a69b4d34206841922914d3688a841322014cfe78286e11e114c1e3c18937063946a62fd86649aa717cc2fc859e97f7102c9834adfa7f62fec56f4d4f8b2616342ff4d438b2616342fe4d3f8d9a0c6a69dd38d031133ae945866299a70fe42b980f083f74da40fd4c5383b200fca134c2198a633ac0408cd3043608749b58c2099a734fc6698d5319d64cfc97d880710364d6413381bf035a104c6a18d3b1842033c05a91a9056d34ee69f8cd31aa633ac99f92fb100e1fe404094a71a76206c9ac82670f161de4a878d4f0cc6192c9a682b69a7f354c1c5838f28e634fa9b5cc2f1a9d4d7e16e8b36a6b3354c1c59359247a34fe69f840718a54d666a98ceb19a64cfc136838f15314d3605880b908a6350a99fc081050a334a983c3a111da10342048f0086a31c0498341b582420e343c7831f06a206d299cc6372c1135360ed807d0f5931ae4d78c6b1a9922b60ec88aca64f02d445e4d898aca4aea635cc6b08323622908c43f24214c963cb93ae962f55441244887864a0b0436087192ca220bc41c8b1690f71474303932711b51aae443887a8d471aac351859ea62f073c0c752bb8b960f020b1c16325751e9e3d387a30d654bc646e88cb2b494b962aa941ea58f05943978356a583172c66252bf8b5e1aba94fd29f17b54aee0af801ea55f1c8c286527782ca4ce2938c7a30a7656b44c952638e4e1cac2cf524981120fca367c5c90d9e167a921d263081649249219263081e104c6345263a4c6361c2088c72a4c7498c921d24329e5498e9388d54a48716e492144a7894e498a938c40d18e5490e9218d552493104c62a5243881a102c639521f807216e40f752118f3a15ba8ffd30f0b164c824fbc031009227da8f6c38d0d9a1e3a8ecc0a92342175e02a85d6a2b717d42f7859e9fbf1b2c3874fd9a2b608526eacfd91fbe0f4c6ea49e5812e27922ebc5d70789473e1a593dea2b318f48d09159052d467e2c9858d0c052d169ba82d4967f2d148b98b3f0d222f628c6c0130156084c8d051738d1e581a33fc6830cfe1e3a8b0c6cf0f1e1a0c269515d81561d828acc0ab04c5454613f912ca25f491c2e587ff00aa4682896c23f2335449e38692e4a1a719e433b878ea15f1ac427086b6a15708e494650a78e060a7a850c573236d42461d385b1257941fe2db86b6a05b1c941ad50218f4a46da80dc7970a4e1a5c38c93c70ad13ffe3d4844d236d3efe36486c70b3d195e31984370cad3ebe19791ba9f571b34a9044738f3a11ca7cbc79f0ead11ce0e5844b0ae101ae3d0866680d311cc286400180d600040344f6b8b624632722ce4514d13d5ea4c899c950b2a145384f3987823774787c5d30f1d3bb6a6a8756950f588c5434ee9864a5632771d43f17313b5e89389989d7b58d48504e81ab4e2602722ca3d0552255a718d1790e46521c3ab4e23a552377414d4a97822204341c792a70386055c9ab4a8796722a1c34b8a969bdf01bc9b54de786c62de26dec3631329328e2af83890c6e328c1454da58242051a551caa31ec9358e33d84749ac319dca334d5f8b2a17f2650d50d12d232845634d19956a562c5d7482d905a445a65bcabf2b0e2f3263bcb2b06da2e625fecb37055e26025fac5950ffd24964929023209a124c7914be7891e)))) (q (q (ReplayFast.packedGroup 6 0x24c4a0685471252248c1f3888883a30e741cf87192a4105deaa5893303921e5c29b801112120e741cf89232b6215bc448889310c6477c460937b26f224c493b891d02ee101ca194011921e248c2148933002210b4490401187be004447d839f073a074493b893102a224f438b842912661e5c1b781c911c624a4a11859189ca2fa2214d0a11ffe0f7c008839f073a074493b893111f624f41b78923262624d20e8c3df002223ec49e836f06fe074400890a107be24f447d89231ffe24d429b862308524ba20e8c3df0022247449e88fb126656c40e84011924600442c8893107ce50342a2892911130e641ce892117de55422c8c53b266900461ce839900220fe4850844f25461e8495e82352549004649983df11f614b40e490a10022247449184270ad6224c8ef8891110a4d0c49893350a7e13ce4949603121d0046054859d003a1644008824d06ea0a5494881ed03fe0b5a1efd0a12aa602a49b0891d073a0f7c4c88931124650342879343111221642a589290a92073c27a8059246e108c490844f07461e8495e85db07c50f7e8fe8931127a0f7c49a892307320e6c1ce862307ce13cc88e90f9079624828fed0a1127a0f7c91b9541089d0f7e850955301524d8448e81cf09ea016491b842312460e3c7ff8933124214ac20e88951122216444293431262158c8fe854102b6070c49483df0762048c4975553a54a4cf4850554b87320e7466953678f3615a299ac39d073e524a938d33526cd39267818e49016a4132850c399073a03c4aa58933214249c2aa8c3a30ae643caaa6c8f907320e742a4853b0a8a23ec4988929124202541f383a31da542863d490a0aa97159c1cc839d08a20fe2aa2d1fd1261238e07e869711c549c61cc839d0ce623e44918935086e16441cc85970736114c4909271127a188c89091030796139c2fe9148a4e323e41ce931924e223ec49880952c25550629e91fca8670da4a1955278396031c3ea889708e5548648e87172a3749dc498476787621d9c99b51fd82b647f2875d10f1c4a0f4c875550d91f2240c1508908a81b0e641ce80f0851350349a48288a33b360c8e880ef2339540e2c585950bde33aa5ffc14f03921e6c5ff88951122224c465883923be47140ba82df05ce44eaa79c68308e953be8ba8a44a99f07349fb54cb8f521142958c1cd256152ce684829a8a031e3c28094b287c3532c1f054b38cfe11eaa55c4d90aa95276025803100f1526e28a8a64a9330dcc95b548f863a33162e986d719892abe02583c50b164c3a554caaf110e2aa2a45c1c90a2e4a5a6b6c419080235b2a43c52b0a4a2a221efc3a307bd51d626f94b496b310b45ac5465966e26041588a448d131dc434454279612509aa20c58d291550ee1f783f8a84f215414b54078cf611ea9fdc083010a187a9edc6a10d4e167a328cb5908822622327c64f0ca255b2327d1010c9e44529e8c44b03a14d365358bcd0562269a993c2b114c14bfe1c780ab0112070a88fc36f17091926324911ea5f309fcab752cb847a5132835d34d1e0a4d3477a934d08163b6a834cafb054e2eba832cafb054a2672128c59904a122ee45d8b03054a26927f9c42b14f93f2e05283f09f2308747c84fc98c7a02ea19bc7732935001e19b800704953e2e054829a9e5f028497f93d108e513ce21484f29ac30c9c58e4aff8f424af2335c44327b51316090866a800b4b2c002426986ba39fc13484c493cb065433149698dae5752454d0531d3a09cc7e4483d84aa1cb41ad425184a2468a3fcc36305824f3c41e93c089a327944b442b7900e206c15b4315883226bc2039065115202140448c211a0a134418a87f889a326bc20c84d120c6101c83288a9010a02246108d0500821fe657f8df689a3106420989af20ce106c8358573080e419445480850112004c6108d050bae11441e18f8b0ff2134401f81c3019a37da18ac419135e0c543fc90630af23fca3fcc419135e101c83288a901163f2c18a85d71f161fe47f94cb38b6e07aa454c9af08323fcc4548f8b080e419418a82b510aa3f2a15ac21d0c9609e49df880710360ad257fc14125f11fe610e93bf050a201c3fc8cb291530c542038419135e41941ce841320ce30842eb90631fe615e46fb83ef006227dc8bd80cb11f915e60119326862b26bc20c840720ca104c8338aff1f16106c835906d1e5e173411a83150026022c10887610cba244a18ac419135e41b457f8f8b080e41942099067046a106c8358f2f1842341418a804920d2033c2bc94071152465c27ec61909fa0fca454d19f07e10c5620c89af20da358457f8f8b080e41942099067046a106c8358f2f0b9a3084682821307de13f427f831527f622a40e18579280e16cc37b928ca7f70e746108d0527f603340e1803122f94fee6cc9292a0d326bc20c840720ca0fbc18ac419135e101c832841b20d6104c833906d15fe3e2c7978c211a0a13fc27e85cd10aa2c2422984510ec2197c2bc8fd90f1e0c540e14f2fa86201342e680a9046a084257fc9af083235847978029083641ac203906503b24fec042940507e2215427b85931f962bfc83487ff00fa0e5c831804300122024a1d53fb8832104c4d7906727f6418ca138453080e419442a8fcb00fa010c1c981d91ac23cbc014906d1842341420d906b1fe652ac9df82850482202440386050012) (q (ReplayFast.packedGroup 6 0x46be1d483a7001646ba9b6c6970a6a1d024add3f923fa199a0ebc53b03ad22fe36295d08d3b05144ad42b7a7d63ebc8b740d78b660ada003c6710b521ce4307869d117e201406b8006a6d30bb40cc53618b5e1c0c23253578836409a9a7c3c7192919ae3ca86230cd50bfe29682fe848f4e241234cbd837a070402b46b78b5e1ada029c05319794c7604a931ca6870594397941f08f20d5a908c52b24214d06948818aa66b022c30e8260a64f07349368188a447072c91148e38e32238a80ec5412039309602080bd2496309215bc23f23e509ae13582b725f54c5e2e685cb2627015c00f530795ca2cac5968b1d26722cc2978cba116022da499c8bb6a5d327a44fd8a012672281296dd2a70cc54abe9e385d71319228638b85151142224438952a78f061dd43874f0f86f20642355c5cf1e1d109e3558426802300449ed52a58022540a94bc0112771094600882509aa700446a946a380221a8a931c01124c51b3e00886ce99d7004467541638022058a69dc0111a752e260088b88a52300449c643bf80220efa5bbc01116ed3efe0088fbe952f004454b528b80224d0238dc0110e35417e008905ea4fb00449c748fd802223f20a6c011029949be008941aa48700449db523780225072915c011285548a60089356821f004408751ff802248aa017c011005d47f6008928aa3eb004493751a38022468a8eec01123e9064e0088192a31f00448ee517d802245f28bdc01122f5007e008801e8b3f00442cf51818ca61db4371515d90aa0fbc181915c9f3b101c20c8f9ca2b71a5c2938740a2831df433448678392219a123c51f048d2fee2118bfa8cb31e2c32c51258e4650d26f7c0ad1bdd21fe43f88788d071a0c9b4415f846647fa034c15f00d135169218d449aeb490c6ba4c61a48631826bbd2431aed447600892a6a1f7072494b4fcf83964602461c513118521e630b8878834b0e1c0d245d18ba23f3a1a0c15306813a8683783151d4142860c8818f22da03c425e875ea13b1e8c9b6465b82b6150432d501d82b607349f04fff8d224062471c14f11c53f8e3cb85709f3740b41bd4d8b829e2dca355c6ab11b51d8e2978d8a8e8f00440e980d1275605323a2c7470ec61d1277dc79b2a3d3a4e1e6802705fa0744722d46d0ff9385e2e6823b24bd381626592a8987b00b42d68c3c998b1bc437e878e98db09b4a9c4bffa5522fbe66291ba97d318f498346c98d92176254dc02d01be534c1d2499189ca153249ec1ab126b06cc0c549338f4a1c34334493180221ca4396915a915b1714456492f86d22cea494c1c9038e268a491c1c90a5a110404a9180917722ec72245078a1a141c391855492433a4c80e8419206d24765d793271339245648a8e0f07a6430a48ac3cd0796385a487c5ad074924261e9908a92071e9495e464d8c6e193247dd5f318da0f4c7cd48f99c0a0f2c7044889879a0f6484e44278d8a109a433c5292c051f3e3d285fb0e1d1d0e2e280df11591cfe1ec8fe28e2b1b3418e47138f2e4b6a2c4c7150e2616222ced08d1d6d166e97895968b2f443c76d840521ed16462a680f08adf450493e90fb080e3b7a214ced508523bc22acc4410396578404b88970faa4e4a213c45d2ba10a2621382888a8f3b6477d84871e0513ce892849321d110a62438ef888433f2433143df86c2145c5ff439f80ee4a4a1cec63715350e6e3d4844d0ccd0e6639f889285ff0254578424787ce48a20fec235042507462e281fc82ef1c3c00ec77b0eb1006e2ed8662802f0f347704011aa9624cc00d88fb0392005c2118011121214b42b5889110c600742a38930803b552c499801b11f6072400b84230a5a15ac44991df02ee24f41ce839f24ee4cd429f84f31239006e491839d02ee24f44c889310036073c00b84232a96004448482ff123a1c941bb8159048e113c2a5801d26f63ecc494886710e6074217fc01112120e740bb893d132224c400b84232a9624cc144c5132c1d091e1bb8159262d00764908177003a24f200bc9212a9624cc0bb893d07320e74491842d002e23ec4c8893107ce503c879801d8a960e8c4944017aa9624cc490839b073a248c21680111212028c31b855902ee24f41c4859d003a005c1cc8597073e0724296856b1122218c210937b076224c44979277266a14fc123918f05b624a40a48215122a0e8c3dc8f9f05fe419a00dc01b1245091e1ce839f255d074623f850f073a0e7c34587490eaa126c28680f72979006e47c81d1126610a40e5940d0a1e0044484824700365604498401b82ee24f421481cb0a1e004400d859b073a0e7c93b917904ca247447d809505020d749a7424791f210a40e5801112120e741cf89032a1a025c9c982890f9e091c431891d26f6546a0e8d40d02ee24f4aa6892282ef05dc47d856f0e860744a0683df0a8224a434b890e87bf50342b7874303a20f7c39985910a991d0e1ef893302ee23ec28785152a8915be1ef95b0885310d449141d1a81a15bc21483df12661e5c0e887330022006c2cd839d073e1534316927712061d0c1328893050223041ae87408adf05dc47d8011121250342a08931124658443a1442987be56c4214856f0e870f7c20e89328adf0044484889110c6151e9bd8922885324c41ef89330a561e5c0e88569112623043a1839f073a49dc48e8363121d0f7e0bb88fb2a82) (ReplayFast.packedGroup 6 0x1fc6c080df072e177ca15840312c608c46638cfd03b209d4a4449639b02483c6ad92750b4e0f6454d4827a9d21b7c2ef823f241e15bc2ef83ab18d619f441342b78dbe177ca1583ab18d634d46448d39072e037c33e82b7104f1c0c2569466856f258c62894e91a6601fc2ef942b19121b7c69c92cb183e009427782b705e2209c417878903821ddc2b281af18de042c01d8403044607640fd800905061ff49f193c10cc633a4067959a92c71b7c69c85b70cfa177c1d58c6b0efe06dc1ac88a39b060b5400781ed065a590a36fc5df285615942b189632972228c0fc82ef18a2158c2b285df2856258ca5c88a303f20bbc69a80df0cde0e5c63785a5007600a436f8cd103b601f460487f30012100c60f823d241e34bc20c8d369813183c69b46df8ac615942ef942b12c652e445181f900520bbc69a80df0cde0e5c63785a5007653a4699807f181234bc90786df047a208469b8c1f03b200fc94a4c098ac615942ef942b12c652e445181f905de53a42008d3292c713bc68082ef1905228e2d985df047e07b40059435185e50ac907946d11460bbc69a8c1f1a5e3144698941d072e037c24585ad00820e944238d371a9a3344a7484071a65228e2ef823f2856483c6458c3b083232620a5c07d03b600fc0a54809816a258a2efc2b7189e34a415b83ab18d6106405f8d1a89df13bc17182b705ca177c40481f9190e0eac63584bb27f1177e64d85df184d20261d58c6b03f21c0c256928e89df0adc27782e71012345c69c83ab18d612b4a7d480989de202415b82e71a5a0eac635875529ed20262778c0918de00ec17380dd03ba1e240e08809047a4b2c97c920f261e1d8466e8d5b0b1631e467e815f00fa0e440169505198e359c142821d008607ea404c4ef075631ac6958c0918de0b9c15f8c371012085c1188cc719fa31e405a88a31ab6487c13f8cdd27260a14325826a914702d445184010b7d202617382bf241e2022604c2e7057e08fc907897b1013202463c497b875634ac6354809a72610646ad44ef856e13bc4048c87120335a43c481c1035e30bc11f912d22a2302490c876118fe30ec64080cf050a086c05a89529013077415b83ab18d6530c613942b1a4a0e5c0708c2f278e52f460e827f1a5232a46278ccf19ca00fc011807d0297052c9df45df81ae34b2277cc89056e04f468b42b7875631ac2ef84ef1012240467082b719020ba467487550e0224fa15bc5b3270212ec15b49019012177c1d58c6b05be0b7464094e719d120260d7832109de30bc0de8147035e0c842ef84ef0b6630bc1d58c6b0efe07040de8565036e1e142b193810976539c18e82b706ae202416e8c19019e312c05a899d131626544d08427133d20262d99381075631ac25d82b703821e2414d83210f0a06f418e94e725ae30bc6568d0105fa307c0d781c1019e3144ac680b50bf650da2efc4ef0b6630bc1908789038206f40d787850bbe07c418e8ca5276e47cc14d880905c20bac4bd80cf1202312c6708c2b183124061d5890118d530ae19085610f0a02d4a1b87cf281a36246558bdf1dae30ac6ae497b864200d43c281bd063a30bc3bf81b712f63402404c32109de4edc1d58c6b298600d46528785037a177c0f8831d185e1dfc0db8d81101234e416e8d1512f7039c9e5835904a6007c6c48cbc90130e5c61b803f19fa07c40e08789053607642b281af0ac609fc0678c7919ba364c01180b500fa4efc142880912f625e42308008a76f0c840de84ef185e06bc0a34ca5864206f427785b3185e06bca5245df89de16cc2ef919b26e608d466382ed18f9177e27783ab18d6177c17682e105d64864a5e8ca5120232b290cc5b30f12070463e8c89046a173413f81ed0ec21a6600582108bbf13bc2d987890382331ca5e82350b9a326c0f682e9001634e42ef821089df1e240e08c6f03f20bb4174950b0216208434c803d1a7213bc13f8c7919fa1d846c9857902be30da277c1bd0f0a487c6ad83cb09de21443e293b72542486491353b7a76e30daa85cc6f03f20bb4a8582e91a7254343c283210eee1c3c0de81f1063a309c3c481c119fa0a6c8ba839f0cc6568aa86c27f18f2337467e82b51b25542e0fc82df05d216dc0f88321075631ac2b08563095a5434a8d950b1a01546e1d58c6b095a16dc3c281bd063a1e243bf81b70cfa41fc16b82d50eaa003c1ac81ef03da0954008824329f21b22a86c3ab18d60a7c35a867d1a01540e1d58c6b095a4fe2a4ac2e729294ede115802500ce127c9db54d38476139494654bd8b6608d48f9546da8da00b40138c08a8db322c0128c22a86b1594a2841fd8b9a07f267ac56108ae33d2a19c5cd0c0150ae06b8c26a83b307c1e68d30985750746a383cd1855508e6ab864b19d950761e483d1184535066a094e919a9318e0e08561035e318c0698bde81ab07042b081af01aa2f7c61549df8bc217944ef541b89ca0cca67acbdf19e9503e6ad8d9307fe35c2a06c5610bf6115a9fcc701251d4f864de852713914f6e15f9164a78f4dcc2d98c26a773321c3868d68a76f00fc01e53ab802601e29c9cd1305ce364a9c7c561089d100e01f804100790eae2b183ab07da100a9c6cd4929ba34121d5c3ab0807100c63a84051add100e20d840318bd0eae2c6856307de0eac9c68d570836315a9c6c415082e31d29c4c7832871))) (q (ReplayFast.packedGroup 6 0xea002c03b028a1b6c085803b007a13bc09d8005036e21a42d585ad1b2506de085803d1936121c2ee400580761e143bb84ef0276139438786db0aca52d40858391007a06f42b1800529ba11dc23a831b01b2006433685991c2e0fcc1638c9b277232340db8c7d191e077417e80431876155c0158550858f159401d94b502160e4401e802d0f1a359c6968d15198e35c40ee82fd008631e4163855180fe1ed2002c10b007a0eac63585610ac6360464985ad0d3e00b424987330aa20012277c10b00761c0463785a7027635a4a8484ee8bbb19bc61d802b2459117e22f86c3098d0c06085803b2a1e0c0462d423b809208ec98d410b8bba042c01d83ab18d61ddc2b085650f0a12ac27494572b89177e09d803a8bbb00ec61785dd2a12351a2eecd570826315a252c03d0eee1e14a488c6e872f16542c78600821753fc62b83ab18d612b4a7f839727f219d4014810a872f01fc03e8d4082170eac63584a529fe352406f803b29f234f49fc810b0086051468d8c6f044207640f8839700121ff40e882fd0b6e341433e951b0d6915460b3855089df00f41d58c6b10d235cc25294dd1afa06bc685440382a2522a0fcc58f0bfd06de2b285630e7906be2d69494820f00f46488d7d1ae622746a3403b820e00ec1d58c6b095e49a2083c107007600f43c481c10f0a06bc6138035297a16cc0f6829b251e1f3c9c792b91d0233d20d7c03b24d1041e083950318dd041e01d85db184e49a201dc10700760cc4947403b835e041c11f8c6f0b4e08c4410821703f206dc016803b08fe19843c483ab18d61ddc24e8c2d0806541ca98440381be169c01e9278836f31bc2d3802d182a100c1ec81b719fa124ca37890e836f00f41d58c6b094a21a467b41af836e041c11f81ae820f13bc083920f035f308c62b8c6f007a1e240e08777035e033c6768663284602d44c44107820e30cc20c8c04820f177463a8107080235ba083c5dd18ea041c27781f9007a07040d785df1b26124c0678cfb016a261234dc58d03d9177e2b1944b0b7a00342cc83f28bbb13bc0fc869b09de31bc0fc81070bbe0f6401d85650ac6235442487b32842177406c847719ed177646a88510fc200b401e83ab18d615842b185dc8bbf00b401e83ab18d615842b180df0912235442887e10bbb54f4084410789de31bc0fc802d007a0eac635847f095a12740838c05298a31e463288d510a21f8408481670bbd041e23f84ef18de177442887e1020d177646a84191865041e27781f908fe177406f802d007a041a2efc8d5109a22d42d3803d075631ac2b0856329ca20a22eec3ab18d6127423f84ef18de00ec6168d7f07b2235442487b3284233da2dfc5950d6913be38681af0382033c1d58c6b0f121ddc30294310ccd035659883b1165900f606a803c836f0eac05f8c6a81ab11fc63d85df285616fc27785650ac6035468a94b924e903562ef81b706ba50ac48084ef0916124c9c6403d81aa177c0db835d285624042df84ef0f1207042b285630bba44b4ab7921f18de51b401d803d03e2076414d86df19fa338467d8c1519da1694a5c840311aa0e4467b884701be19bc44f87370f5a1824664807b04c11b7e0e0878903e20a6c2ef912d0eee198c2ef956f038206bc06795a28bbb177c0a28789038206dc13f876101aa0eac6358777035e033c2ee86630dbe12aca8e8f5719e11b7e2ee8c6f007a00ec3bb87890cc6177ca1585bf28da1b7c6c98c3319f6355c2d286608dbf177ca15946d007a06dc13f835d120213bc36f8c2319da4e3462b8cd5072e037c0a546df807a06bc0e080cf19ea0e442d1803b036e09fc2df84ef0cc230dc4518c05182219bcaa74661843a30222eec5df1b121dfc6b28c5b083234f206ac5df075631ac0e081af01aa31bc3868145019e50c42ef823f0f121ddc68140d592c616942ee85df036e0d74a1589010dbe03546198cfb1af200941e98229184903562ee86df0f121ddc2ed8661038206bc0698c6319ea15e406a49638bbe16fc6c98cfd18f215e40a28c36914715942b18c19297230b2413cc4103a11dfe1d58c6b095615842b2870d09d11b7e0a285de8b7f06dc4bd85de856f08e4a5041b789de0eac63586df036e1294a6e8d14836f1b7c2ef84ef075631ac0db8d151a1a4b2c60c82b718de042c2df952d1a0916fe111803b0bbe50ac2778c83004a169c24483d911aa347467042b78bbe13bc11f920f1a0a312c20c8d12836f1b7c2ef877f036e158c15b83590b7e08fc2d9920f03da003400782d91b06166463c8d5b07e610046b845bf8efe06dc15b83590dbe209c45181f90052258c63785df285616fc6c08cdd186e356c93a839701be076c03e840325fa23524b1c5df047a4b2c9078d5b0832364a413c77f036e0adc1ac86df104d228e140921e904f31e42dfc5df075631ac33e85b711450ade15b86df0bbe50ac0d781b70312209c63781f9007616fc33e92cb0b6e042c4b182171536311c6028c65004a53fc62b85a7091230261ec8d1d11a92a6e0e085df035e4b2c06794e9153630a41d58c6b080254b46114a9ba9d2550c0fc816b016a252a4b1c1d903e207e463794e90f1207043bb81af241e07b4a36800f05ae198c067829b05f622ec60a8cf7188e33cc20193ff072e037cae745bfa9d209142ef85bf18f2258c61b823d241e503a4b1c16b0052) (q (ReplayFast.packedGroup 6 0x8f40f78c790b6e02cc63a827704ea31f4784943905d62cdc1518ae4988f311c133921f191731fc644cc9b192131fe13b82751dba36b41ec8f04988f099c163896d266a487c623823d18fd311e13382c712da4cd490f8c47046231fe63282c704ce2c346408c76988f099c90f8c8c858f099c90f82170506322c66482c70b6635ac11a81ef26e63244644800b0042491c01f8ccf079a529c3fe87c3093e019463f8e56858f311c33292bd0f520b1c66e8c79188e4af43d293b51916099c90f8c91193633965958ce196be0c945cb4cdd988e4af43d4866504624a8c2284c479916099c90f8cc919ba00c411981ef0b1602cca758f8b199e32841e58c4704f2437a66ecc8b04ce487c6488c9b2326328266dd5011105310e7658c431d7d322e133921f04ee09d46458c791dba336c2d98d6b03de4dcc6d6800b1cca491c1748ee5079a2caa66dc27704ea099c90f8edd191631e47828cdb257a32043d28c7718fa0f642db95131b59336e13a82771e0a322c133921f19b6090c01881ef0b1602cca758f8b2b26328266dc27704ea099c90f8edd12da08cc1478dad07b24ccc6504c8b84ea09dc133921f047e08c411e8edd1e0a322c1ec8dac99ab50e4ad14cd1877e1d72144c2891721333e86682791d81332686282791d7d331e7009083079a4212662cd9f1d5e0f347584c75935e099c63a4cc3810602ba65ec7790f16198a659d58f196354a471483cb1c6532b601385a72b391cfe6ea8cad0e7e375a656c3cb079a3762623cc471d9532a62298ca5a84e0fe264dcc9b04f23b2c1ec8ebe9937437c1ec90c499333efc387494d8132025c4a64c4b826204e40bd4915922a312c85d4905920a3ae2649d5011b6932366458c911912323413c90df18524312648ce1904f23682647c85507f132367658c291d7d320e6418ec4991709dc13a8c519b5a3c1473a8edd185331441518c28991339bc13c8f98990f4a9ca1c4c83817202d47094c818f42198c059807323fa1a849534c7f84f202d470c4c7d84ea09dc63e8f0905d62ce263ec27704ea4cfa63ccc7904ee09d475d4c799d5a09e48434c7592da4cd46324c6f8aa6155493195fa98d7141c2a74c659ec209e47614c638f3e1d620c6c1b30356063262fc4cf036d316e3bd87710e1d30b661689fe98af17748df854c98a330a41578836989f297415589989897432c1ec8e10904707344114c47a96e3afa621c3d91b410b46168859e9883432470983cd217d30fe7df8300987745ec3bf4c3785f6130436c4c338dbe167a616c371173130a601f85c30452009c2d38c289857003c5654c298fee17ac150924a984f00fc2e18c58984b111c59a4c23810e306260fd3ef06b1307627782149833050409a817a982b4a440bd4c1181ce007a606c1cf181305640c54c05864a2da25f2d55b153d2d660d681bf01a52d263b987830ccd2d161528ae49597159416b4a9ba3763ebc2e48602886710cc54d842f16b12a6e2198b49088a2d1a281c5030c320fca0dacfaf1146180c2e481b4952f0d3c1404a6f854a2bf24bdc38b126206da219cb43167a10cc5a0496381ea48da480c16102ba007a2f6d0330bda40dc1fa902691ab0734036926f02f60294914818a91a70dfc7fd48ad83564d12451c38d024205ea1aad39d06a922762e591e69107074c054817a853b447414e405180a201340bd48498b4a124ca97468781e61a1c96e4845879206ba414c031196520862d692cc8fc30b9ca5847b589262114903890e87670ecc3da8f6f091a3d323dac48109063d521d9c3b31ee11ece043817a8c4f189c5658ac68c4f189c5f2478f87e20fbc30c85088cf30a4473d40538d5e014c33b86790cba197c0db40539abe1aba002c00500a51aae00286aa8f1b00146624789800a2d123c2c00525fd140600285008eff0014a674777800a465a3a1c00528f104b6002812c836b00140da4467800a119a39ec00522c11cde0028c0c8def001454b467f800a19fa36fc00521a51b0e0028f388d3f00147ec4675800a4bd2337c00523d9038e00280e28c03001465845df800a48ca2eec0052365159600293748ac700149fb40ed800a03b2017c005005d15860029376808f00140234557800a234a2a8c00523e913be002925a894b001493043ab800a1bda180c00523b9070e00291a4838300148e141bd800a46620dbc0050f1d05ee00281c282170de40ad8543273d041e3c9817a807b0a944cf403b94de28fc53b8a5b051229d2015c00500a60f12002c10b000a102c2068c74800b00ac085800518de5424a98402b8076042c1c887890382158c2ef9503060200f40838d6f18ea32646c994e9005616b466d87611aa20fb403e823b1afe1824661866f0e85041e08585df2a060c0401e8419021616ac1c8803b0f1207042b18c791876531462f802d29d2310c3b08d5107de183c11d8c6500f630fc33788ac807b042c1ff810b080231d2002c10b074200ec1d58c6b0ac2159400281b7007a13a409d847f095a1274083403d875631ac2b0856509d212b424e84ef007a06f401d8561058f01dc228403d821600f469288831a5906f608584ef0ac2159427483ab18d612b424e803d037a31bc2d38869094a36020dec03b0ac2159427481bd0f0a16cc16344ef807615842b2813b09d206f43c28d69190e16cc12082c7a9a60c744a841b7828a) (ReplayFast.packedGroup 6 0x303600c80ae961b1b7c35a858b0db1118e028820c855b26bc2318259161a0ab46818c0d1a1634362eb82429a170e3447b95011b32034415681bd04ce08c419680731a160dec300844f1a021e8c63a4d0b871a1c94685902d061a06dc3d1844e9a1734141a18969a82625a41e34463935e096447b950101a22c340de8267181a340c6858463297e06fc3ff844f1a021e8c355446386f640b423181ef0016003ca7883c488c7162c2c784630789342e13381bd11ee4cd4628837b07161c9468280f10ea631d2682c00b00264e840f74c0d84b22c3447b950101a206f41338d0306fa0e0c1c581cf0056162c9b9947b1819340e6598279067134063a68723173e03c267ec4ef0d3d33ee8de910a99ef029401a8187246e03a46374c8b8b263f2a637c78f01e10af601a82bc98d700d48c284af18d531466cc94bf039e0ddc0df812c989f1d3464546419d4656746ce44a598a241bc2009074855756f423a426d98de03c212cc26d04b20aac8f8930913ed096612c826d055606f41338625262253843ba877d016612948ff8355028a1902136c2ab04b2313c155825904ce55e4312826d29c1313e9848c4f055647c4136c2ab04b2099c2eb920504d933d636a81b699e71dec1a3831a86ab0df4166835499d301341094c7f8b1600aa472cc7f067333a447283d90671317e0058c7494f300141e142ab837a099c62f92bd0f420aac53c828f009233cc1c181cd114600c49484a7984b2099c53c4cf38556099c9504cf1a4de3062155cc5f257a1e843b981bd04ce0aac090838306fa0d0c678877e932715542a9849d24ed0aae62f92bd0f421e9431e8259037a099c679826718be4af43d08259132648141559177189e18b465942ab94da0aac4d44cf3853606ac0dc80ad07060ccc37b92569327317c95e87a1037a099c4c94c5f84b206f413386250152074caaf933100e2317c91e844f19ee33d4451808704c616346794cf784ce096431280a9071e06f49eb8c1899eb497c2c58cf3a8ba334a63fc26704f2481465946418c8231fa678c28f063d33b60e481c712bd33a67688edb07a6368a66ec48f076531e61d98493229d30b6394859e8da74df4369859e84b331e412c8233185930166028bc8999f072c47f4c7984b22bfc0de82670706096495e94ed17fb1ea4af24be18396488c3b49446978b146c5df49c3962a0182339c88717c10d2e288852717890abe9f085110a2a270a12cc26704b2333c1a58673037a31e49d98243040608041578bfd0ec21df405992a723fe31fc33e93bc97fb22b40559228855f2ff4133921f055d19ce66794ec869319cc13c834884db1cfc1368cb2999f00c41198297016607ba1a5c267243e09641c781bd06f60e0c3928c792766090c1018c7f26221d845fe81b306b60abc3cf8acb01ce22b2157c267196e0abc1a58ca098ff01cc31f8c7d80224a9a63cc267243e096411894e1052a02ac6544c3f8e5a167a614cc7d185209e461f915698533b7c7838c291b5d0d2666783491b8230a47a94c3f9f7644646148e4e8ce7333c7318d95185239621a5c90504f255f21a4ce6304f23dca12cc1bd04ce487c99e834904b20ddc91e8ce884b34cf4133921f037a0df412c8ca904b20d2499e8267243e08cc1018201051e48a43bf84711942479c63c4349a67a099c90f81bd06f60964654933d19da099c0de837b04b60d0c1c18bfd071e080c0ff8291069200d40f18c3f0b3e32dc1578cdd18fd0d26148828f040207fc99e8ced037a099c1bd834b069209641a1838317fa487c1c781ef18be45ec00f858f0b6e099c09c80f50ce631fc1578cb709be13943cf94970ead0abe19282ae99db06f4133837b04b2487c1188ca8894312842de4ce981e248ec1fc4c7fab0a31fc173905904f23a7a66ec7510dbd333e72882791e21264ea7683828ce719cc24e80f08ce706f40788753036e19fc2668475132619ca664cedf0dc23b6a64dc48909263bf2648c0ed24a1323672c8e67090e397a645c753036d322672c8e6507fe396a63fce5504f23cf263ecfbb04f239da63cd47f192931d635583c498cb31947a88dbf079a3d6a632cc6507b20f2c6dc4c659b6e0f4c7a446d58daa1b442cf4c5f871e09641a4917b02f50b6e2cc82da988f18640db4c3b89c6116237fc33100e51bce37986ff036d25b6147825918751c2e36c81b6855f262c1578b6a8df310fc4c343b581ea4472151c1b706b6159436c4277ac1a261213ac6f90e1606da0dec267037a09d413b91e9001a25b41da826104ba186c8cf838b0eed09de13a8267037a09dc3328cbd12da576c1518031019607ac2c68c2304c10a8e13a81bd04ce57dc9028c8a84ef099c0de922704ea0a8c13381bd240a09dc644427584ce06f48cd827504ce06f4902896d10aa3192620c5d7122930b633292bd2546532a53cc03103d602cc94b829b002a4b9a13bc267037a481463f957884eb06f4133922704ea4af43d08a79037a313ca768c2c84eb09d413b8267037a4814abc8a79155e564a53cc267037a481463f42c798820b1c70883c91c1d0b1e1e883d721750a8e53c81bd84ce0b1c4b69335243e319413382c712da0a8c2d981ef001a09741c582610c36164c1da800b047e31e49b98d6b243e09dc13a8edd1b5a39941748b2b07ae0f3477b8ee5037a0f1c32f8c5e8547099c1638c470062)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a9a51dc5b5230d26de5258a431476293c3268a4883d736344db81ea986f101c85e4c27891e44625eec58b293d2f4e0f481e70b1a00341f84b87a9de358459c4879a02a378c1ec900a80c7227c9848505284a0d5443c864500e6099c9028fc51a2e342c6cc80b1170e07a40f3858b0b1e002c0078021078a08443fd876f063e16ec16c833500c630d43de8223100a39a47bc945f1f0d2e1e6cc826703ce0ccc483c0352525227e43c835504ce07a42c689068a0b0d54694426984d201cc2828e7e9117172436c487986aa21e2336d18d04bd188602b929086ab18848ec835504ce09a468283c50b16164cae981ee8c4301dc4d7835500e6099c6cc9501035a09a431094250ff62e1c2ab8c768c43099c11f8d9903a633dc0a3435586aa01cc31085fb202a02c4322821704ce26bc80585a70cda40342eb8f7f1116378c1ec8027184d222e96c95128cdb01cc33690148c434d4c1aa80b10c8a085c03989af2016188480a85a70cda40342eb8f7f0b8601dc6f1802707b200fc62c466d8162085c1e58cad00ee378a310c355135e02c410b82670bee17c411a82410cba197c31094a307891886039900b202e16ac6f180271efe00fc0ec839119ce40345e985c5079a222c03281b70f7a18843d7918b113e46e40e8866d186d2f4e80b900f07fe402a5c3d333110658521b8c371167523de1b5836d141d0d5613388f700ee0cc43d285fb28724af49528c870c7216dc008835496172f4c5858b872c1e2f7247bc8f70162191410b807300ee034422689af18a250947e29333014e32a411885bb1a16345c61a83d91f823a441399026986b30d40004d178b4e168c8134d0b80e6374a654d333014e029412193470bae00d40879229230a1fd264fc07304e64dfa640cfc7080e39e22ddc5bb0b8617041e28f82915301cc4544ab99f7a401c1398e8c91ef4cf40e9807704ce4cd40588645042e01cc0d693331b32029c0529615025a21fc2c9858d066a0d0c3ff8c51284a155c68d9441245226bc0f787fb004223dc59f8df320624144656902891ef11fc2b78f1d23ee230e74583151ff1208e41182e105da3cc2411cf6905be41ea367c6d5063518fe36a932e8a131b3c3fa40ffa2264c547a540b390620f5c41883d121e23d2424590e8810f021c7ea407384ce01cc8cd80b280e701cc19880b30bf2142407f8c8104ce35ac11a9373104622b427284e70c7e0a5463d845715720fe2411c5b31ad608d49b988ad053501ce05982670a1201cc11a829b015603fc640921f1951142607f8c8111ed06f69368da518fd03fe05981bd01fd0e0697b83b1032e46b2150c79b250a502a07fc0b3047e03fc05985f72a7d03fe07f8267016617ec03988ad04f308d414d40ff81fe02cc0dec2671ad503fe0598c8101fe099c2fd85f70be244b49b9926d194e22b40de81cd0316208c68580bf04f207346d28d2c837b099c0de80b3225a17dc9b98ca724da17ec03985f105421ea40ea84dd09c6199c1c081b71b4a31ec2b986d90b3219fc669850907d90a86133921f04ce06f4059912d0bee4dcc65385fb00e6320468b8381036e1aec3338423193e3f6c3cd80ff0be2176c1ae8d2f09d207bc1c1800b078e09e46968da5038a15c444a88cb0dc61a2c89288c30542025c71689e8918732040de835d1296230c4d04d2f84ce06f4059912d0bee4dcc65385fb00e6320468b8381036e08d407f84cf131a09e4696cc81193e50dc150911a9a2f06f41338d16870317dc2f8877b077e0e02640cc81016634a6133919a9a4b177c8eb4d03a51a504a61fc35b0e5230fa680c5af0dbe1ac2640cc810166099c67bc5b326e53206059823f268d31fe2e6869e98a3099c616c23f0bee3eb2614ca0d13e20c944fd438197fa0e02396c7290e5a354a5fec38b036e2dc60e08c2c8c3f1dec30f4279998a09e412cd0971c160f3484f40b38166096443cc267244d096612c866510f202cc133823d006248d464380732996198a472c4cd01e921e603b80b287eb0fd4775425981660964ae346ff9a021d5a315c7550705187e30f86d487d71cbcabb42ad8f42198a12eccf30cdd02ce156825d04b2099c31587a5254a198c059921f03de002c07f83c51a050d568fe86390efa07a40f78243001600341f5826106a918ae13382ad00e609745fe86628c0319fc9284143828604f40c5425d84b2099c64094bf243e09740f4858b0ffe239212ec267037a0974a808c81243e52fc67b8d9924ad0976156826704ba1e8437f866284bb099c37f8267037a0df41189501055a487c3008d0304ba198ca1c87710c5624fc1ad460184ba099ca8082ad197a32046cc8601039e06f42eb8c7f1a120f148bf86630b1616542e98c4f0ee207bc1be800f06b6504416b4641966a1a445e4462b84ce487c61484a597320d265958691172d097610b8267243e54041568cbd1902366430094bf039e02c43228259037a4cd412e961510f2314419a83430b26163433194390ffe07bc9b987732882340c01091c1069230a459f847f23ee129413c862b0c823a9a339cb8716e219cc5a04c81855a06f41338c812256346a472c8e52bed34763d292da835b06b40df80ce99030ab40de82671a3601cc1c183311901346e3318d178f420e0a68ac7712281097612e825f001a16340f74c7fa6e605f463f4d138dbe4832685c005078d) (q (ReplayFast.packedGroup 6 0x8fc4d7866301762c2429242d184aa0b441ab492f925e2c8a2c8c59101b6159c0f58281047a08fc0ef81e12a022e6c8c38855177a317e2a980f0977b16440a2813d19252e9eb2b911e8c9b166430d888b036d164606d823f06ba036c2b3832103d62e9c5de80d1035a54046cc84231736509499888830c9a164426991bd08df136413f81df06b648dc1bf846f0a9a050a2c8c4d903a6159c8d784cb0056164c7e5850d0b21193652493070a5658745cb8b0516da2eec3268ba4977b01dc06d4ba78662036a54ecb770e063eca06dc0db153a2acc56ac70d06652ace3d0866317360ccc31c863b0edd2a7606d8145035a03441998ab30cba2a72559c0db03d60ccc3d081452662029c26f83791b3206b4a808883041a029406884230ace198c5cd8b09027a1c1427289af0eae153c2838479260e28cc51e8a5d14c6297c99c8a50946715bc2928a3304362acc7ce8c8905ce39aa559cf1105ce3e32519ca330f9e369c1ff8dac946736dc1738df68f9f10642008e388a4b1f3c2924a0fa29e31e488383b281b70ccc38687a50cca108c0a289af09be4a941e080da91df0dbc9d740db8f4a198c31c84e50ace4cc47e580db0aaa03c2235c37f1cf60a0206dd331014a54043d292bd0cc6139426f813d03a6159c0f580630162059ca4c846b028639ec1ae850f14921e5c2b48891112620e44608a0f19660ce439f8c65146600a406e80db282e23ba507ca0f149128ce65983390e7e319403e8029013623bc3e587190fba1d0408086970205283e5c68b7520362caa2a9d34b0aa52486295852d141d1f3e49083ff080e3a42292c92126fe3a6a235cad503210fd65de922107e90e7e2958525176507ae03181eb1466113455d41eb83a62e9c03b81eb00c60e7c62f8da5146646543e78bdd15622afc5598a99014618dc2358ab70dae263495785d70bba065432e87fa8f9f0e7c519842303d6074c5d380771b4a03dc62f80630f9e2ac455f8ac115662a7c54c852b083a1a440518637112a11ac4398ab709b258fc55a47cf974e07ac366916509ca1f3c616c67d20fd0e7e616806317ca07ac5d380770f4a17ec1219439190e4af4b1994d5073d30b66548c2d174d32a65d3807703d6090c33285d7089a336c4d78d170d1a346c3b98ca89a37018c4f24d1780c62ac266dccdb0bf62e9a66dc1eb174e139403b8c7b0486137c95487a500c627943468ab099630efc0db4c5f83fe4a8a5eec5fb0f4232f4a1292a5190e155c0084acf8bae172c4c683c0959347f40db419f850a067a51ac0cd019605ea513c67d2ad107ae0318321144e28d4211844d174e08e4198832b17ba1e8495e81ea8da71b4c0db4a9d96ee0eaa51bc7a5254928d65138a350472199251aca2703e202043328a318b9a4f744364a27a54607ae19081eb00c628cc211844d144e28bc1958ab1154e2a6455f8a9f15662aec360864d146128ce9a98ba6913f2aac5648a9d159e227c56b4a31956e52bca9d4a27865e0cc451b8a2b144e28c4519864d09be28d25eecabb154e2afc54f8ac10d821074941955c974f07ac0318a2e920f5644560486d898a074c0288883042110b63d0875c83d707ac10b919a83d707ac0f880811a2e085c216812119b616ea216c2171a2e464c1078bdd041907ae4838d1700c610b4a1291bb10da2ac410b9205214a2ca448281eb174e32c2216c2171a2e018c21687750efa1e2c0ca8c5e885b346c10b8d170642199422692052546241c031812103ce07a49d193a5001a003c2c6858f2a020fc43318b9b284a15bc07887a12c4a143c1ac835d15622afc21695cb153d346e10b8333120f345c0d68d17042e346c69491e91b32241a694c70d1a371e9468b821700c62e6c4f28c5f98be2ac268bc217244d342e1948abe9a130d1c16a4d0581120fba673c3470e6d32b666387391d79317e90281e718be1fea27cc4f90a99328e3cd86952bf24a0264fd51f154d320636f946698ef1c947d94c598efa1d72076c0ed08f52e9e20c8ba698a3228c4d89288986f3e6c1c1486d90da2afa539c97f291d1d6e3ad8a7294eb07c410784ef810213ba539d59523f910b655f8a9f15822acc216961c94b7296c5298a7514e6109c5384bbda1fe488476c4ba79f1e088c7014b878f4a4b4a4e2c901183124ee4e2893a96df23dc4f8436586ca27c2432c52b10c92a2e0b1924894fb028c6514a558a5e2842524cb99174e2dbc5de864d160d290e3cb92de9483299c3268a6288230b5c9de43f788220fdc2048ed2926f29545208a8b14fa227e21293388d5f1b7c35748658a6e276a427c52f2649212631e893690530e2c0bd47f1a2ea2e1a3b7c0110eb11a6626f8ddc8bd31fc42f483db07ae42522f4ce0307aa38222ddc1e903ce162c34c45a1a242440c1e591488a0b00949b443c587a243ba1aaced5002e36a2031c89f2612141403183c505f61e9436d835500e6099c32286631f8a48144148a431a2e342c0f3800b001a21942dd8b090bd2229c490918b1902327c9ff8e68878b018c36d835500e6099c32280b1240a14144148a4903d2079c2c585a10b6e002c010803504260f1495193a31152342c7e2876f0b7617a445587c3109e01941118f811f0621247854a4b986e3b0a524c505148720a41aa8267240a018c3d280730cc61fec684800b03cd20a603187a506aa099c41486632ade) (ReplayFast.packedGroup 6 0xfd2031c03b021e036c0318d990b66340c3014063821e036c031865d0cbe032c066814d047616cc0da414d821e4a8c058c5b32519018e01d956301b62d24087838d14620c7a01dc03b0f4a4a9408780db071a018ca80886d1f5d018e01d87a5254a036c0878c2f257a4c847d7403b81b60e3409086d30c8a07ac0878aef284a2e6c01d82cb029a0b3497682bf00c64cc491b81e5006a4cb44e28ceb0bba0c243c8893f2662271419081d3293226bca8083350846317ca028855270a0d7405883e51f9618242c987ff02c22e4c3fd833919661cfc20c8b0102860a147d34161924215a444a88911056218c57a82f1094a1fec19c8cb30e7e48942d48807100a206c45782b90c5e4de4b0e8ba4829b28d40b0814c8513212ca8b403b935e108c0e9812101620aeca80933109ea029c05291d116364a4c1848b0b03da003c16c8d830b2a16643ff83f104ca1fd428684bf0a1e00ec4d7852505120ce465984191f3a101c10e90f6961726bc2c5858d0b6e1ffc1f882650fea143425f850f161600ee01d87fb067232cc39f8b4704d52c2e4d78525163e0a261448b0a963f32cc19c84191f3a101c10e918885132bdc5ba828917152c6e01a915e857704841c68071146a03bc15d81ec95df1b4c08780db071a07ac32e865f181616cc30185df24b2003c16c8ce7152d21be2428cdd221920f6212960e8da7199461780d08ba3174474d93031d2917462e8901f083241022e8c413081a409a108c01304210d6659a836f14110af65de93ba828719045e5410f857a036c195807703a604840a380cf014e029408781430bf645946168c868287036c0e98077019e02941958121028e029c087814303d50af606d832b03d62f74195807703a604840a380cf014e0294087814389d246ac07381df246d036e0a185d10f42074c03b80cf2a0206b427a80a701b6307463f8b9a81b7050c0f585d106b2036c03b81d3019e02949a380a7021e13a491480d1084613d40d68d992a0203dc3d080630162191412191b522ce0efc92382bd036e1cf4369883d0d76519c3ac875706ba143c63583e515de2c6c4378ce096372cd459c93671122218c57acb2d26f22b92437caf517922e946148b8310de2ec257ac32516ba30a45b48b6110de2d8a577caef17262e5c59594af17192bbe10b89af04fe2bbc662868d0832067e0cf8fd08ba3050c06d81eb00ee4d1c9999501232a02940539229021e15540ef918518dd067e845819f1f1d0d660a187a50bf64af406d81430bf650e41ac82432a02074c2e84aef9f2a3f4c84f819f200d0d6603b814386b21fc40a18aef0dea17d42f78af522ce06b41804af5828630bc577c7a101b62a2e3318a778c7218ec63e435986b22a2c53b4ab39a4e308420c8c4c951730bc1acc1430f42198c31c80db06b2366499892931f964654852435981b6050c3d086630c72199465e80cb006230640368a8b241e4292168c2d106b12a36077817a94ff020410f8219182507060408ce30436306a0a1c143038229de06d85b3138b36648f992929237308448d8415082e31c248dcd850832319a48cd47d19f1070661781438286036c4e295011736070415e835683832714a8081eb02864bb406d8645016226bc13f92b303821fc44738a5d120a23a448c8b2907b23f447c7891b212d0af66cc9331057a4a4a0e0d4250f4a4a9438781c10d462bd2524cc0101e128ce61581ec938b050c1c580310cca032c03689c4940f1e9438741438286036c0f587f1241e281c14088552149281e50380db02861fc41bf94ed2566239c49b4a0783d6199465e80cb261e162c2c6925f2546281c1408c2304c9281e678837e926f29ac5288a5914da221c522491b807e170c63649199c06106470548e79b8e24622a7ca0714924ba41b4879703922bcc1ce8b7a8a0f42a47c8900088d740041cdcffd081a3a320a1c0db0f4a198c31d8639284a1c3c95e8b9b03d61a8c2db81ed25ae41fc987800d0cf6540423583f128d215348bf40db82861e8406d844d285a075c1cd866527ce0c0c3868a570665036e06d823f0286036c3d08cbd284a198c2ab8145135e0cc47e493311f96149206dcad502861e840f580db156632f45cd8663257a0dd41bc83332836246c38284df03a6051409e81370eae24dc53b854f11ce483c5849501146632ec2834a579f9217b24c9ca57151a581453f48fb87923ea20a1c143089a4b8a0a1c1eb03a6051409e933109ea5404052814319260a044d7885501e211be2a9899326e1050e0a280d108464cc4052950103d6074c27a80db163e050c1bf823f04fe26bc5cd835b237a11bc58d467391f63722237d4ab18dd050e58f833103d6051499880a72a02074c27a80db06e6050c3398aef047e08c413f89af173611bc27483c30a820ce43fd873f196650145a3c2851f3911be0ef9237026e04f4093846f01e92c7e0a29331014a54040d681d309ea036c2318333027a05143d2870d0e0a137c2728b9b0cc624dc58489af14ee03c451985550a9a46f4a344a7794ee2d0258cc28504d529de5a384251631049e169812705a924de49b8a7696374bc45c94b19968e2c7c574933916a52bd690a907e95df2c6c5778b1915d2221c57a46e58f261a4437246738ce62f8a63cc0bb0bd92ef6a548b388b231ab48fe40db81b616443d081d3028a4ccc19884f5014a))) (q (ReplayFast.packedGroup 6 0x30fc3c887a9127e30142238357075e0d56ab08355016a10647104357888e072c8d680b51d0639747388ef9050a0bb457242bd807650dc03580b9057a30a49f7815d183e0d5c0e38253127e2b2c8bd801f0f221ea402b8063075e111c8d680b51dee397477c82e928d530166028b3488d700ec23580731aae2f946298966943347f4035446b88d616cc0f7800b1aae339492386928173320c05c80bd1b4123be0398ab0816f3a3c80880b71bc50af69dd82bd11de593a393c727143135868bd80569abf355c6aec7f10afd356e36a91ba9aaf2d248dd4d5180c6111c6714d49a2f6495a3d9c0830f65351e21c843d12dd1bee2b086fa9a8312b46684d3d8b92177269cc0e70e6d34de65983390836106487549098716507c61e48f987820f0c2c98d7a9113242444488f889a325342684d35881a45142448f669a6706543334d319a6215fa280c3bf2361133626685008c4345ac3104d318ae63222697d473050134b643a8831043e3c32694c03b2bc9309661289809a4f11fc92888749a371d2c3c64713895a06421ccc79707321c4a636c34f18d933d6963854c98fb1e9443d873698cf47cc50c495f92be319c20c8cf48e4f31f41128726943331f450c821f1a35347e3498c7d044a08646e683c91b951c9e10c8db11b8a1c9c6e84d1b9be6377c3938db284e701cc1394d17879238d2685c1cb0e2534266e782851bb5340e72980b71e3d09ce7938f1504e6394a67acd9f043639b24e2c08b1389338eaab894a99c32bd4595419f92be067a484d0951212380a66ec2e720ad336e04283f29913322466d8417083242c266dcebb082a3ada04cc0970132252a662c72506f532ee0c894d50ebd32a64f1809512cd294e9f99385173d28fe25785548bd70b941778f2a8b57291452c836314d907d6473803b0c8a0ae451f8a531ffa37847be900503ea16ac013803f249a17aa356c6a50d5a167a644d0972126106c75742b985722972643c67f08e931fe12a859e98fb31f410c82251b9131f66f2821f1f0131c631e929698cf382c7ca821b200d257e7fe8e0304363e3a38dcc6714b9023602b895f011a1c6c989495f84ae007a447c88f1fe6257a636c61b0e61174e2eb85d298d700ec2284c67972e0ca45954c5f9a162a7a629d21d2cba4002626c5df0b3d0c7636a831c8ba726341e08d1f0ba60c7237dd36f0b3d1bbe2e692448d6f06dc35586d886331b5418c45ab8b4e16ac85a43018df61bbc18086df0d6d311e01d898297f703ac16c46f988861be258fc4ad0aa92bd65cc836f13fd082e366820a95df41c483383cb20ed082e8ff820a95c32e5c2f18b9486d3280c5d9836916f124b657083c691db2e645c985151721103e5bf8363179505364768bfb081e44442098ed8819b03340a6892d163d058e0b18d04884f2da45df8bb7084e2dfa105c20b06012b8690086aa925b105c49648838362220a546c185030205ea507c74b0bbd23de01d8ae1032a3e2a003d01120863fd47e180072081187e3c1861e90df162c96140eb81d62a321d9ca0f07661244437459d8f0e1de438742a7854e29121fed08d0b3a2bd41fe8eb28d9323dc577420b84161b2261ecb5d07d9120678d84811e410a6614c94e098573c9482882e71fed0d364d882d9069a0a02611d0a30cfa20a607780eb10520b5260ecb5d07e5186678b900905ce3fba30ac6151d224d5c81146158c2a105420b8e9a8c2b412c20c8e968757185430c83ab1a9d0a9e59b82a715c9304e3cf870e96f7588436f4b5d8c2a311a5a9c58d261d2d1e3829208963f3b5420290f2839f073ca4c4b1b8d4e0c02379c61b0c2e1bca585cc4d0832349a57ad08d1d5d23de2f388f717992bbe47b8a6894ff0e3467a49c5a84e2712471c8e3141503fe07f90fd0906441227ecb0909fa06da512ca25204a414479287271fed28c60458280944b088450ccf7b1f023c2c3938f8893cb14a42938a1893bf0ac44d149dda0d229824e2d485258e51ca4bdd0191e32124c80541f98b2a07e2490c9df144a179c4ee4907a3fe0a6a47bc5e50bc229aa471c9d3054e27a23dad01f1fea410c3da8f1e85335114024944301520a62457c6d525152296a12928a910706a40c4487b8f4a25ea282c48b0a0921b60909624800f0b94003484b86c6238a41ec36f26d9206e3cb915a8def073437b480780e63f12066c42301991fde47b89068f6b00b43da4727892630f2369c07313c909462c6825084fb01cc13e42b380e60aca144c0350511070653f81c08d0b1a14684462f871e220a0ebc7a303ad182608f8dee80d31c9c034455d8686163c13f858d1c5e098a277c1f109dd15462ae88a48a1b009462941fb83b207ea0ccc48b033103260ac80c8889b1e4c9e9440186c221ea1fbc36320350fd62a18e3085a3088c3fb419580e606520aec15d05a10e965b1832717610d668328a608577423c79b849321590ae64cc82a515ed07ae00693aa81b7299451e8a59107a297a01dc03b089a1b4a031c359179500ee06d803b22ca018a0f2cbcb0a622eb20dac9b90f2e2f42087d229272d018e0da950101b60e346cc80630076043ca128b9b063e21b42eb858b0b2616542a886b126623f2c4d7856f0a4a129419c8cb30832101c70f90f70af243920dac0db00c600eca128145265d05863d688470749053606691331de6100487f40cd87ee) (q (ReplayFast.packedGroup 6 0xabe15789be96872d0c1994cbf801e32b696e859528a9326e2bd87aa97eb0e2c1694bd9849e2fd25ebcbd70bc62f62646c1252559320e1e58df89117222c472c8e507aa0f5c7264c67ac5626a262fce23015a0f0a629d1a326562fd24dbcf4b1eca0f646dd4125936e175c2c58124987f27fc2908b9097e714845f940b9847e484a05bc0b9016d30a60059258983f358400f4bf5a23a0a52148c291248524be4978f4321ae0b9c82e49bf97ea26fa606c21d045237420e4c1c90ae12fd64e5851b138d12fe8e884be97cf00340f64bc58f361b9a5d3c57307652d9e8e480e3181a045a5abc831016a09b20d1ce810346338a543ca5d150e26622a3cbb5090a2f9a266ce41016a151a074c0e909992d465978b7906c2280a5a1c6d510592b3ea3d917e950f0ac45ca49b78bae468c5fa8294925f24bc79882ef20f524be17182e51ed1249e2a58f0e88131024982903c8813249c74884091d290ed614a81b303720ed2495c1b303560622146c29723460a543c1877d223a039c1464905a46e4cc2472ce2b07b6445a46cc8d9174e4eea46cc92f2775223e0898f0e9117452c88283d91c7d20b65b383328307060c0bf817a90532d0c22189828f1f110c4d64789a2fa0c7a39ec72329e51c9e00a94548df314cc29889e08a2b2d4428a8b4a8da3379c5d945118a22149c5ab46b7978a2f2a340c0950185194641482d68c9b1be432846218226495a30ecc5f145d07d69149256805707d401585e989ce34a22a7c2ed08d511be41691091eda121c7a8446ba7aa236487883d3222d07d601585f50bf607d43d28faf0076137c27284e70e0211ac8f9925914ba29844568ca7001e468423791bd0c0219744478823136d11be1d6826d246220c2235c02b0bf61c042fa81f50f4a3ebc0e0846b0cba47cc519872688d700ac2fd870109ca137c2fa81f50f4a00ec33391b70d32347c5c682b923e6319c23c8d2c874b0e8c1ac41f5874a090c0fa83a5805617ec9358ca7115a00ac2fd84e509be17bc1a887a50076468492c924f001e0d6469388750cfe19742bf41f580561e9495e802b0f4a3ebc33181f50d3222221b4c3c311110d5e5cd8fb286ab228c67242bdac9e2f42136c26d19190a8e5978b63064a2ec2136cc9b12563b7a0e2c3a514c1026604c8ca8805700ac12181c50fe209b4015803b0bd22414444845109ba15cc47c908c84db00ac0e2824312a200ac12188e714b90716a1291ba80c70e8c875402b8056197c32e8063039a0d5426e84e30ae6095c0868131038a05f4669891b04b305ec30080850f1d0716031802b06aa15cc12b81310222137495d81cd0389095e0e6926d03150716310818e80c7018c1ab802b08d6077c1aa918509c615cc08b801901ca31ba031c063005636940ea8c6a82571e6ca7e808d8f361b8a031c08d08d600ac0318ca70be217dc1ab865d0cbe176c095837f077e06dc0e291b10ae60d520e2c6df28ce1364445412b84fe329c456926d084600ec1ba8bfd187e0d1c68986bb159646f415180eb09ba13640e2825719ca50dc602855507662cbc5d8812b0541095e43a8bb1171a28a40a18ebc811b00ac235835700c609fc653926d159e17c42fb865d0cbe02341bf83bf036e133c1e0408d97fa30fc3bd84cf0d021ada031c02b06ae197c32e8ca708d60af42fb85f1033e018c4c68da503aa13a48dd86d124da1bec94482d923a212fc36a82810c3a22b48d0801908dd018e136802b0cbe19741ab846b0bee17c493686fb194e0af40cf88ad2342108c3c4825919ca023433f825706d22a1c2a7806286d3108c271857306d1095e091873c811b00ac32f865d194e11ac2fb85f106ae49b437d826d0f1222b40ef859f0502095c30e861b0c9a45ec04688e5036d0da61d98369150f4c1c51fca3f05da0b847964a3f947e3d1a12cca871dc609646568b852cae2cea543d0551e66331c84181af211109b6015865f0cba0d5c23585f70be2329c15e88ad2342479c0a381d50cbe197493686fb033e0a04a39826c947f0b7c83046fb8ac231fc37d446ba4d611aa4afc4b528cd11f60418c4a88d711ac015865d194e16cc3018a9b0b921fc423e8c4f191111f601585b315361fc430185cb115a4684653865d0cbe00ec680924f0572257c75e8a4508fa29aa507ca0f06a125065438a4488d749ac015919f06ae197445691a108d61edc2e485dd24b232fc140446b88d61a362d98a9a88fb1a44536446b994e00ac32e865f1a0222b48d08c0b233e0d5c01d87f108d611f42d992590c060a04006800f0b9209948df847b10ea0d643468b8c88fb00ac653865d0cbe340445691a11816467c1ab84d909c6222c92c8281001a003c13291bf08fa2502235c5cb0f6d0ebe0ea8da486af00ac32e865f0b664dcc0f7926d194e0034007835509ba138c2b9860118dd0d56635802a857b340436f8d4128cd067e8c787588057357c2f8846b1aae077c2e88fc9033e0af40868c710056061c0a6402b822607345a482810cce1ea4015947307f100ae3bc916302b246f401587f4857b067c6af85d11f9201ac33387a9147e05320cfcd5f0ba23f2423581df1aae099c2f885b30bb600ec15e9257264e479c13f86670f5226ac0cf8ce506aa50da0cfc03b0c8a314c0cf8e0721360f344cc42bd915a4684653926d00d600ec2bf8ce5286e0af413f837f0cce) (ReplayFast.packedGroup 6 0x3064038806d02c6334a14cc06301960704090838d0bb208342748db511fa1c2a031c1c10076142430285d9041a074c6d291950b7215cc2e9919300c624e430a40638ff62774471853300c507062ec8509041a07049d6829919ce15cc4a88c888533339c2b984dd0bb208340e093ad019601c403684230a1200ec1b4829910aa1fc41fe43698c0a07141d18c211832058c5b58596838300ec28486050bb2074c39a81c106d2254447384f52a02118a39ac03b0a12176410681d30b7215cc1b489d514e22544299900309ea24e21b4c5b909ba176401d85090c0a08340e98d99028e46541b441c58c0a1cd40e289dd20090da68e487f106d11bfe597832316c517662ec84e7028a16e236cc72518c5176601d820d028a03440e985b928f6137409e8c7b0c2a033c05383c3026e176431785090c0a24e44ee88e32b5e0a9a33fc92113aa285c2f18a148c4f03f415345d98366330a2ead1191c9e0f34898450980ee1bfc99980a9014e02940dc862700ee08340e9803b0bb2051c2848037006a46149a980a5036615cc637450989d200d40f08c11230a46ac2ea8243248e350c28445d5842a175c2ea87f48bb301dc068832b266602a405281bf0366189c03b820d03a6339c26e857b0ae62eec11f8c7b03c208c430a80bb18de321c33f85d90ef61b64645850a913f1784374462797fe189a39ac735150903b603b807103a603b405492370bae510ca668a3481db01dca22806d11fa227c10991770b2a175407684d2913f0834385c5d70e151cd64648bd681db08340e988fd01d91c2e39a91aa8c4f189c37fc4e70b71189e2dc84dd01a215cc2bd862703a6033c0548d992a0206b4106803b243e079c0f4800f16260964078462783a6033c05481ad01a2189cb0a82930b2616342cc861b1f5a0cac2dc84dd0af61c2a313c1d3019e029c0528d992a020344106803b0b7213742bd85730dfe051c8ca8cf7006a53546088cc5186e0dc46ce86268dff074c06780a709ba0f0c06885730af602a40d6820d007604f4195823f18f61bfc5bd85bc8dff18540398a9f113e2ac4632846b05de1a4434a89150dfe2b4a552d17315c62a92313c371167e189c8714ba397460b5a4b5cb1312d533163ab8cc50ebd36d64c68faf09d136ce1918aa68b7f162c2df4db198ca0ba448a4da78e4656f26cfc52921f5367612192a91229365672782ef1b8136166c28f529b27518c4ff4d8da09e392c10d8fb69b133c941ec8db29b0b0bbc88c43718fee0dc26c0cab106d627fa1dec02707792d4e0f3828116a609926abcc8f05010dc61b88a9e99d310648274bff80ee01c40f34ba3ac422b2a106c4e3041928d618b831b0baa4b3a2d0d4e3246d08365d18d57041a04d41c68a3519d213645ff862f007601dc2728605027626bc24a85d10afe05348358939095a089c55182f305da2912106cba300ee355c09a862f00da083401d84e50c0a136467489af03a636040df80cb14f2174424a89390afe41ac2d089bb0c9629a26c0cba300ee355c2728ce9135e30646108b0b8fe22c2a6b8c9191841355e271803b089e4f7227fc4ff1a092ab6556836113c5292e5258f60977706b4a808a7896db2db476d8f05082a3bfa5b6cb6d222a105c8a94b6d8836106488747398e7232ca2dcc03b089e03421afc35f06c912ce2dc945c8687044c1a184ab08e10d0e259814685b70d0c16d95e896d72dac2f08ba516da2eec99c8b0499d305145d1cba301a12b8610b8ae09747138c6734b6b97462c0c5b593391771339e01d844e95c31b245704cc3828a4cc2003d04120223f0c1388006994f2ff469c4b45968a2602205c40b1b592fd677b8f6702d643525b7cfe100fa3b7256dc073157d0dc61b88b6e95530654ad1838f036d0e7e5548ada83cb0e7c0f24acb97ea2b2a586c073156913ae81c904d09d64122511d2eb19d20a5a510cd9b044639a2243c487203d287e1528b0482bb00640ae82648cc3169c33049e18a3e2efa4e5cd71166921964328ca713c127265868a211446147c50f4979807a25e24e3c9c9138e147c4e545d9836e17649314ca78a5a2a4a5a2cb4514892fce05a8e5c939314ac28989c896b7385405a8ec88a370a3c66145158596355a288c5150a222d6c28d8b54837b08ec0de4661804e1982586c52d17e5223e2a5888e92bf1c044af4a5390aa294a30bc77119cd0db61b68df48527185c14945038112140a450c7731619156e2ad88a09467512451941bd994e06f2029c5af00a519862e186608297008c0a54d7f8d3a1fea2a8c3870aa1339e3be8ce68edf1e7c3b745158a2a2d325c2c093018527f603990111d2a09bc7e1435f86d60d7c4fe436d86be0db45c24d7d832a0a5cad1436596460d9454f4d7b80e62a7a149c2932c2935e61958da492e3150c23d46b98d7210fc22089708d7325bc2218ad88413545c35c81210efd045608a82090f064a2a6b9c2a9132935c60e589809adf087c7494d67839655226b2cd671ac932d604a89e8947f28fc65a46538f32194a071c03501c535a67fd900905ca3fba6b3cd671e520ba480c4d6785d60bb478c4d659ff640241778f1681d703ac1694bf38a6e2fca6b0c8d921a1109e2138bac9aa335446704d5f9362062a6abcfa1003d35069e18bce9a5b4114791848b2099347e16c882c852308041484d018a4e21c24dfc2012485)))) (q (q (ReplayFast.packedGroup 6 0x24164d784d491fb49547748e809043124c41048fb846a50ca251c5af094523de302928d0055239e0318bc091ab1b3460948c99a7627c2459d2a923563232341c2350d0520c611f92588ff7420418a8eaa89ef13dca4247f58b6608fc89347b181123062306c60f0c1a3f9a3a3c8f72bb51cd64e9836f14890f1e1e3846b0bae30347dc47278f42189238fc5af0e0212b428192be832706dc3c693a7032517ce5ef96408bd717ac6c78f3e867b0cf44938c7a867b12f41bc8b9d18f507e61bc81f90e3e0cf40cfc79f0be617e40cf433d86f20cf40fc8883047e090492b433d86f21c7c3af801d239a2e7419e808727ea129c2d985fd0b961fd2390c10d28b11c7e380833d27ea1c7c4af8f0e8e3f152c0e046ff8d42354a00ec773003907e62d981f88bff1bfc530457d966a2c8c4e58b3311662cc20fccc2f06f249ac441892b067a073492b877f21ea1c342ff927f03f2172468f45038e9e1d2436f8c4c867b1e8419e803b06f2021c22885030bf633442fb806b0a960e9c1818a568a07140c49392e10e3e30bc2be471f8076021c22893950d0730a498d457d86f200ac54e8c0b28ce0de401d808708a2155e9f78fb28a9338a410d8fa48a07152425e85028a930de47d983bf24d5140e93584d5847e1352254c13d1e1d05560d98155262d021e3d18683010e12a438086a70d4233aa254c6830a921e8c3ab808701d32ddc5cd4087a63203a42be87a30a92021c254875f24f61d5c1bc871f0aae140c39085bb10591c86341854909521e8c5c487568a07152434184a90f461d5c5cd87210a924c642be80e909521e8c3ab8503195e334a390c54901d2095a254c0e90a924c642be801509c6137425491790c8e2922043c6830c7a1e8c1c780870dbe198c2719466802b003c00a93408aaf357c0c840878a921d7c341838f24f6155c043931901d218f42be870b926a1d82384c5b125191b26ad186148d5716fc2db8c328d131d7c3ae85bf0b6e463a043c0e9263215f42a48379010d140e281818a8d0b1d5c34287210e3e354a043c08703151a0e98c83f580c6114a1a0caa1130a2b9c5a58b4f06822c92074d195263215f43d1854901d21d7439090a081d315241bc8615032a246c27186830f461a248bc80e907e91a2627186830f461524344927b1a364e9c1f64689973e06da342cc5b0ead1a0e8ca8cd28527473c14981b68cf31c149f546479a0a062a317c5370a5a2b72313c58f0b161c9c96e4607a37a507c9ec412f825e220a2ecc19519a9174e0f880811635113e635844e8b9f138422745b99ada348462e45a1987e583a021c5c50085165e3ba8c588acb00ec4ab45098026003403cc06300f1141e384865f0c0913d634795f92b91135611a8241005509868bd826088fb0444086801f252211f2130c26304c244743bf446f8ae631aca3d40538e02014a164c2e705910e961d282b888c7003c00a8078815f0114057442f870e2d7a0b9c1c7012a05ca1fed0cf1b190f1e8148df307b241421b2ce1b218e0f64870435f8ee61a22106c58d26e507d60fa820c859737ec83b83d920cd0a9e3b68a2885334784303420d958e10fc56241fb8b9e476a0fac43908762b620e9c0df0149073e8d784d5299104b6441812d1106158a0dec35f155a0d9207ac0dd0149034e2b28c6d036d02a66c48f1a814f05ac76e40a5872601043d84043850a010c58b407787260a1402181fa80e316a42d1905080db1c040e04063853201dca26820d05324eb4031814500ee30843bc838d0f0e30bc3878b0a80c7018c01d80a900da029c937820d00e218140e98145026a04ec60c84df0dea2354317892b037a029491b928b12d61ddc341868501e9029e01d806d015218143868063297e366405280a703e9032e0fc9466815301dc03194bf014a029c914806300ee540406883c722fd01b614c813b053208349d6829900ee489c14c8077289a0a64038807707fa032c0e980d32ac64f7403181cf059601b469d83790152083401d842f054e0d12165c0a9296a29cc265812712c50a9e55789dd054e0f3c17982ed0d2e2a8c0af956b05962a52217c29903a6032c06980a900ee00ec49c85d08197018c14c80cb19e10ff60a28299853203421b4c97d19e90a6614c836887f72b843648a5c878f00eca3d439b8eea1df43ac436980c600eca808ace8533018c08681111209088635583c683af19e45a141c59b262caa0e0d3f528cd03b623782291061018e0318b5900c6074c8fd80ed041a0fec9d6813b09ce018c2ec8509007612540e08c2f0441070624a8a5d14c20e8c80f8f4b0c4e238a076c06303a647ec28480630bb208340e981c107f604d49d680ed09ba4f740698a79014a1d1c0e2836903ae0a620e2c03b0c0a08820e0c03b0a12018c2ec820d03a603b426e80d1026a4eb49ee80d314f202743a3839b053207040e2429983a6034c05280710531071630281c514ba29a41d183452202191c2f089928737074c06980a501a208349d681d783ae50ea076c50900c6176410684e902460e6c1fd80ed1b6a35721fdc06301a10e6e1068037275a4a4a110c15f0a0e26ec81f82211f090da601d860501a2510c165893907f60e6a165c345079e089c10c88fb1f450a6651a82cb0b422d4a0e0ca5d14d210bc52f40638076018c0b1c4e7089d018e10681c100c6032c9d68299071a) (q (ReplayFast.packedGroup 6 0x18c6b343018b5e0c02105c38d04150d263a88a0e8573106469a40ef81de0d320cec787114103fe5d380fe83371e5c2ad414986961ada07dc063003503e63919636812306745b9401b86aa2e5c76b82b91f922bdc1c4801b17261ea421086670bb617dc2f88b8b0846157c31b809113fe021c5cc84a50f260d245c887170a3e5444b0786bb17fa2dd2048cb2b1dae006c5c987a91716157c15c83551f92199c211846f084217c42fb85db172e2bdc1c48999013e23bc0b381c701222e641df91b119a205241ba8b7501f2467407d82f702eb138c5c640fb8d161f9c3f188cb0f721ba408c832119ca1b3c27193a681f316845c840919dae0ae41aa8fc900362e4c3d4866708462e2c57b8349048e2e4200dc355172e26644778ed70ace072c220809113fe226c5cc801b16be23fc5954091965626641aa8b970882578444988c123be1e6c76b82b91f92024435d87690d7e2e3c26c8b8d107a219c5cc85dd16e902462968999012a11041aa8b970f362bdc04f892302ce578444991df112a232c43e81cb1dae0ae47e4891f11de05d45cc84a515ea500c1f4812b16e6024407c862901fa03ec1ad819b171a13244c941758f361e8433185db0bee17c40a486eb02560bb4175817486ab3b5c15c91a9089e3b5c15c943916562e2c8d48355173215cc27084db06922e345c78b91060614c434b83e708ba44f46b1913686ab3b5c15c8bdd287246a43829431149905260a4814f16ea0dd437d434989ce2bdc1aa8b8b0c6e157c5cb879316561ccc47784e309ba2e345c783490a621afc771961f16e90d565cb87930e66129476b82b91f92266459587a915ea27fc29b8095038e075427186b3171a212c07e8b7502f200cc1c591bf02ca1f9c35d88cb0842176c5b386e510320d52234c37521390d2629e83732685006e39983490a2a0d7400d84691dc5145647785150e322dd41b98469003514565c98999039614ac9e44469a2c623bc15c89630627077c28a401b8e662e5c76b82b91f922cac4cc8b93094a072c00d846906ba3b8c0ac856112b6108c3768b8f0dae198c2fb85f117f9006e4cc8b9303961ccc2528b2b172e3b5c15c8fc911de26ec5c686b30a4e572444988c10daa2e4418993c90ed2006c943431386420d7477192c7237e0c4c6da46d5871a1ccc38b881b06ba3b8c17482dd0cc6056401987fb0bee17c49d886d5194d26ee4cc81cb172e3b5c15c8fc909b22e3c35f8441003604aa234c9991726072c3998b9717c22e3423488ed260111a64cc8b9303962e5c15c8ed708d2256c21186ed132713645c74963857208143b99410913707e4694443596822cf42198435188d107e050815107ce05cc3f18863110a107c3b5889a92bf2e6c3d087570d4a33aa4a8c73514d923ee6df83d51b6d22ae5cb879b172521ee5c9844b17290d0e0e683428e5b189c98745798b6623ea203c06308b100ce0198dc31eee3ca4733872d1eea15e42038f5e8e5b3ddc733872d1cce3ddc9f3841b1ee100ce019887b1ea900ce0198f771cce106cabd8f708093012403c487f80c60ae4031803113ee118c6388a8690f73ddc20c8e66880f101c396c4191ea9101e9f684071ec510863d484208c3f165436a94130bba0b6227ccc7b09a9114698d802a862f444472383cd225104a6094831688233fc480c82e11ff510266b482dd05d61fea1e7c61f265d0e9e505962f1295064e3b9877b0f06064a1b4c08107160e341c7958d1d020da41428cd91996335c32582c117010da61c6838f2b1a020412582c1182e344468785a30c960b42125c38b071e2bca001c8a7115620143e1824b0006019a1b3d47704c90d6e1c98041001222ac1e985c1045252b4052434596760de44f840e38716069c0d9815901c5081e1038d5a85e700d4a8c84bb0b6e161401693ea85271ea4969419986da2cec3998ea906ce2c8a0c4c08305250336289851f152500b60ac838b09ce137c272802d021a0444625911d019a061c1b48a5308f249dc2a6879f270e257c23e804d1f5e2e8a066c4e700c600b408681590716312c0888451223a139401b813d027607340c4916b06ee06647d7805124520214066419983321e94015896b0d3d066622895a3081106260e68373247d00b601684e7089d00b627284df09ce07340c4847918120da40cc834503120e9c0dc84df09ca11e44be84e700c626ac0ac838b066a073436d84f906b61ecc43f82750f1a495c9d680af170e00b41798962874f137c2728479071607342338c9107d6163c1d38c8e8313139c1a284e502b207341e78563114604740c4837718121534397927710aa10442cc858f07e200340f743cf82b207340c5834512a20ddc0dc84e709ca0e2c2a6872f24ee021458483f104ea1634a899256868b0734a4c4199839a526427292e10716137c37a87010e1a139c19a80630db626ac01681950eee21ec3968624805b3c7c8009043203e16b424982ed005a47dc0cc8ff508f240ea179c4e700c62f7c26f838b296a05145518345079e06546bd82df05da2bbc17983470f19258e0ca8ca1020a1bd44b14985a21644642458f5292d74dac95549638f4a315a4afc7a5071631dc3a486a10d4e1bc45644951839a4ada053c0a71ea524e64809240926b14c49c849218eaa304a48dd20f0b6630bc47b44c381ee130a186c773061a2b2a462d3291189) (ReplayFast.packedGroup 6 0x353403bc0410bae43ba023cedd019e011cab781e90aba3f845b7902700e603aa023cedd00523084067911504ce09fc8138fe116de03ac01895150e5a2abc2c78fa5026604fc87780ef0b8608740bd80770086011c06c922f010a007a075c1db005244547148229016a026c3e3918b27523e9434391e5221632cc0e990ee819f30bc11f8831241e466c005800f0042099c07a80cf1c523b740759151204e3f845b780b501361f1c8c5810120de32b47d285c509ed040611f920f019e040c88c8edd2336099c6178e2901d6409c05a8831004203d48a88b6f01361f2c3ee816901ba0b9c0804103847e483c0678edd2336099c6178e290b6603ac81380b51062008407a915116de026c3e587dd1fc205a4007800b0e061adc83780dd0206302c35841038e06308471482670ea21d2c692810300c211fc98d863d190103ae11f920f019e3b746108c2f1c5205a407a8831001e466c06b85b3218a03ac0c8816f0e06058481380b5061a41bc17189d1128e152401d927e82df444486291190ebe361439d89f882c308fc140919a81d7033c11f920f218a3084617816901ea20c4007919b0b6603ac2c1816f20de0b8c01d87031dba38a481380b5128e07e490440eb819e08fc90790c51dba30bc714816901ea466c13388310042002c06b91191b0a409c05a855f1f4a07f415b82fb20de1f842d48825130a1f3413d809a819f30bc0b08dad0376033c1a687032415033e617823f02c236b40dd91511be230c40b480f51062003c006800b1c9e124c90187cf1c8e033c1738dff195a3424a1380eb10320fc401d83aa81d708fc8cd89e9030a0dcc546830b01d5033e8a88c2f1be203d4418800d047e0c5c684942715ce279c2a08185280a033c5a241bb985e05846f8823f02d203d406b8e190376393c6ca8493062e27c4649892b28ca46845a2431782d203d44188021001630bc0fe82b705f616a46ff41bb847e466c0b08c2f02d203d42d981ba861b160c6c1936103220c5a0ddc703037638646d6830d095a0d3620b8e46862f09341a7842d11c50c3638193eb19be37fc0fc82e313e506ee23f84890d6a19ec72141619062003c11f919b0b661c3418b9449061a05842c18d8326c21adc2cb85dd0c090586418800b001e08fc18b8cad037645440b0834d1d3505860b48c2f047e16cc90788310016008438687f5037645441e284930b5a0c5c007830d195a512400683c91f0e40bc7e381d900fa05842e885250c2a037c302865f16ba4b2482343c9a2a20d320ddc7f51062002c007823f062e32b43dd8169241e0f248718ecd0b42405c7cc90cd092602d410d81ba879308fc8cd82811062002c0078317195a483c1e484c126b10f26617823f1062466c07a81690fea002c0078317195a0a0406b82ef07921034283855f098241022afc0b50436140a283c4c11f61140e4e88c9312a90f2673a8ee51d36086c1e68a46862f1c3411f85b3251a1c3411f85b3233e2d0a0b7c5b3047e1c0c28140f581ea05a606b855e81eb08fc8cd88310042003c90785b3185e1fd4386816902de45441e2920b0d6e4a349078c2f01ea36b474d8edd1d0e39d4772821b0b8a0f3472240f582da391c89483171fd23ed4825907d03b601f410d80b501e90f167278f09226217547f69053016a01049468fbb04363c4c2e2416f8e1a08fc8cf85b3251a05a4418800f06662d0c1c6816e82d31c3411f85b3251a05a411f919b079209fc36a84c10e1a20c4007823f233618146058b4927de0f141268d1e89831c34418800f047e16cc30285070cba302c2ad919f0b920ccc4168a7f069e21b21e4c1690d161c343fa823f10620084007920f01ae30bc1e4902719f220ec74d8fc71f0e184481785ad104205b40ed807d02c2211c825840d01be1ebc820904723721814283865d093a130430043c982d20d3611f919b05021c34418800f0b6618148cf91f1078a0d345a143c58b6620c411f870d0c0a302c996919f0fea483c617833301f629fc32f956107ae0f120b4c70d0fea20c4007800b047e483c6178c311c5236b43678e3302d605b40b491511be219646ff8cad069a18142ad91f10bbe03ec32f83c91c79196661785b31be2391c8a887f51c6608fc9078e2918621c3417388451c7a15cc3028507251a156c8f8865d1a1217242ef8ae9189e1c445218aea8a074b1432c8d4f0a051b5680b816b1d351b3e95a8e188d6f360c1ba936082df05bc2c190e302d63c222c1c30d0cfa4d843a78749036e47f469240619f4a152401f828500c21ef4402918b0492160ca634617814a43ba27bc7f521dd05861c88041079a058213dcb6f00fe13dc87c427184e209ec74445f78aca25822e2c0410b8a086ca63416f8bee05bc0b58f008bef3b340b690dc8be31304265946121dd16a633892d08b4316a42d690c48ac32c1c53682a513510f6e4db87eb136e0f6c47d455f935e3d4c0a28dc10fea3d741e6870d0b6608fc302928d1e2200ec11f8f270436256405a8e648ab708fc3db451f935e3d02261c80d04f904b6495812c85eb245423582ef18c90bc617a84c305e1146e2e691a28a2b018c59c84e70c99138604283f0877f46440fb43898eaa2c7a1adc33d243d06763c1819c837f018c45d4189837e06221aac5a72a5503e63d180f8861b1e0c186411d823a1c82026c04d0a350d363c086168697))) (q (ReplayFast.packedGroup 6 0xdf41bd82d92a2e1d5400a42dd870600b41be425d808e097469c42db808e4594366866f068e0df41bd8737189e00560e680148593018c3128fab2b450b0e235873912290ade27389908567011c3bb42a78ef62dc213dc3bb0bc21114153424b801a092a13ac23103c2077c07a4271808e09d2137c047039a3052135c4211a51092e00c8bd8849309fc16341dd937e4a5a0ddd425008e1e846588662835f06ec25981bb042e489c0dd813b03ba09240dd8031042e06bc0f6858f01de011c03181410ce9092610b944d037506be10e82170376018c51290091ffa3c5c7f781af178235fa111c063168908760dd8145037612cc10e82231652087410c8fa3083239ca111d0b504323eda10ec1bb0446087411381451cd9088e10e822703ba3e5411184191f1d088e25981ba83bb05140ddc1bb03ba088c20c83fc844706ec10b82230452086c9078fa2844706ec10b8223043a483c6e44223842e483c71341dd83ba06ec111821d1b2d088e6d581dda43606ee0ee8e9903ba06ec10b920f19d2485a0eec1bb042e483c90b82231f0e106451041d98cf612820ddcd9b042e37c490784191bc90346118862703d901ee80f813d29aa423c03d827f1daa42fc0dd8e2101a202d40ec906705ba26020ecd2d729aa00d42db867d2a2e03848b7407ba5ae085c7ee807b1daa440c0ec8e2123d602d458c826b1f3e0a0ca5e9101117a439c95681dd05e605320eec0470b6e12d40c9932e83b309042919101056a3e7a03dcfdd211e4b5c10b8ed52206193c9c082411f3e388401f828500f60bec17e916f20cd074e0318e8081c349f410280e08377407c96b8241047a4e64327908f03764d7c83341bb8a464b5c11e94d5006a16dc33e951701c245ba0d6c907117505860b0851e830b018c4fb415d8b3e0994394815c82df3a0434b84e51ead05a662f84db08ad05867a284191cad052e01588ba827f123401941339d0a0d52084cd811655040e1388fed04de3c22080c06f028d03d61268c5281d7051440540e184aa094c45740df849a0d4c0d988c481b3410c2b984ea814f400415d8b0c800f40ec0038487208502962048410810340fc80090430b023c7a03fc63d08a9011e4d78d7118420e3c1c5807f008d01863608bc4808f018c03080a5071e0e34ac680470bb60204559807705fa167467780de814b011c2ed8cbc80c3011c610838f028a018460783d901f501860a2878b0ef2011c2ed866301020a142e18c210b4e0e441c5838d071e06b4740824b2b1a0b040308c031862305c68391c680c31e2c3bc80470bb6198c6108081106e0f6405a8c3906d1011e030804718420e2c1c78d2f0b71018661089192902018c053401f80de01d400f40479ae20184a418c21072202043c58779071a018c02380a5014e09fc06f8c3919de10645658c2f192e36446188cd901b20bb4249807d0a19037e62483151a21029e04081f1071e1d1c26a95a2808f011c55940a581020e341c7821905fa563426a8a508137018c5544047847e011a030d48300c235c203dc3bf25f501860318c8518420e44040838d071e16cc06b937323e630bc13f84d52b1a3a0404d806100f60bf46658c17050a02d44bb407b810233fc666807b1835026e0408d59189101fea3985b880f70b0c0a5407780c623f2030c0811a463442023c38d15a900a63a4874f09dd0096170945a804705140238e291dba409c05a8edd004643140b580f71c52009406791150452159428182ef05c63614af6906f274a1c1433c8465124e19fa012c0611fc200a411e8047019e08c47d2902700e6085c011802480cb12b433c402581ee43140538edd1c52009488a85c3007e076403287c723164f8c17d885521f20e5403f87ad01ba037c67d906e80cb026c03f885521f10186014823d1c52011c01280cf222a08c47d2803f204e085c4e193a8805308f47149027016a3b72011c047004609fc76e802902ce05b4888862b00464be47148edd204e02d4039827f0052059c88c806312ca0b9ca6c906e8047008c0a28e288047008c039902680473b7401180591fc2076c5b7802902ce033c88a80611f4a08c48138229016a0194959897f061232cc877906f014a03740708f53221600d48c24065819e44540308fa5204e08a41188edd016a008c02c8b6f00520a0c03d80eb00ca3e4c6594065a04e02d4011807700c903ae3e0881d056501ee88a90270452159402c8fe103b64c443b085f70c9e01ec7a98035223a03642eb80f480f7255407e8c3b12b9018676e8b6f204e07c401180591fc202d40304029805208f471482311f4a409c067911500f644646958edd01d62154078407b9dba30840148063204e01cc11e8e2904623e9410b80cf222a02d4075827f032a25944f188f3020201ec03f91cf21f209d491e897306ee1a444ba41018046170c01f81d901361f1c8c587ad2a6e4f8c06c828305f60b0c16d906e81d7008c05a80731fc22dbc9d487c9013500a60148047827a3d4a014c145008e41bc06e8edd0052033c88a8e2901d609fc0f481e70b1a163caf6800d001e098c1738335059220943ef8853234e0424885847f0be24942075ce29008e41bc06e81dd1dba00a406791151fc22dbc8138073045202d404d87c723164ea47d280eb050625fc07accb30c2d03ae88a90271fc2462c9d48fa5100a01cc01482490b0e) (q (ReplayFast.packedGroup 6 0x11c40e6818b01b60b24323806309c613742bd80b309ce021c93693ad09aa018c3598ba706b240d20e7c6d1165d036e00d8573031e24f2059c3bf08a618f406d401b831e0a4c00d84e3275a0cdc835808709ce1acc0a2818f09ba02cc0e791e3069a15fc9ac8cdb167e1b848b985810b320e8c5fb8bf108ea11747a641cf8036138c9d68cd28167006c27193ad066e41ac0a280b3039e063c27380870d6615fc9ac8581167e11f421d8aa2866f006c27193ad026a02cc2738d430c0a135466d8cd280370b2405984e70036350c27192e107da334a164c18f0525006e0c7801b052714f4958401b839e138c12c801a81ff53d41d4401b935e03fc03184e70036457404384e3167e15bc27384e3096503fe07f8c010ba103fe26e84e301fe11dc23a800f003216641d483f30bd903fe05981cf031e139c271808701fe096663d8c9481ff2cfc8298c7b075a4a7a059c0b30cc9036e23695dd08ed02ce06d87a91c764d740e7818f09ba139c271808700c64f9c14982c9181611d412c8337236e0d641d280b301fd0cde3d491b70035096634983ad1719036e3d48e3b09ce138c03193ad01b60964149c48f0cce0c0c2f64259a75a38ec0f5919f07e6334a06dc14509c604d49ae850f0f5238ec26e806305263454334825917d207ac53a80af035e1dfc06d8a5a84b31ea471d8337071219a414984e3275a139c63c41cf810e073c26e81cd0a7a15d400283c105e6056490041cf831e07340c581cf0af61374043815902b60eac271800b075209620e7c1cf0299096647c80f0831f063c0bf84d301e2478c0c7c4d306a6063c29e857304b248a404283f884b3004ca1d418f839a137427785930b1a04440868353223a018c269813d027604c427184f308a615ec015863900a2013415d82592452063c9fd83cf19e60c32279c4d3029913be1a984e109a603c2275c7a90cc5135603a806f04dd134e0898036898313045974005800a0f0a260cbb317522eac5bc87f916c512ce04386b28943018c48e449180c60d642fd8f56891f3f243334489800a491a243c5db035d12160db87230711120e3ca932288fb2d3c5f68bea87771a4485b40cb81961e841dd41939a5a064c7908483006511ee0ca87612b45119e0a7833e88a3278c0e38966832734b424284912091011e0238192885b011c3d8441d808e1eca208c0470d551026023871e825b011c0964053808e014a110c04704410ff6023847c81a7011c0694183808e060a1e4c04716cd0f160238c7c877f011c64343bb808e32021a4c0470691096602382588757011c4964301808e0c021cbc0470c010e560238bfa8723011c60e438f808e1bca1c6c04716b90e2e02384fc8713011c61e4381808e1aba1b4c047189d0d560238d1286a7011c625434d808e30621a3c04718e90c9e0238cfc80a3011c0284005808e001218ec0470f190c5e0238742862b011c233430d808e1cda185c0470dbd0bce02386c28577011c34f423b808e177a017c047005d070e02381c2836f011c0db417b808e05ea0e4c059133232bc231813b03921c1c37a870109be139427392c1133e26744d1823b134211dc22e899b076213cc7ac423b933a176c4cc823b134a0e5c222879d24a20ecc2878569112a2164ae0423b808e17d42f79263036e19740f941c9826a255c2ed8059134e1814605919f05761a2c1a8823b0b9617244c583270dd2234444c888110860bcc18581c913450c2e02385af215e1ea439185de8393011c2ed89990f3610e40e4841d2b82252c4d4899d06924072179c13508c601644cc899b05e64cdc23d84d3133d0aee4fb8c0b134e04ec2318caf12ae05142ed805905e6267415d8d27064e1a344c542bb80b2176c4d382f3133a27dc09d8caf12ae051426e898d1356262c193844f05750bce4cd899909c613644d189ab133e1e6c35f8380847705142d7925d063907ce01d81f32c7610f42158b8a83e7199481085fb09ce0c2c179950f0476137c7d781f314a22d945768b5f16c20a941d8902a83e707cc57b8afd16021d9c57c41f3861a07cc52f8a670ece29720f9c2a503e50c365318a6f03e707cc7c2430b807619943d286670c6240844cc89771336028c179823b09be3ebc4cf935513150bce33285fb20421c3416dd259241e002c22842c998164afa09fc48f027d097607e8695006508ae1b081608417011c3d9826480e30034a9a401580e20b240318faf002a0cbc36682db09be4aa42738c130db6082c22b8bdf208240ac81f85a30a4640fc10b8deb243e47ac478420b9f5e005419786cd05b6304c35391650cfa137c954820b0b7501c600a832f05b61e7c5454015802a45940388d83001e48d200ac01500e206648b291d109be3ebc19786cd0db60b6c503825d05923fec80a90192026378c95485a504561414806816111e2545c010858f03dd01c6038825d830a3eba038c25d002a00b41b88faf22ca0cbc36686db05b6281c16484df09ca405c7fd90152032378c23c92a900e208ac809900d0a0a23c40b080210b090b6e16d8fae84bb459416685b727bd005612e802d07060cbc7d782db002a235216dc235233509760909165065e0bcc3b8877d04ba0b6a179c1211f5e0cbc366806306fa0dec0e689f724ae4a6c3cf8eec802b459433e801509ca459426f84790dfa300427386cd005a0e2448480f0802b) (ReplayFast.packedGroup 6 0x18ca6a85b706b632ec165818b06ee1d44198912d046206cc0ab9351014e257c36440a7a74e10440ca86148103073420e826080ff00a400385430a961d543a794d518f64e5c441892b02ae135499387050b7a4e9c18583f3032a1492014c02906f2001c03f92d7289a4c9a03fc02903be0cf41bc800700fe1e7c3a780d922d645ec26a862101924c9a03fc02903be073419e8379000e474c03f8523264e044c08680e10502521414880f10e9205fc19380a722ca4e9a03fc02903f2077c0e68379048601bc09d8d3a8053001c254854b0b7a00a411880810952001c3a7833d00c6021c350830b0176092c584807e8053001c2db84a90e921d3c2a5808103f20de403191f328960034140892b0052042c35a93eb274e0c2c4be81d680531d3c2ca802919d606b2085c38f0edd036651880f081030cf41bc800700c6021c0e6808101b2042c44781910502220c95b94850e9e4e9c208820b00ff01fc1fc40d98102001c08980c9a74e029e088810d02260de4003828125ae03844be80a7245245ec13280ad0306165c0ee40a781b20a02040c0070d4207e43cf86a719d6058c19e85d0800f06ac08e812d00c60d9c0408187000e049cad1400786ce020425c800706ce02040c380c9031e0292003c3670102061c08e812d00c6021c0539373024e1634326818f12fa097c22c8006831f4dcc2c7858d031e545a053c3670102150c253858f26e5020604083670a96018c08e839b2b46032463d808724762f7c053904305da3c7a040c36707820ddc1ae8063023a0e6cad1854b0a86032404383410102152c031923b25c21742040c753010224847ef86c708ea31ec1d640818c9a02021e0c39b00c6021c064811d2b463594326801d078216cc609808188b202021e0c0c92a264c9a1cdc12d06ce152c031808709f257921b3c063023a0d9cad1808708aa2f7c820903d08363a521b3c12d0a020c0e52682ac823b04b4064811d0ebe0b2c0be810d022244741a942cb839a062c23881b309aa49b2139c79f0d09049e5c48fb2823b0474043844e823b152c2a1915d18f60fe2064c0c90f420d6c096823f06ae198c1bc8195149a150c18185248193018c0438459025a08fc11e813d00c6021c4d78bdf0192410c78f901f101641042498415207a152c5c640c9823a26bc0968231047e08f4139813d00c6021c1e0888b07b603241bc8b9d0fca13a4177832b1d0209d409340c9935e065406495a2823b021c0318bdf135e04b4118823f047a04f40b383670782325444583db023a35ec17382ca823b04b4139813d00c6021c1bc81df173a0e6c49784e91d02132c08e81dc878326bc03180fb19420efe1258ca486cf202c3da40c981920a5a139c3310259085630e8a9f002a0852096c12d0356530210acdb3145d04b60d5919b025907a69468b42825b04b41b3821503560ddc3b987750f3e1d4c03981e703d20034007858d0b1e098c16c880704e622a42c08ab9105a073438585ba86cf085409681ab06ce1d34039921f0c290d9e0d5821500e61d5c2a18366842701441094367a43e079c0f4800d0b1a0fcc292426f81d20aca10ac1ab042a018c312872723361b4a10ac12d06ee06ac10a826f06ce0efc516801514560b0446143bf83d2162c0f3800b233606bc00a821286cf04b41bb91d106ce09bc0d584e5156909be0d5806312ce0efc0d5808704de2aea1dfc1ab08fe0d9c90f81e703d22494007858f12e10d9e11b83ac84df06ac30e8215025a0ddc55a8abf145e152c137833306ce0c2426c81af156e176cb138ab086cf06ac10a854b025a0ddc30e826f066649ec090831f233616ec6158aff147109be30c921f097d08560d58a9e825b07341cd812d12561d8444181ab256e1074131858d03d104b60d5812d04d2466c2dd81af145d04b60e6812c83570de40fc8357067a018c0438281019311646474083824209ba026c54709022ed2023c4b50b6e011c07092d729aa06e401a84bd027a0c6c09d804d2392045c00c82810106090c015806c810706cc147821506ce494c9b5404d8276018c25a85b701c204f496b94d5006a0434064911d037206ac14080831fae082c0269371274e0acc12143ab80c625ba1d4c3a917c6284c29a8bd48753279452a8bda865b16bc185859e81c7006c8e440e1aa3219f48b785b725ae535401a907f01c64fac19680e128290e262d7865f038608ec30142c9935e0b2462a8389059231cc20a8c68871311bc63082c9859235dc20c8d45083602fc6ba42c9859210644d7844f0592106c2b98d4a866f172c8f381cd02f50b2616489af1aa90b2603184172862361a149ca67054a2c0210ec5a3043a51c213bc0850859082638c8b7c8327158c1ca40cb81961aca0c7c111021a25f49c382090106098206dc2d3289e0b5206cc01307f902ce8b683528037018c00d845301660734271818f0ae615ec16490910c8e03c2059c01b0ae60b240c781cd00c6114c27184dd0af602cc27380870316056406d8321028a1acc06c8d7909822e9c0c992e104d50366043818f0036073403184e309ce1acc26e857b059202cc06c89af174d036627180db028a063c00d8573039a0b24323806306b22e3403181cd09c6137400d857b059202cc2b9842309ce021c14980d900be298206cc6b3137a270413b80d8852737a46f684051b35036e0c7801b0ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x4b498341038e660004016819901061b6c086811103ba50e407bc7330226073c293879700c62cdc28a8569112e22e44c0866b15c9020e00d8b348007001c59d40018036001c2798131055e133400081f1094e044c0318b3f17322e3407d8b930a4e266457b8d0b039622441cc88110ed62332000c007000213cc25381130d6604c41578b3f082d000625380071732018c26684f5040a48a40888083010a04ec1fe81ff03e213cc2538113000e1acc07b801b0002000c0da810303b6106419a8d0117610cd60e589a683b745cc5d841038226076c8b9810283b708149148111010602148ca856e8007006c2538b928003006c5c981130d66015c10b80f70036018c0da8003133a45cc1ff8ee71e0e36bc744943d072617042d1800103b6269c4bb8c350f7e1b74325858914f9000e35980f703960ffc57d80031762040e3488b2e800718347738f071b5e168c29580411d123c0c57881870c263b3c08181cf066a000a1ffd1730a4e3bbc1ff887089eb129c67244f38276015c68644cd8276015c12144a78276044c02b824318f6175c64a84898036113a20bc0fb20110abe30486f6836303ec1474057855e015c0e68063021a04442448905223a06c400381131ed6090403683d11d02319c7ab80fb0d2e063a157c05706a506c6482817f8036101a0aac01b00c6129a02bc00700ae006c4828063036606c426a817d0226056c0888f6b02fe05541578459016d05568b490c080af04ec08881552522056c0ac817d02fe06cc48281131ed6043400d806d0276018c0e780570c9a144459d857d1302137c8b98e4880af073c0a4813d039e01b4098813b00c615e42d98db500ae0cb416984df014a52ec62f8c67099a36f21b0c0632b45047e1b08416822b002c08a4101823e04020abc42b02ad05560d8815489df0c042f543818d520e02103c32b040d107e2c5861e82af148420f415582ae0552021c07300850e5653789788373138c27386b2835306a40dc839489db1e842ab86670d4a1642269c52b1fd51306031934c86d70dac98644bf89c64eb225cc37d000e0dea241c623090512ce5768ae5064a2c12187cc950ae634da147c45907a105ee187828f02f512a63868902894f11640a644a394f60d4a247c053049a03ea155c67b0555084631e863b04222c22240ccdd213111f655e84798076259a23ac063196d11c6031805308e20cc465b44719af611d4238843488eb018c236807312ce072c55e844b00a60cac47f8aa688e3018c029832b00e611542368321000e114465086b90ae222544658aa7157a178477d446d80e62aea12fc79f2552097c2e98fde88ab1e6455e4421920a108221ac073158110b63c984ed0e81105e0a793cc882b2a945684405a1be436c20d8eca87e7014c1e843dd8b5e0cb2027c49d099652ec27d9453009e0d4a1ebc02b161d0f464d785d0879f16cc2e5832c8783025404b89e286970d2c4948a0887371acc8b9803286030bac17480328197173418080ca8723164c2c6832c831f063c89140d381a61cbc186438f85660e2611d832c87031e7c8924261971610ac4cc40cd819a09845484377a90e2a4c2988a8286a3018c4b2432d8c0624142fe42a789ca137c92842279cba3d2c20c8f66824f089c09380bf1e69049e0938f3c844f395479d841b1e7908561259426840f162c2c9820683f3128c482835082e33304019412788323952029c06303f2049c02986252bb606548cf81710e1216c48ac8d3d0c0505c60ca95db0c4a0ddc029872703f2049c8cf822702e20852113c32d071217343929158842b113c1bb41718ae603e40b841f980a61c9c3698624824f014c3938625032a09bc33140538c4a014c3d295db032a049c33187a50bea17bc1598a23054e186c0fc4127802a014e1bb84230c4a576c039812708fe2afc5608a2f0d1e085455d87a90036424447789e3074614cc65485e72226014c76d421580e62b040938073157e259c0e595c9112a216451783770846085411382252b8223ba10ac07312ce072c51784f50bce23ba093cb0d00e62afc09388ef00e6259c00d8abb039628bc1bb84230429049e0398b0d024e0ddc211807308a22afc5178b0d11de08562f38215092e53421bbc62506ee34cc3d480731a8e23ba1bbc625032a0e04499838106420ddc2ed862500e634cc39387a9157e2b044b38abb0396125c27a8ab709b22c321c0c6252bb640841bb8d6b0b66481447b43778cca18921b3c4452b6d083e10781ae831f063c1eb8d1686b716dc1c043418e921d3c0db433d920a1992149c29313450c9e23c898d23790b2696a85af14310a4613f829484c70ec442b83dc84c314ac547425f8ef61b2c11041f98cda098a0ebc251115d06b616087fa835700a4232418fa20a43c41e88e2a817b340c05e8bf2831b080437b412d984a10d2093c4e31575047650f8a6a821729144e9836114b103867a78f530836396203fc39101e100a633e807f06ea0b6400c8755233a00a41f780f080ff038403f80150b6e19f435a84e3089d03860148755029901fe33e89b10eaa0b5c00c91bd18de00a633e802905b2003c51d40298cfa01fc00783750b6a001c014918326b501fe1ba867d05ae005433e85b5005312c435a400780fe00a49d2800681b3499c932818d09a9032616487ee814f1d443a581b680ff01fc0e68029000e) (q (ReplayFast.packedGroup 6 0x3dc1ae8001039a020c0c592b102b22efc5bf91c5279e0afc5b491ab09d1020e00d8bc9014a221446b8b3502062eb407b835d00c6268c287829f01062f2c91c871916fe0dcc0598aba8107006c0818bad166a1a5407b8379046e020c2119358814b006c052801b166a040c5d68697020e143c086802d16fe04445df80db81b6006c0168b7f166a01440818bad02262da464e82c1172633041d18ea0822700040e6811281b7006c0168b3500a200040e6803301b60b7c3fd813102273ebc0c28da48223236c26f8bb681b70004019801b005a2dfc59a805102062eb40888b6905821fec8de80db10e904460168001039a04846d28d3f1292474441a410d8036040c5d68b3501ee0d7403189a3179202cc55d837316fe221c5b48051039a00046d2801b020606146da40b3812e18b40599596820f006c0818bad166a1a5c3998051000207340c592b1059605645df814914ce2dfc46d8bb709be2f2435983292165014600d8103175a03dc1ae8001039a2cd40038bcb0d2e01440c592b102b22efc0a4820916fe0444086832f1792041c470885d09e2116c63d83b2821b043459a411197960c84359832f02222da2028c01b000e040c07b81cd03020144359936b214e0cbc1988a67042606ba088c113177d014600d8103175a2cd40038bcb0d2e03dc03189a300a20cc41958bc916d2221c5bf8373157601cc0ad405180362cd40818bad000e2f2c34b80f70302143c190835d039a299c0888143065e04845e4815302fa01445bf8719020e237446586e90bce2e4a028c05106e60fac20e817b291905f65e48b350d2e0c841ae882d0d76166c216862d0e322aec1b98b7e82a7006c0818bad166a001c5e5869701ee018c4d1815306e62aec029815b812e3a720a9c11102860afc003801b065e2f2407b81810a1e040c5d68b3517961a5c190835d039a2dfc38c810711ba20ac17841438036040c5d68b35000e2f2c34b8b69066600b45bf82c10ff604c616982d5003216641f880688223006c00381030a9904365b488130359040e003801b0cb62efc088832101ee0d7403189a3000207345e5871717262cd40868b69065e0cac5e48a6700be179c098837302062dfa098ca67166a2f2c1ae837d00a60564117818b1002143cb0d410d803603dc0888b351796196c5df871706420d7400081cd021a2dfc01681591792050c0c586c10a1e10b2086c01b110e0432081c9e10205044e26f87f9176d044608884ad022200040e6801b03160b2c93684e5096230bc5338bc91726179c5b641118002073400d8b350222062c165926d09ca299c5e48b930652179c08980070285044e61790b68223006c26c8bb701ee0d74287854b0a822f2c5df871702220dcc5bf815309ca006c5e58b3500022f240a192390d7e00cc46e88d7119620e419f82df2ab9044600d8bcb166a03dc1ae806313462aec1be80970c5a00b45e480b3247103de00d8b35000e03dc000939702b6064428781cd21ea4adc00d8bad17961a5c2078bbf16fe000408884df084e2edc23b916508ba360c86c4111975a2f2c34b871d17921acc91c88e110ba13c422d8c7b24e503de07b8001039a4adc0c8801b0a96103c27284ad0956050c863841921c5040e5e5871d1792050c4dc92390bce2374465942909b22eda07bc01b020603dc086c4e51791040e0009397039a006c5d68237175a056c87a92b7000e2f2c20786971d8e501c76740f78036073400092b703222cd436d854b0286103c9048ece8107006c03189a30db60d7404180a5800e2f2a041c083012e18b439983830036190405287450167130c46f40a58e660e0c00d837d00e6143c4f081e509b2507c5db845b0d7e0294407827c814b22043eb84c70342065c06240838e662a7c55d869100360f041c18fcd1d9d015e59c965517a100be74083d0800b44ec941856c800722ec1e84001800a000c000810d022207340f6858d00ae04c40174057800204440f6858d241e03c427080b2805f061c0c18281223a082a002c13d000a000c1b98159021a04440e6911d059e23ac45187290ca1001600183730502044c01680070d66000c0ac8001021a006c0e6806304a648a4017805100ae250400288bb0103483c0154057a4d606ba002d0091b6a1fc2001d4c1000304f4000808300ae006c03180032bca000426f817d039a018c08980050276015c00d845704b2006c03181b080070294000813b00c6015c0038003005a044c00d8081254e31eca1c80f709e624540d840f78276044c368943f0d2e05fc44540a58002018c02b800700360294953943918ce0a3a052c001005a54648b2811300ae001c9b5813b039a02040be82bb04850206000802d039a04c40898007278a082c14080630002001c001802d002a0df49e594d50bb20292001c0810005020e09884df0409020608681110262040c041818d03ba0a741068080810703dc0008083005a1b6c00d8063039e14544e58b23166e1c6426941cf8206000409d8733005a015c0868113039a1e941869165039e162c2c9936b1931073e3d281cf278a076a0e7c7a5039e076e9c4870e839f1e9418e84bd061600ac398815b0575040e00084df026200b402b801b00c64a9ca8c9165039e377415740f78002137c0988083005a1b6c02b801b00c6040c953951922ca076c07b820598be0aba0edc63d039f) (ReplayFast.packedGroup 6 0x2d44d24065835a000c1e880631d020784021908f00f63d2c17782e3220a419c032814c80f7010c09e908e80870bac174910500f63d2a020c3d1008201f402191010cca193c5348229090e057c710404387a2018c020807d117606c40a28e2100fa010403181ad07a2010c5a241b1985e00ac02086828007018c001410d835a0f440af824104fe3e7c88191011daa0ad47ee407d80fa241411f908f0082018c1e88e8101bb01b488282ed05d60b847a590bf20ce039c35e814c80fb010408683d080830f4414181bb2206010411f823d04624404057864f1c423e7c2d182d0808306ec02081451c4101061e88041220219940d84041a1ce01040dd839300c606b41e8925901ae01b400580211daa3d2c88280b50086255447a821b1f3e03440fe9067037a0374412800900fa323c7ee404380da441406b8f4b1daa440c17382ef20ce42fc068827f00863f720ddc06307a2423c0e18ed50376388411280b5039e423c4aa926b1e960bb40369104839f02bc4ac41bb83860f4401881cf24b206ea0e7d08f07a208640c28f9e83870a0c8738217038608d41208f9f1c4200fca5387fd0f860f4476a91eb0589070e8738283015e44042e0821707a23b540e182331f3e529c8c588a7043a440a0e1c0af00c60f4471080b5133106f617d83090fc2419a0ddc6650c9e29a20d8c64f045229a20d6c1ad03620f4411a805283630f4402981b1035b06b488141b18482323c7108f9f07a206547ee8297050a0f440398ed500c620220d6c3d12202199408140439f3e183c03e824507a2018c05a821b00860a14873812512a50686215939a833f236407a81a2832f2bcc6b98b80831b00041654187991211bc2bf4183a296450c2458f64830309341f5417f933202544ff417d8e9e48220bdc1d1162a127a0b5cb95086e2662041c9d3054a252a036c063010605ec0b584e300d905ae380816a82f71c040bd845902d702b40b5417b83f2171c38083910b2a1024600814c82d707e42e6816a82ef05242bc415380c651920a4c15302924e54341416d8b9a2414262416b985e3004015415b96ee070a0acca7b19b60c5a0a9c1530e1a05243d086670c76156a0a9c1490f42199c31c863b02a6293461793e70055054e00883dc8293054c48281491235054e0a981490cba241419981210722241492c855b001e107a0a9c149120a02c20a4c65d04dd050e1ba9382827f000495841338002495a098c0010b09012e0258220825f04bc495877e822706f4392837082031ccc1cd407580020734080932700ea34ea088c79f033e05da087c26f0559043605780fa81df03bc6418dfc81df0f341ec907281a7116c97240bd8c661e74a0c40af80c632540c283f9029a09dca1384ff015e0d32056c0ad072224142d981e8815b2414605912d106202b42ad800f0f5208ec54b82d8816f16641668264815b1c34418800f120a02b434185b3241e035c617810d225a00ec1c88c0b0ab61ac42e485cb01a60ccc5a1886d050203bc9cb80bd1aa202dc16389b5091e260c7ff89b2817b0f445a2848f031e0b1c1778ce3017a36ea069c55b0b920e44418800d120a1a0c2d9912d0cbe0a041c48265069e20b2056c10d225a241431e870d015a197c1c888310b66156c00790ab0712172414080d3168502b6056870d0b9a156a056d1a1036644b412591b726c64fbc08694272bb202b42a9850b13923582086ca9d120a302c22782c90aad02b605680ab0366043a083c77d0ee20d6a081c64b00e62af207cc13b028205146178185006203e4081810723e2468457f827f049a01148718d3b11b1041e0c28c2f035e041c0348c2f0206041c2878303028a0614a1291bb1a3a42e48298421180a14ac15e4107a0a603ec0a28185185e040ca1291bb0cca108c68e8059006204ec01990b90282018c8ab8fbb22aa594c05f9119079644c402588e7128602cc33194370966301415e879103960a1c9928fcf06ba0c040b588c8820706140188c2f028a04ec01980f921720504031905322ae3eec08188bb01f601bc0f08e8105d2438c13f8f091fda0a140869155017e44641ea8063229a041c22c410d8a1e05b49a089e8820f00cc03184e327e2594c6138f56820704ec6178185035e414c8ab8fbb0506040c27184dd18f6317c88c9131079604cc5c695b3027e594a081c06308ae12548a640f980c6414c039915701f22af465095b30bc245346038cb681f3414c0ca8053217201cca1c942523762f9207bd3b3049e075a068c0d1001632fa070cda30816472a048c36f0121036e2778a3e819b071c04a8482816724147e481ba80d301a400380690166006c1bb40b380d2006c034865b019901a603480290df2275c29b8a8880d300a42718864805300a40598a66805300a429984e314c100a605989db09ce275453580db13ae14644ec80b313b6143c1d180f713a21a5403481450276427407c8c8901c200a416f8ea080d303dc26e87a30e46040ca498da700d20aac1cb8c0b1bba11aa081c0f709ba23e484e80f906920c3a07bcc0101f1036e05984e313b502ce29689d281231e5c04893e8814b000499340838e0207e443785c90b8e029a028c001003603dc1ae8103175a2cd4052888d108201440168b7f01062efc958854317961a5c06d4083a38a4f3c15f916516d10146052888d1082006c59a80510206))) (q (ReplayFast.packedGroup 6 0x1b477c88310042035c72e81bd05f6009c1778ec522a20f44741821b050a07dc3fe87c300ce0f343fa8ee0804f005c8968063047e0f44a3280cb044500960de801701ae39740368ef9092620c400580d103fa3a9417d867105ce311200bc027030a01b477c8027004a397475a81bd1b52005c77883d1044a039c770805528a5009e013806d1df1009e73880251cba3ad42d981bd009e0bec07a8da9004e3b842e5889d0e2a0cb207ac5b304822a6a027ce71009e30bc6d4404f837a3ad40128e5d009e3a9400b91bd1de1039e24985ad079a0ef424f404f85da560a00bceb5004a397417681bd0b5a141443486db002d009e10f83cd02f5009675a81bd074204ec6d4806d1df2009423f8429091a3bcc0278ee1297a39c46b783271d490096a5e81bd1d6a01b477c85ad027636a401380350b660e84738802b043e00fc0e28851109a1f1445a8067079a3b8444e83cf0e2a1b6c38380251d4a039c56582d317f203d40fd83f8838b04ec0de83a100da3be46d48027121e0f3477085cb079e1c1c37a83f9029a1ffc1c684a2802f0f3c00b41c3ab9a007a068c23101a106f64d78ed4836f02540d041a7835e26bc80a900d1efe402c0b0897b104d031667283210e36031457b81a5920a4ed495e40c58e3606940db809f036622ac67281210642007c5c981cb0ae2225c3ea80c7018a016409981a68367339438d803b06421ea40d981bb15ee266400d890504ce03dc04f801b0076007c332942509d6108c8dd863109a207c40629349051506ee48292bc836706dc0d9871b120a1ea495e8af6836f00ec4cc41b38642339438d801b003e03dc558809f003607540908905067a077c211942509d646ec997863103e20a2c40a87d7018e01640a384e30b0906c64d78524834f27fc01d809513310696211833c82d7241457f410f9716007c130937b25de068207dc00104ad03de0e389fe81e7007c1e8404b836e133c02540df815e007a064c4e518f5007e031801f0362014c07d863d0192032c275801f01f618f40d880530192032c1568b990cca108c5cd84a906422e4c06f82cf1dc6266425281cb172e1bb45f080f281bf007c07d80c909520c8406f40cb8952302c056855b0b6609fc28d40c9803e03240d8887f0101032600f80fb036203243d492bd09ce02c2064c01f01f618f4064810f1732007c0d880c909ca2e343d280fb0c7a032c0d28b2b01ee069c52e40f7803e06c407d80c90f4a13944b580cb098a03dc0b541a78f4a0c8c4cc8b9316be072c293866f0e22316c9e48931287d06965c68b990d2e2caa0b5c3a9171a2cac0b586971731032e31e80cb257905ae2aa90b281ef007c0d8887f0265032600f81b10e36007c0d8887f003e06c402980fb0192037c00080a5115a09fc97540df9656207c5cb40c98c7a02c4156401f803e2e5c07b8b5f1332328407d8b2b19ca03245c9887b039623fcaf08b99112a224c00380df1066477c4ff8b750676219c079cb8f09b22e32064c01f01f6328407b8ce51656266400d89ff01e6037c2528b99172a110c06484e3171a1acc29a95d681e7071c6728b5f16ea0b040a78b8b09ba02840d28b8e8193007c5cb80f716be328454380fb165606ec5cc888704ea2dd200fc0f316ea26645ca801f000e006c0288b9910f6072c38c943f09a5007e0798b75003e07c407b8b5f085e26644ff81c7029e03241608b2a8193137c5c58b8f01421b1408d80c9060d03ce543801f046a2e5407d8ca1150e2e2c319801f040203dc5af842f165600b40ef84df09ca27fc4808b8f171a03f43ed86c517321e549798b9103021614229956a803f2a1c1988a871942007c59580fb171605ac07b8b5f172a07840ef80f516ea0b04273845701e641dc325907881e703dc07d8b8b02d62a1c650801f03c2077c07a8b2b16ea139c5c982511f7e32746098b9909ca0fdc5c6401f81f6328454385f913322e54595801f006a03d45ba800113fe364c0a784e717261e745b9401f950e0cc407d8ca104a22a1c6a9824b01e62dd4126932b052a007c45640f3834e27fc59580fb194209445438b8b02d6092c07b8b5f13322e5416081b317321bfc27284df03be31ec1208b8d18be139c45680fd16ae115c60f80f31e6106ce0a781c70c6602843ca871927a215445c984dd171d069e07d8ca1150e092c0ef8c2f1a91037e3ed83750e4a069c0d980df26c6308c3ac40f7950e328407d80f706562a1a0ddc9990362001c4ff8321194203ec13a8331172e10bc0e38b75029e2d7c1608b8b037602848f780c9906603220ddc1b1000e27fc65080fb04ea0cc45cb8b75038a2d7c0a7811b171e13745ca8799000e27fc5b98b9281ef077c0f081ff01ed06c607d8905120609aa0d6cb2b16be221c5cb414b88c60a9a086c5950b9a535a06ec3ed07de16345f340b786ea1b6203ec62317a101ee22a8abe80cb46540014041935e000a017c0b718fe0b62001c041005e019400185cb225e2442032c003046a00bc1df81ac80872abc4bf814a805f000c020802f0fea423a017c0410006543c2d98321005e25fc1eb402f800603740018905005d000e33283d10c9e000c88081ad00ca010c1fc82310429010e0018041024a06b413f8043211d019602083d1155e29a41148e20808742fc0218b36805f018c017400380060f44327806300ca42fc76a810d1c42) (q (ReplayFast.packedGroup 6 0xac45dc401182da07f43d28903284a0044387832f09ce137c51e8a5f14a2290400f41f3800204e410f40118f4a198c31c8a370d46004461681f303fa240c211916509be28f452f8a5114c64ce400f41fd82da083c19781fc84df03bc1738c6483fb1e940b686630c7228dc481820f284a347453b95690d4630b20b6c1f30cba1c342fa86f5185e26bc01581ed0016003c0fe83c502da34fa013cc2f004d083e51b8903041d09ae907827f10aa292a132c3f9292e0532070c0e1081a472a130c0fd02c1096622181c4820b04140e9421b84362f1a0d3c01b01ad04c621e843b034d040e2e7810280c7018c098410580c60412021c063008505fe031817e8107018c041419780c6065a0cfc063033d095e031833484a3018c1a5412d80c604b2127c0630525092e0318450848f018c23d41c980c607220b4c06302d105be031816e848b018c2b0423d80c60e9a11dc0631a8108de03183a48467018c2f9422f80c6271a115c063139508a60318394844b018c633422180c620a210fc0630791068e03181a2843b018c612409980c6026210dc06313bd08660318358842f018c676403d80c600f2109c0631251083603193c28417018c68c420980c63d5a102c063103107ee031959883f3018c92a41f780c626020f5c063130d07a6031895683cf018c4b341e580c625ca0eec063132d076e031899483af018c4a241d180c625da0e7c0631335071603189ac836f018c4cc41b180c626720d6c0631349069e03189888343018c4d9419380c6252a0c2c063129d05ee03189cc82d7018c4c7415780c6273a0a5c063133d04d603189a28253018c4d3410f80c626a2083c0631341040e09280de8157567c58140798f4a33aa037ca0113f6007c0378a090ece137c502406f9402136c4308a048097040c065404580c630bc022806f00f202fc02a8129026a116409d8c2f008a01bc03c80bf021e04a409a801f00aa05140c280af17de052c26c84df09961eac4a1804b020e055c43a8077025206140228079017e30bc00f80af0296137c087805500de04d43d584cf296602ac1c583f882af2ebc15191708297011403c80bf185e04a400f80af00de0f0a09ac01f09ba15cc1e180ae825301e4094857307a104c65d7843b0f1d04a602a80d6821f015403c806328fe061402a8079017e043c2e880631afa51fc647410f80aa01e4031947f008a01e405f806f185e043c3a68753068e0456057801f0ba1043e03c80bf1aad04161d38f57032e03f41154079935e015403c40b397ba02ca03cc3f5029901166178185035e297401881ed0b1e51340f3806300f2011423181eb185e051409d8185020a043c16b805528ca22ec14880da821f229408a88ba820b00c40f6858f289a01e4022814100c652746178135028a04ec0c2810f020a0bec09491bb18a2064c00e8951034d043e9078063293a30bc34e4105806207b42c7920f289a04ec03187f109ca052c1d685fe81ef03dc0824109806a04c2082c9af1c1d03de6d084191c3103be077906d20c60f4c6fb409780c6019c4cc8b8b003e025c00d89ff012a06843e891df165603dc2718b8d0a6603f417b815702f22dd45c88469021103de595801b13fe2e64670853702f203f40ba40f5812a2842062c12100aa04ca04bc1cb01ee006c5c9403b807626640628097003603da04bc33d020a05ac0d686b3171a03145c584a516562e6401d8999003e14c404b8b91021e27fc670809501ea06da087c53d2099025e0b580c508461ea40dd8af7171605ec5cc803b1332007c12383e7021e27fc5888097048a4c7c55841ad89c6031601d816b13322e4c0e5817b020a12945cc8b97018a241400f8665173606b45c686b32a8e40241958b5e835b03145c9803b1332072c2528b9708461bb45c78b2b1732007c0d681c506ba33849f98e1d290a06c20e2d61d172d06b6287929911d905ee082816b094a2cac5cc8b9700762664062890516ea3b8c38c817b17262f840e58b8d0cca2e6c21192710dda27fc5c78e1d11da4a749b2417b82d62e640828b75035a3b8c062801f0656006c469416b82d6241401d801f15ee26640bd8007055a2cac4ff80f71716070c82f8b8d036e025429987d1021e477c5c8960308d22dd20e1c9051a5105ee558803b133205ac57b801f02f6021c27189ff129a03dc5c6810f0a662e4429d8e9682f705ac57b8105007626645c98559172d041648285e881eb1f4407e95c281cf006c1c140d780c60a3a067d0b9020642da065d0df1d96032c05f8404819710648614055985e0152033d5d9089e008202acd29009f12fc3d484e719a609dc1f88b090722198a010c665185e00840138017019e26bc01fc4190005009e48282da804324141f98c2f0b66241481080cb241e23da00bc1bd0742005c1e88021038500969d3841080430f440398017037a0e8407980af00c600940ca802109be041462f95a08043009407981bd0742008411e8017046602bc5f78eb507a201cc5f24025837a005c77a80f3074202bc09d8e5d004208f41198bef1ce23ad40f080250b023be40138b390bc200fc75282fd067a2c8201fc67d127e06ac35a84ed2b11009e17482df1d8a06ac7524025837a005c07983a128ea02ba010c3d100c6007c00b81bd07425734a4e80ae802f008400b823f15a900862d980172a2a36a40128e71007e) (ReplayFast.packedGroup 6 0x14c01380490406012c100825f2872007c2738407243e02ba025c05300620654a1c8073157a01ac16e804b06e2058c324404b8062014c16e8195287235ec0398abd00d600b400d836d080e1922018c073157e00c40398053009206945f281bb0f2201ac57f81950096000402a8133048622b408c81f104061d84441818d29be12e40be8aa712da096c360940103c620bc2cf88c706be1b9c24e8414809700c4029804900d62bfc1b88383003e009c02a921f188100c60398abd00f601ac0188049000e092c025407b80f600c423a8d7b000e01cc55e804900d6014c27187a304161a5400f80270bc207fc0658be5022642dc040809a80f700c423a8d7b000e01cc55e804900d6014c1bd872500f6138c3d1820b01361a5400f80270bc207fc5f290b7010313740ce407b806201cc003824b157a0124035804b88da01cc03d8475003e012c94183668097014c039801f004e17840ff8be5193d00c66bd8073157a01ac04084750062006c3fb8083019500c6040843508ea1a44035805300e611b40258001039a036490480cf008a00c2025c43500e6278c3fb824b0096213a040c0e708da10d42958073157a1e741ae804900d6014c00f802703ea07c40ff8569112a224c41988c101022aac046841509b22b5c362811b28120b84183408d86ba2b7c3a240818f3a15a444a88cb0d22178404087690119020e2f0801e81034a749b34049810201ac0ca805300e60d84a1c866508422b6c211846d0092000402a80c524ae49b4121811903e2062c2879367112a20cc0189401154d01260358361008a01cc0ca82ad243e0e0c1b880f7003e0124621408180d606540298073028204e40e6836113c60ab490f8d7b07060dc40b080fd161a13646ce801e80d7014c482819506c209e40358cf7115901ae1208052809302d40f340438746000a01ec1d3044a1a440fc40319af22f92014c44b2a4d009e0228242800b004401383330052483c002803d0446010c0d7897f0612007c0d785e70062032c02480ee8087004401381bf066604841118029284a483c002801f00860c7c4bf803101de2454024c13d05c63192021c01f005206fc0138011044600f49078005008629b43488049008a0d942d58735027a04ba024c011000a00a40df893f00870ab41ab89170b6e4faa01ec011023a04a2014c027000a004405680110c09009e014803d054a0aa45348027008a4acc0404027805200f415282a914d2009ca1280050022010c15683570c76245c0244043803e00a401e82a5055229a40139425000a00445368045241e01ac02182c280d721bc49f9568809316dc51386b4804f00a401e82a50552009c534403d807a0724907803d002216cc47b403d802204a40f48223065206bc4bf920f02be07f2014c1d1037e00a40138011000a06fc0568029805206fc2b38d28806300c40244029837e28f4008824f023a00a401e84eb1092007c108805f0bce38da01ec029002202c2014ca3d090e093c57c80a100a227a400f81c700be10c404a80c10fa62164ae084e315f50016111835d0022014c014806b000e0dcc00282a5048a076c09486910e320ca401e801f09b201442f382190dd256e440d403d8052001401e8029000a014c0358011054a04a435f8007048a0dcc0ed83290e321a441ae801b085a143c09f822e800b01ac003802906ba004400d824f036a074408e81cb048a0ca43488be115f6136411480050cb658b2035c1bf0052004403582a5010627a408e8095003e017c2f3814901be06bc4248daa810700a403582a513d200a403582a500222c14014832900d60a9412286910f26549412784dd15f2007c114805f0862179c1d883e1227501ae0e8805301a601ac1ba810e80d700440df80290252020c1ae837f03b6053c03582191cfa093c26e81cf007a007c11b8637014610942f3826280d7076c19484d909c600f4109824f00d60f7c3ad853f020d037e0a482ac81a7004409480d30f261a440148329007a44ec468888110d6073c00f8637084a1d92069c02901060ca426e80de8107020c0eb4029837e07a401489d3000e29b40088a6b0d220044535835d000e29b4029837314b21c6400d824f244608640e589b9126e031426c832114c6196ca4d8004805300a40698217049e03b400f4103829234a2076c4d914c60044535879b147a0e7452f40d389c600a60df8167002229ac02982190d2a03f406980ed06ea29640a78029043208dc24d856510ee1fb40b940ed84320044536810103aa00d410f40d3843203f40088a6b0d2a059c1ae8053049e1e6c73e8529250205440a7889514b22994439837501a6126206fd525049d01ae156806b0bb6108c24b4011802206fc06f87050e1a03240088053028a054c00f80ed09ae040c62f824d04fe09ac23582f505ca0a2407740ed803e037c0088153028a1c1438680c900a61284076800704761a5c1e3846b024a0934135836314b103b600884a1003e037c0a981450e0a1c34064813d01da274c07e83db02d23192076c01f035e03b41e380d11c0a09ba0fec889003d037e0fe801109ce137c0648c5f080e037a0fec01102a607f47d7820f04761e7c03684df09ce101c24a801f257630bc907926b0b66244c5198823227d083e03684e50022054c2508697185e137c95d801f002203241fa818e83fb00442bc416d8296)))) (q (q (ReplayFast.packedGroup 6 0xf34004865b18f6113c0014009809600040e68b3500fe01640a3812301f6001c59d80a506ba369458e8b310d8a01bc10e822b0ae2225443e811909920f4c1e683b7117e0e1c0fb805f148a016c02e890b121a2ccc2a682b708be11840cd93fd20b60d0c2568b390c1618a459b95230fe62414664808f0011023606b81f700fe087405a8407002d01fe5968b3500de087411585711122218c44a885903ee019c59b8407017a2a041f280d507f20e841f185e109be2ce203cc0df002a18f4040406f83ee1e6c3cb8b39167600562738014809b0e8c04a81bc802b01bc26f8bb7002a004419880b303f63eac0518b68802b0134021806f09ca2eb407e84df176e001c023835d00721e7c03c8cc515760054287809316d205e43f3887d266e2e8203cc04d008601bc2728bad09be2edc0038251008e00e41ba8b7f08022efc3918f97017e0e8c04a8e9080df010c023844700fe01bc1ba852d09ca2de4023835d077101be0378079088e01fc021800704a200e43cf8cc50a1e15ac44b87d509ca298455a805f170901be2238043000e0944026803900de14a42b5889323be580c05380b7006101be0088447008601340e1803100de13945d7406f808e0dd41ae879d011a01bc1c08d8b16f10236239889323be224441c879d008e0dd4008835d0072145c201930b014e02d48e282df05ce023402281df0c9638344188e4c80f3070c03c407f8086001c128804d008e0d7403f4079888e010c0038251009a011c1ae807909ca2ebc03fc52901fa15ac44991df013d01e601c807908e6224c8ef8043000e0134023835d0072143c986807f014e02dc2728ab501fa02640bc40a7808e0d742728b7901fa027e04a817880ff143c239889323be010c023835d016101be2728baa8087001c01c807f13fe064c223806f013e282c23980a713a60cc413984e5017e280c2038042814f225c45c87d5112a216402f85e50caa030c20c83e2813f01bc03f800713fe064c223825100721e7c0a4890313d2027c0e189d300be031c3ea88970ad6143c074875680df00440e18007141608f40c980111f5601ba03fc00714110136003804d13e21e7c096803904ce001c662850f04a2011c1ae8b3500e615ac44b81f70faa024c8ea8816809b013454f800700721e7c03f89f5025a029c28787570e462d5428e84e51699029e003807f13ea011c1ba8b27029e293c59581eb00be00441ae87e880ff011c595837506ba00e4399834500fe3e5c28781f7043a0ee4591407f8e462ccc28b815103ee08741c2404d953e2cac01c804d00f30cc4139404d809a070c023874d06d20acc13886cb004e4aa420380bf015d013601c8a4d038610cc06b840703a6013419892a6809b4f9c0bb8003042a44d2023c04d0662011a026c04700720442023c4e7002200e463180e901ad00e63548c7b00fe02ec3cf875d0e4a01fc05d86a70d421c14023803903da07bc03c8045015a1aa400388ad09be48ac39e81050099011e01c86a9000e045c072804706a501fe353803903da01e402280bb0d421bc405391ff0e0a0c148ed80f080731bc405d807f007200340538b0901e101fe3cf80bb001a00e4378875d0e4601fa05dc0bf0d421a9c05d91fd00da139c34c8407022902ee3a4831c815b02b418e86a90d421a9c8ff91fd175e2bec05d84e7175a0bfc0d840bb8d52001c50140798d421a9c8fe815b00f102b635480ad165d02c60a7942e815b1aa400384e7015a20fc44c872301d22ebc5d681b1127647e2056c7230e4a1c44354800716a22de45d580ad238a4f6c5b140ad823e4f3c50d40a397422f1c4308134814311fc080409b80221302046c0f91c9d020605d800480f705bc03b40198032057202ac43f09a50126024804b003e069a025c0070095014e835800307b20382025c9af009601240aa404b80960cc406480110e1a03ac025804902c5012e5a381450092122405f804b11160154909404b817e1224024804b1676014c8b9803d165e136462f80b9015d012e05f8489168e05140248001017201ac5a38145017e222c64a880b009600f413f812480d7222c1ed82ef0fc901561989209028a012400d823f017e101c4454053834e012600d80668063014c01883310096108402a804900d602040c88053120a0654156837100e601ec4f1408180d6012402a803100a6012c4828195055a0cc421080730002278c1b8807b88f218bc5ad406b806204f403d807300620c840298331009610844828195055a143c03583711582015402480f70496020405a8b4709b21054767407b80e600c419080530662012c2108905032a0ab4287806b06e22b04125807b010307941d5930106a101ee02a804900a600c40258905032a0ab41b880f70662108405a84e9003e12ac621406b839a143c02a803100a6012c482866508460654156833108420cac1908073256e06645608a9f073e587455f405580a6012c4828195055a01cc560803100a6012c482866508460cc40ca82ad00e62a7c1c1864506562afc23e8aa7199e0142025c0530062012c11c804900e611c400d89e3066211d46bd8361027a1374271801f18be082c07e869502e23192025c0730062014c238801b13c60cc423a8d7b06c20cac0ca82970536138c10580fd0d2a04f426e8101006610d40ce87a703120d043444049828a00c60358031032a) (q (ReplayFast.packedGroup 6 0x16e022807900d20134020808501be17941f1885f10b21f6445b80c30c4614dc32a801b00b5030e03c804d000601a4087820d0186106c32a40df80062e642988174809b10ec02640858ae626bc712407989ce000c03c84e301ae037c07180a300d2017c04c80c10f261a3cae0885b119e50a426e808481c710f405140e1835e01a206ad06b0ae62db2034c0e10db607a406a8a5d015e0304224806914da000c53386352bc228f444a8891007e232c41c8a2f01c6298c00389d301ce0a8444f876906421fc48d582bf01d2032c233837514b103a61ae938b0215039e00280e10d2a298407184d914c5038e06a8a5d00d229b40018a6703d23cbc52f406981c607a406a8a5d0892038436d80c1015e01a43118acc81c707a406a8a5d0892038436d80c1015e188c227914881c329ac0f48a5d002a29b407080e313a6026c002809103d1038e0f4801514da0354225802d000a296427283f714c1038653584e714cd036e0438888819b036c002409f98ca222416f80ee812b000c0dc40878a9e319203ec69100090186192806080cf0dbc98e862311c21132001c07f0005005e00f80488007138c00b84e7008a1e8c04384dd2676002429d8067167203cc1d1807d135e0f6c00180fd087a10ec04f40678f464cec29d800909ba005c022808701e60e8c033807d135e000c1ed843d01c203f404f407da5c201b403e4067874610ec2f0800319824b8407f8182802f139c3d1808701ae033421d80172676002429d81b1012a27cc50e85e101c64b84036839107f2056403340e3935e41aa066c0d704b2021c00b80f5038901f60a683f90aee01f413283150b32336a03ec26d0572000c209898480af04a404c80cd1792112c02b8a0d012a113c00b405781c62f440668bc902520264225807d0a56015c2a0844f228d015e5d88ba50132033409480e317a22f2412b9211112e22e43358b051126230403e879d0cae2b6c8768b8300ae24d2072c0fd1b3d038e0668bc9025202640028007141a0bfc2968b0501c605943ed836b157d038e04c879d02522e0c5de8d8a819b038c5c180990252006c50680cd17a214ec04a800509c62ec429980fd00123982071c1650e5e02640718bd100fa012404d80b315b64f940c090ed01ca142c30381ff042903960948a0d012a14e414f8bb122e63c22071c53b028600fc55f40738bc60eea038c375007901be2bd844e807f01cc02440258eaa1d3c237806f01c614fc8e9803f1612009201fc08b00e257644fe8281002e278c5fa8c7b007d038ea428755050200e41f693a70a9612dc25d948500de11bc3aa80e313c62b0c00b800308322fd2071c75504d1002e005816c81c3002c098403d801600f2055c00b0155037e0058b9481bb002c0cb40d98016067a06bc00b175d03560058a6881a7002c17c407b801601ea068c00b047901de0058076819f002c10d40c7801608ca062c00b27e9030600583fa817f002c11240bd8016326a05dc00b0941026e005809a8173002c32140b7801607ea059c00b03f102c600595ba815f002c30240ad80160772053c00b1605028e00581ac813f002c0c2409980162f3204bc00b178d024e005817a811f002c0b5408d8016055a044c00b13d902160058bb880ff002c1fa407980162f3a037c7550a8a14ec01c8079274e336c0374079a90a0a02037c00b290a091c0244067a6b2089c176857e80cb002c05c4023804619847cc40638016035a02ec00b0411016e0058a0b0562064a028c00b047a08240fc825d03a5013e00581d30346098411e403599ee00d40058579050232ac0a683f9095e04244e24035801615e42d98035195601b413f828d029a12bc01a81f28077465401d4049935e00ee00585d10c2a15cc06b402586160094023907e8017002c01d920f009e0fe2015c4b50e25003e21c843d0269002e01d802b01ba215400580d107d608445e98281001e0124377837f06221e84242400f8076016c005c03b17a608540058085040a1a6c1f8400b805600ec02880dd241e018c58483f10b1a166439581ed0016003c1388317026e0ccc0b282d912d20e4402e40638056022418b4051aa2a163428483f08057215401d89af008a00ac1088051297a1bbc1d7806680bb019c187809680b70844028c6630f52019a027c46f01e100ee03389af120a00ec3d48b9b09ba013c179830e806f0144504402180a227a2004c13d09ce138c0048037004206cc698402182761374004803700564aa407181d519a60c3c1c889050b9a4c6c262878507e100261fa84e301c64654273813b09ba0024031802100b62e5411084430d2a068202dc131087610f434a817a8043016c01081c10b7e4d3a02dcb95009b110c0db402191ca51440c74009802e006c0bf801700ca138c07191950276137402991cb08325144a99400596560084597800913e207dc0028b37165a10dc1fa804c8043138c595808d000b019c271802100ce01740088005003627c402d8b3b165607dc59684310a6e1ea459783a30d6645cc848911280bb139c210402180ce2cac00d89f100b62cec0fb8b2d0862008404a853700b9016e02d81f7000e27c408184e316562cbc04a843d0a66005c02ec46f1d2d016e0fb807916550026028856716562cd403f804b039a000402c8da5163a051c0918b310d8a01bc10e822b0ae2225443e81190992) (ReplayFast.packedGroup 5 0x613a800080a70a0c03d404d85060342025c28300ed00fe1da800080770a0c05f403798be0002017c283017100a6141808080430a0c02e401d850602da00cd1a30001004e14a8000801b36c444440078126023c0468887015900060038b050002000c0558b070ace001457b800d004214dc226400d800e2c140008003160e1a4405580a70f2a004c0e8400789ce0006580800106ba0744053803f0f3a001c014837906ea27a46c58af2800f07440038b07002a2bda003cb01007e0004399803b06e627a4002800716020744053844b007e0004399803b06e627a4002803707d1001e07e804a80032c04003800100160cc403a89e9001a2bec053800506de1a5c3b1400d9602001c2728000800f00345808b07000a029c3ce81d115e6001c7f289e8801b2c1c580804700162c1400e8afb007e001434a81d1014e11cc44a88cb00c22bb4006820706560a0412a81e1003200bc31f401d807e2c040238b05014e0744005801d15da12cc3608af70bc2548a00ec28104aa1c94195820702421ab400e8759063632e4189403b960e074401d80a68097139457d403b83962bcc38c964700a9004e46f88b911ba232c2f0844923010036006801304a624e2014cb0700030744582804d0076072c00080a70896012c014800b00a62bb447f8004807f00fc54c40538002073409084d51b49012e0258af6805302744568059005101360538053112a232c041804c80a7112c0e58fe2809b112c3cb87332bc2225c45c803d0e661b8c3b680ab0ca500ee0e5803b13de022422589eb0bc201f4095876d227100ee0e584411fc6224c460803b014e02cc311852f089a001201dc091000900d62e481a902190026004803b027a002c0228243089e00d201dd4bd008a00ec8ca800f803e113c00780528083028c3ce804706ba0e04b0080e503610046023835d0146041c0d8879d25020a64002400b8016004402b4037996a0742005c0af009a01a402d800500820ca400580cf012e00dc5c9844900be03840f8822d10061f5c340400b80b60134005844b01a5002e02d81cb000a01a402083290182125c02b82b10016578426c889529b6035a02bc04d00c5010602d80c1015e0134034809b1792026402b8b97088e2f0c02f844f0a2601048a484191161016e09480c1015e00140348329009a06dc02d804b018d016e03483290146013409a844504a2064c13d84971946052c26c80ba809b01a4001807900b6006c271804d00be043c0d8819309ce02bc0948005012a0ca407e8073027a0282026c4e700062e642718b8d003627fc29a801f036e01e45cb804d00ce001202dc4e700b60e8406080af01a9))) (q (ReplayFast.packedGroup 4 0x12400a8065008a003c001801b06fd005600281e1008a004400a89af046a01241e7801f003a05340c78019058e0bac1778126803300441e789af0092007c022818f065a172405880c504fe0da401e8018803b005400881e1065a02c4062801d0502033401a834f00de0e3a00ec01103c20cb42e489af0092007c1e78235018a011413f8019003a016475e94110095007611a8011018a078413f8019065a01241c88035063226bc008804b030d00564d78005008a090c024801f0bae036a008c00b002e0cc40084013883219ca008c0090022049c27284df000a00544d7806d0092011411a926d115a3ebc00e8ebd05de331c13f801300aa21d424991bd0901007601b833700aa03f4026401589be13940088027255231ec02288888023004400280c9007208d40048045115a139c26f806d0026113c01b8301049100460228005007200440528047001213940368d65009e0082008c039046a3ebc002800909ce13940368049003a5764016803b06f20dd4021801504a2015c0a78041002100b6272802109ce007402983f70066015c07e802d009900e60648005004e011400484e509be4aa4043809f007230b2006c0090019008e02280f70196192c0114059850601c2028c28300a1013e141804e807b0a0c01e40578506037202ac2830921) (q (ReplayFast.packedGroup 3 0x140098281001a08c40078c0100da077c0f080450022337c5a384650d6202f423f802b01e219dc1aa80d9011600a407b8c4300461e2400080b5000d004e007800d03b208c4600806d03be0784022801104fe06ac905803f0092007c0a6801519661cfc19c828500250056008844f000615eca20802f06a900360078c0100da00140228243002a005c00f85d70019005e00a800f00da01146008005002e21e405482e911d10056002800f180209fc008806d03c206ac02282431166027c00b400f800a011400a806500fe012400f800f135e01aa007c01500ca01140088049003200041b9805109c626bc0074019935e) (ReplayFast.packedGroup 1 0x248031001600240078c01001a00040a683f9004a2d1a000c0010006113a000c049003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39785 : (runProg 6 (evenMask 217) (s39785,get4 s39785 0) p39785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h70 h76 h82 h88 h90 h96 h100 h102 h103 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s39785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,(R Z7505 u88 88),(R u1 Z3 1)⟩,⟨Z949,(R (R (R Z5140 u32 32) u96 96) u103 103),Z949,Z949⟩,⟨(R u38 Z1931 38),Z5918,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2696 u100 100),Z6818,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3722,(R Z7632 u118 118),(R u1 Z213 1)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5292,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2141,(R Z6116 u88 88),Z2141,Z2141⟩,⟨(R u113 Z2953 113),(R Z6937 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4271 u32 32) u96 96),Z7751,(R Z480 u12 12)⟩,⟨Z1363,(R (R Z5460 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2338,Z6408,Z2338,Z2338⟩,⟨(R u108 Z3111 108),(R (R Z7032 u70 70) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z707,(R (R (R Z4815 u32 32) u90 90) u96 96),Z707,Z707⟩,⟨(R Z1551 u90 90),(R (R Z5660 u32 32) u96 96),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2509 49),Z6672,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z7310 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z35,Z3553,(R Z7525 u88 88),Z35⟩,⟨Z979,Z5186,Z979,Z979⟩,⟨Z2002,Z5990,Z2002,Z2002⟩,⟨(R u38 Z2763 38),Z6841,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3767,Z7659,(R u15 Z309 15)⟩,⟨Z1185,(R Z5333 u90 90),Z1185,Z1185⟩,⟨(R u108 Z2165 108),(R Z6240 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2992,(R Z6961 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z4516 u32 32) u96 96) u100 100),(R Z7780 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1394,(R Z5518 u90 90),Z1394,Z1394⟩,⟨(R u38 Z2357 38),Z6462,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3152 127),(R Z7089 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4854 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1712,(R (R (R Z5728 u32 32) u96 96) u103 103),Z1712,Z1712⟩,⟨Z2541,(R Z6720 u70 70),Z2541,Z2541⟩,⟨(R u127 Z3292 127),Z7356,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,(R (R Z7550 u88 88) u118 118),(R u1 Z92 1)⟩,⟨(R u82 Z1012 82),Z5218,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u38 Z2045 38),(R Z6042 u70 70),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2850 127),Z6870,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z375,Z3847,Z7693,Z375⟩,⟨Z1236,(R (R Z5372 u32 32) u96 96),Z1236,Z1236⟩,⟨Z2189,(R Z6286 u118 118),Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R Z6983 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4636 u103 103),(R Z7817 u118 118),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1471,(R (R Z5547 u90 90) u100 100),Z1471,Z1471⟩,⟨Z2381,Z6540,Z2381,Z2381⟩,⟨Z3200,Z7118,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z755 79),Z4887,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5744 u32 32) u96 96),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2597 49),(R Z6746 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,(R Z7401 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3672,Z7587,(R Z162 u12 12)⟩,⟨(R Z1072 u81 81),(R (R Z5261 u32 32) u96 96),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2096,(R Z6075 u70 70),Z2096,Z2096⟩,⟨(R Z2906 u118 118),(R Z6897 u70 70),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3878,Z7731,(R u1 Z426 1)⟩,⟨Z1292,Z5416,Z1292,Z1292⟩,⟨(R u108 Z2280 108),(R Z6352 u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3086,(R Z7002 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),Z4781,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1506,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6588,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u118 118),(R Z7150 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u82 Z903 82),Z5072,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z1843 u44 44),(R Z5784 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2664,(R Z6794 u88 88),Z2664,Z2664⟩,⟨Z3420,(R Z7451 u118 118),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R Z7511 u88 88),(R u1 Z18 1)⟩,⟨Z960,(R (R Z5144 u32 32) u96 96),Z960,Z960⟩,⟨(R u38 Z1935 38),Z5960,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2700,Z6826,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3737,Z7642,(R u65 Z238 65)⟩,⟨Z1153,Z5297,Z1153,Z1153⟩,⟨Z2145,Z6128,Z2145,Z2145⟩,⟨Z2961,(R Z6945 u70 70),Z2961,Z2961⟩⟩,⟨⟨Z484,(R (R Z4328 u32 32) u96 96),Z7756,Z484⟩,⟨Z1369,(R (R Z5465 u100 100) u103 103),Z1369,Z1369⟩,⟨Z2344,Z6416,Z2344,Z2344⟩,⟨Z3115,(R (R Z7036 u70 70) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z718 u70 70),(R Z4823 u90 90),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5699,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6696 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),(R Z7319 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R Z7530 u88 88),(R u1 Z40 1)⟩,⟨Z989,(R Z5194 u90 90),Z989,Z989⟩,⟨(R u38 Z2033 38),Z6000,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u38 Z2770 38),(R Z6846 u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,Z7670,(R u79 Z334 79)⟩,⟨Z1192,Z5348,Z1192,Z1192⟩,⟨Z2172,Z6248,Z2172,Z2172⟩,⟨Z3003,(R (R Z6969 u70 70) u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4528 u32 32) u96 96),(R Z7792 u118 118),(R u79 Z555 79)⟩,⟨Z1409,(R Z5531 u90 90),Z1409,Z1409⟩,⟨Z2361,(R Z6488 u118 118),Z2361,Z2361⟩,⟨(R u127 Z3163 127),(R Z7094 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4858 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5732 u32 32) u96 96),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2546 49),(R Z6724 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3298 127),Z7367,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R Z7556 u88 88),(R u65 Z117 65)⟩,⟨Z1046,(R (R Z5227 u90 90) u103 103),Z1046,Z1046⟩,⟨Z2049,(R Z6050 u70 70),Z2049,Z2049⟩,⟨Z2871,Z6880,Z2871,Z2871⟩⟩,⟨⟨Z379,Z3859,Z7698,Z379⟩,⟨Z1260,(R Z5380 u100 100),Z1260,Z1260⟩,⟨(R Z2214 u44 44),(R Z6296 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3049 127),(R Z6988 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z618,Z4755,(R Z7830 u118 118),Z618⟩,⟨Z1481,(R (R Z5563 u90 90) u103 103),Z1481,Z1481⟩,⟨Z2390,Z6548,Z2390,Z2390⟩,⟨Z3209,Z7128,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z762 15),Z4897,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1819,(R (R Z5748 u32 32) u96 96),Z1819,Z1819⟩,⟨(R u113 Z2622 113),Z6769,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,(R Z7410 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3684,Z7591,(R Z166 u12 12)⟩,⟨Z1078,(R (R Z5265 u32 32) u96 96),Z1078,Z1078⟩,⟨Z2115,(R Z6087 u70 70),Z2115,Z2115⟩,⟨(R Z2910 u88 88),(R (R Z6918 u70 70) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,Z7735,(R u65 Z441 65)⟩,⟨Z1300,(R Z5427 u90 90),Z1300,Z1300⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6360 u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3095 u44 44),(R Z7009 u70 70),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z682,(R Z4789 u100 100),Z682,Z682⟩,⟨Z1510,(R (R Z5604 u32 32) u96 96),Z1510,Z1510⟩,⟨(R Z2475 u44 44),Z6616,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3237 63),Z7157,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z5091 u32 32) u96 96),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u38 Z1874 38),(R Z5833 u103 103),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2668,(R Z6798 u88 88),Z2668,Z2668⟩,⟨Z3455,(R Z7484 u118 118),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3536,(R Z7515 u88 88),(R u65 Z23 65)⟩,⟨(R Z966 u81 81),(R Z5150 u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z1939 38),Z5972,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2717 49),Z6830,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3758,Z7646,(R u38 Z256 38)⟩,⟨Z1168,Z5306,Z1168,Z1168⟩,⟨Z2155,Z6144,Z2155,Z2155⟩,⟨Z2978,(R (R Z6949 u70 70) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4425 u32 32) u96 96),(R Z7764 u118 118),(R u76 Z496 76)⟩,⟨Z1376,(R Z5486 u103 103),Z1376,Z1376⟩,⟨Z2349,(R Z6442 u118 118),Z2349,Z2349⟩,⟨Z3124,(R Z7066 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R Z722 u70 70),Z4836,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6710 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3264,Z7336,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3574,(R Z7538 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z998 82),(R Z5198 u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2037,(R Z6022 u118 118),Z2037,Z2037⟩,⟨Z2806,Z6853,Z2806,Z2806⟩⟩,⟨⟨Z353,Z3811,(R Z7683 u118 118),Z353⟩,⟨Z1201,(R (R (R Z5363 u32 32) u96 96) u100 100),Z1201,Z1201⟩,⟨(R u108 Z2176 108),Z6256,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3013 u90 90),(R Z6973 u70 70),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4536 u32 32) u96 96),(R Z7796 u118 118),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u76 Z1440 76),(R (R (R Z5536 u32 32) u90 90) u96 96),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u38 Z2365 38),Z6500,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3175,Z7100,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z747 79),(R Z4865 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1770,(R (R Z5736 u32 32) u96 96),Z1770,Z1770⟩,⟨(R u113 Z2570 113),Z6732,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3319,(R Z7381 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R Z7565 u88 88),(R u65 Z128 65)⟩,⟨Z1053,(R (R Z5236 u32 32) u96 96),Z1053,Z1053⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z6060 u70 70),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z2878,(R Z6885 u70 70),Z2878,Z2878⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3863,Z7714,(R (R Z402 u70 70) u88 88)⟩,⟨Z1280,Z5401,Z1280,Z1280⟩,⟨(R u108 Z2224 108),Z6308,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3057 127),(R Z6992 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4768,Z7841,(R u15 Z622 15)⟩,⟨Z1492,(R Z5571 u90 90),Z1492,Z1492⟩,⟨Z2397,Z6560,Z2397,Z2397⟩,⟨Z3216,Z7134,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z788 79),(R Z5059 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1825,(R (R Z5752 u32 32) u96 96),Z1825,Z1825⟩,⟨(R u113 Z2633 113),Z6778,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,Z7424,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3708,Z7598,(R u76 Z178 76)⟩,⟨Z1085,(R Z5270 u100 100),Z1085,Z1085⟩,⟨Z2125,(R (R Z6094 u70 70) u118 118),Z2125,Z2125⟩,⟨(R u49 Z2921 49),(R Z6925 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,Z7740,(R u65 Z450 65)⟩,⟨(R Z1310 u18 18),Z5440,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2318,(R Z6368 u88 88),Z2318,Z2318⟩,⟨(R u108 Z3100 108),(R Z7016 u70 70),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z692,Z4796,Z692,Z692⟩,⟨Z1520,(R Z5613 u100 100),Z1520,Z1520⟩,⟨(R Z2479 u44 44),Z6628,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3248 127),Z7169,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z917,(R (R (R Z5104 u32 32) u90 90) u96 96),Z917,Z917⟩,⟨(R (R Z1920 u102 102) u103 103),Z5862,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2680,(R (R Z6804 u88 88) u118 118),Z2680,Z2680⟩,⟨Z3463,(R Z7490 u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3545,(R Z7521 u88 88),(R u65 Z28 65)⟩,⟨Z975,(R Z5156 u100 100),Z975,Z975⟩,⟨(R u38 Z1943 38),Z5980,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2743 113),(R Z6837 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3762,Z7651,(R u38 Z267 38)⟩,⟨(R Z1179 u88 88),(R (R Z5316 u32 32) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2159 u44 44),(R Z6164 u118 118),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2986,(R (R Z6956 u70 70) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z512,(R (R Z4469 u32 32) u96 96),(R Z7768 u118 118),Z512⟩,⟨Z1389,Z5504,Z1389,Z1389⟩,⟨(R u38 Z2353 38),Z6454,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3128 63),(R Z7084 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5716 u32 32) u96 96) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6716 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),(R Z7351 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3589,(R Z7545 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1005,Z5205,Z1005,Z1005⟩,⟨(R u38 Z2041 38),(R Z6030 u70 70),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z2834 127),(R Z6861 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z369,Z3829,(R Z7687 u118 118),Z369⟩,⟨(R Z1206 u32 32),(R (R Z5368 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2180,Z6272,Z2180,Z2180⟩,⟨(R Z3017 u90 90),(R Z6979 u70 70),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z4549 u32 32) u96 96),Z7812,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1466,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1466,Z1466⟩,⟨Z2375,Z6532,Z2375,Z2375⟩,⟨Z3195,Z7112,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z751 79),(R Z4881 u103 103),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1782,(R (R Z5740 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6739,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3325,Z7396,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z141,Z3654,(R Z7576 u118 118),Z141⟩,⟨Z1063,(R (R Z5247 u32 32) u96 96),Z1063,Z1063⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6066 u70 70),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2884,(R Z6891 u70 70),Z2884,Z2884⟩⟩,⟨⟨Z406,Z3874,Z7722,Z406⟩,⟨(R (R Z1286 u81 81) u90 90),Z5412,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6342 u118 118),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3068,(R Z6997 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z647 79),(R Z4774 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1497,(R Z5581 u90 90),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6566,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3225 u118 118),Z7139,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5068,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1834,(R Z5772 u100 100),Z1834,Z1834⟩,⟨Z2645,Z6790,Z2645,Z2645⟩,⟨Z3399,Z7444,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3716,(R Z7616 u118 118),(R Z190 u100 100)⟩,⟨Z1092,(R Z5274 u100 100),Z1092,Z1092⟩,⟨Z2133,(R Z6100 u70 70),Z2133,Z2133⟩,⟨(R u113 Z2943 113),(R (R Z6932 u70 70) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z465,(R (R Z4008 u32 32) u96 96),(R Z7746 u118 118),Z465⟩,⟨(R Z1314 u18 18),(R (R (R Z5456 u32 32) u96 96) u103 103),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2327,(R (R Z6394 u88 88) u118 118),Z2327,Z2327⟩,⟨(R u108 Z3107 108),(R Z7021 u70 70),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z696,Z4807,Z696,Z696⟩,⟨Z1546,(R (R Z5656 u32 32) u96 96),Z1546,Z1546⟩,⟨Z2495,(R Z6648 u118 118),Z2495,Z2495⟩,⟨(R u127 Z3252 127),(R Z7293 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z939,(R Z5114 u90 90),Z939,Z939⟩,⟨(R u38 Z1927 38),Z5870,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2688,Z6809,Z2688,Z2688⟩,⟨Z3500,(R (R Z7499 u88 88) u118 118),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3514,(R Z7508 u88 88),(R u1 Z4 1)⟩,⟨Z950,(R (R Z5141 u32 32) u96 96),Z950,Z950⟩,⟨(R u38 Z1932 38),(R Z5954 u70 70),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2697 u100 100),Z6819,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3724,Z7633,(R u65 Z232 65)⟩,⟨Z1129,Z5294,Z1129,Z1129⟩,⟨Z2142,Z6120,Z2142,Z2142⟩,⟨(R u113 Z2955 113),(R Z6939 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4272 u32 32) u96 96),(R Z7752 u118 118),(R Z481 u12 12)⟩,⟨Z1364,(R (R Z5461 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2341,Z6410,Z2341,Z2341⟩,⟨Z3112,(R Z7033 u70 70),Z3112,Z3112⟩⟩,⟨⟨Z710,(R (R Z4816 u90 90) u100 100),Z710,Z710⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5661 u32 32) u96 96),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2514 49),Z6692,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R Z7311 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,(R Z7527 u88 88),(R u1 Z36 1)⟩,⟨Z980,Z5189,Z980,Z980⟩,⟨Z2030,Z5992,Z2030,Z2030⟩,⟨(R u38 Z2767 38),Z6842,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,Z7663,(R u15 Z320 15)⟩,⟨Z1186,(R Z5337 u90 90),Z1186,Z1186⟩,⟨(R u108 Z2166 108),Z6242,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2994,(R Z6962 u70 70),Z2994,Z2994⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R (R Z4524 u32 32) u96 96) u103 103),Z7781,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1396,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1396,Z1396⟩,⟨Z2358,Z6470,Z2358,Z2358⟩,⟨(R u127 Z3153 127),(R Z7091 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4855 u32 32) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1723 38),(R (R (R Z5729 u32 32) u96 96) u103 103),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2542 49),(R Z6721 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3293 127),Z7359,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R Z7551 u88 88),(R u1 Z104 1)⟩,⟨(R Z1021 u88 88),(R Z5222 u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z2046 38),(R Z6044 u70 70),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2855 u103 103),(R Z6872 u118 118),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z376,Z3848,Z7694,Z376⟩,⟨Z1238,(R (R Z5374 u100 100) u103 103),Z1238,Z1238⟩,⟨Z2203,(R Z6288 u118 118),Z2203,Z2203⟩,⟨(R u63 Z3030 63),(R Z6984 u70 70),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4680,Z7820,(R u108 (R u76 Z610 76) 108)⟩,⟨Z1478,(R (R Z5548 u90 90) u100 100),Z1478,Z1478⟩,⟨Z2384,Z6542,Z2384,Z2384⟩,⟨Z3201,Z7121,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z757 79),Z4888,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5745 u32 32) u96 96),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2598 49),Z6747,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R Z7404 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3680,Z7588,(R Z163 u12 12)⟩,⟨(R Z1074 u81 81),(R (R Z5262 u32 32) u96 96),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2107,(R Z6076 u70 70),Z2107,Z2107⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6898 u70 70),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R Z7732 u118 118),(R u65 Z434 65)⟩,⟨Z1294,Z5417,Z1294,Z1294⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6354 u88 88),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R Z3092 u44 44),(R Z7006 u70 70),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z659 79),Z4784,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1507,(R (R Z5601 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6594 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),Z7151,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u82 Z906 82),(R (R Z5077 u32 32) u96 96),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1844 u44 44),(R Z5785 u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2665,(R Z6795 u88 88),Z2665,Z2665⟩,⟨Z3451,Z7458,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R Z7512 u88 88),(R u65 Z19 65)⟩,⟨Z961,(R (R Z5145 u32 32) u96 96),Z961,Z961⟩,⟨(R u38 Z1936 38),Z5966,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2701 49),(R Z6827 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,Z7643,(R u65 Z239 65)⟩,⟨Z1154,Z5299,Z1154,Z1154⟩,⟨Z2146,Z6132,Z2146,Z2146⟩,⟨Z2965,(R (R Z6946 u70 70) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z485 u12 12),(R (R (R Z4377 u32 32) u90 90) u96 96),(R Z7757 u118 118),(R Z485 u12 12)⟩,⟨Z1370,(R Z5469 u100 100),Z1370,Z1370⟩,⟨Z2345,Z6424,Z2345,Z2345⟩,⟨(R u108 Z3116 108),(R Z7054 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4827 u32 32) u96 96),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R (R Z5709 u32 32) u96 96) u100 100) u103 103),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6698,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),Z7322,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R Z7532 u88 88),(R u1 Z42 1)⟩,⟨Z990,Z5195,Z990,Z990⟩,⟨(R u38 Z2034 38),Z6004,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u38 Z2772 38),Z6847,(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3799,(R Z7671 u118 118),(R u79 Z340 79)⟩,⟨Z1194,Z5350,Z1194,Z1194⟩,⟨(R u108 Z2173 108),Z6250,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3005,(R Z6970 u70 70),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4529 u32 32) u96 96),Z7793,(R u79 Z556 79)⟩,⟨(R u76 Z1428 76),(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u38 Z2362 38),Z6490,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3164 127),Z7095,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4860 u100 100) u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5733 u32 32) u96 96),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2547 49),(R Z6728 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R Z3316 u96 96),(R Z7368 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R (R Z7562 u88 88) u118 118),(R u65 Z118 65)⟩,⟨Z1048,(R Z5229 u90 90),Z1048,Z1048⟩,⟨Z2050,(R Z6052 u70 70),Z2050,Z2050⟩,⟨Z2872,(R Z6881 u118 118),Z2872,Z2872⟩⟩,⟨⟨Z386,Z3860,Z7702,Z386⟩,⟨Z1273,(R Z5381 u100 100),Z1273,Z1273⟩,⟨(R u108 Z2217 108),Z6298,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3050 127),(R Z6989 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4757 u32 32) u96 96),Z7831,(R u15 Z619 15)⟩,⟨Z1482,(R Z5567 u90 90),Z1482,Z1482⟩,⟨Z2393,Z6555,Z2393,Z2393⟩,⟨Z3210,Z7130,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z767 15),Z4900,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1821,(R (R Z5749 u32 32) u96 96),Z1821,Z1821⟩,⟨(R u113 Z2623 113),Z6770,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3376,Z7413,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3686,Z7593,(R Z167 u12 12)⟩,⟨Z1079,(R (R Z5266 u32 32) u96 96),Z1079,Z1079⟩,⟨Z2119,(R Z6088 u70 70),Z2119,Z2119⟩,⟨(R (R Z2911 u88 88) u118 118),(R Z6919 u70 70),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,Z7737,(R u65 Z446 65)⟩,⟨Z1301,(R Z5430 u90 90),Z1301,Z1301⟩,⟨Z2300,(R Z6362 u88 88),Z2300,Z2300⟩,⟨(R Z3096 u44 44),(R Z7012 u70 70),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z688,(R Z4791 u103 103),Z688,Z688⟩,⟨Z1517,(R (R Z5605 u32 32) u96 96),Z1517,Z1517⟩,⟨(R Z2476 u44 44),Z6620,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3238 63),Z7159,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z5092 u100 100),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u38 Z1875 38),Z5850,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2670,(R Z6799 u88 88),Z2670,Z2670⟩,⟨Z3456,(R Z7486 u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3538,(R Z7516 u88 88),(R u65 Z24 65)⟩,⟨(R Z967 u81 81),(R Z5153 u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z1940 38),(R Z5974 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2719 49),Z6832,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z261,Z3759,Z7648,Z261⟩,⟨Z1171,Z5309,Z1171,Z1171⟩,⟨Z2156,Z6148,Z2156,Z2156⟩,⟨Z2980,(R (R Z6951 u70 70) u88 88),Z2980,Z2980⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4427 u32 32) u96 96),Z7765,(R u76 Z498 76)⟩,⟨Z1382,Z5495,Z1382,Z1382⟩,⟨(R u38 Z2350 38),(R Z6444 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3125 63),Z7067,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z723 u70 70),Z4837,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5713 u32 32) u96 96) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6712 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z7340,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R Z7539 u88 88),(R u65 Z65 65)⟩,⟨(R u82 Z999 82),(R Z5200 u103 103),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2038,(R Z6024 u118 118),Z2038,Z2038⟩,⟨(R u63 Z2814 63),(R Z6854 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z359,Z3813,Z7684,Z359⟩,⟨(R Z1203 u32 32),(R (R (R Z5365 u32 32) u96 96) u103 103),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2177 108),Z6260,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3014 u90 90),(R Z6974 u70 70),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4540 u32 32) u96 96),Z7799,(R u76 Z599 76)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z5537 u32 32) u90 90) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u38 Z2366 38),Z6504,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3177,Z7107,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z748 79),(R Z4866 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1771,(R (R Z5737 u32 32) u96 96),Z1771,Z1771⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6734 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3320,Z7387,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R (R Z7566 u88 88) u118 118),(R u65 Z129 65)⟩,⟨Z1057,(R Z5237 u100 100),Z1057,Z1057⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z6062 u70 70),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨Z2880,(R (R Z6887 u70 70) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3866,Z7715,(R (R Z403 u70 70) u88 88)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5402,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2241,Z6310,Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R Z6993 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4769,(R Z7849 u118 118),(R u15 Z634 15)⟩,⟨Z1494,(R Z5573 u90 90),Z1494,Z1494⟩,⟨(R Z2398 u102 102),(R Z6562 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3219,(R Z7135 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5062 u32 32) u96 96),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1828,(R (R Z5764 u100 100) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2634 113),(R Z6779 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3394,(R Z7432 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z179,Z3710,Z7602,Z179⟩,⟨Z1086,(R Z5271 u100 100),Z1086,Z1086⟩,⟨Z2128,(R (R Z6095 u70 70) u118 118),Z2128,Z2128⟩,⟨(R u49 Z2929 49),(R Z6929 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3987,Z7741,(R u65 Z452 65)⟩,⟨Z1311,(R (R Z5443 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2319,(R Z6372 u88 88),Z2319,Z2319⟩,⟨Z3101,(R Z7018 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z693,Z4797,Z693,Z693⟩,⟨Z1534,Z5648,Z1534,Z1534⟩,⟨(R u108 Z2491 108),Z6632,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3249 127),(R Z7170 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z922,(R Z5108 u90 90),Z922,Z922⟩,⟨(R Z1922 u102 102),Z5865,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2682,(R Z6805 u88 88),Z2682,Z2682⟩,⟨Z3465,(R Z7491 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3546,(R Z7522 u88 88),(R u65 Z30 65)⟩,⟨Z976,Z5173,Z976,Z976⟩,⟨(R u38 Z1944 38),Z5982,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2744 113),Z6838,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z268,Z3763,Z7653,Z268⟩,⟨(R Z1180 u88 88),Z5323,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2162 u44 44),Z6168,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2989,(R (R (R Z6957 u70 70) u88 88) u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4471 u32 32) u96 96),Z7773,(R u15 Z531 15)⟩,⟨Z1390,Z5505,Z1390,Z1390⟩,⟨Z2354,Z6456,Z2354,Z2354⟩,⟨(R u63 Z3138 63),(R Z7085 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4851 u32 32) u96 96) u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5725 u32 32) u96 96) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z6717 u70 70) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3270 63),Z7353,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R Z7546 u88 88),(R u1 Z89 1)⟩,⟨Z1006,(R Z5208 u90 90),Z1006,Z1006⟩,⟨(R u38 Z2042 38),(R Z6032 u70 70),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2837 127),Z6866,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z370,Z3830,Z7688,Z370⟩,⟨(R Z1207 u32 32),(R (R Z5369 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2181,Z6278,Z2181,Z2181⟩,⟨Z3018,(R (R Z6980 u70 70) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4551 u32 32) u96 96),(R Z7813 u118 118),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1468,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1468,Z1468⟩,⟨Z2377,Z6534,Z2377,Z2377⟩,⟨Z3196,Z7114,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z752 79),(R Z4882 u103 103),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,(R (R Z5741 u32 32) u96 96),Z1783,Z1783⟩,⟨Z2594,Z6741,Z2594,Z2594⟩,⟨Z3328,(R Z7397 u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z148,Z3656,Z7577,Z148⟩,⟨Z1064,(R Z5248 u100 100),Z1064,Z1064⟩,⟨Z2083,(R Z6068 u70 70),Z2083,Z2083⟩,⟨Z2885,(R Z6893 u70 70),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z411 1),Z3875,Z7727,(R u1 Z411 1)⟩,⟨(R Z1287 u81 81),Z5413,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 Z2274 108),(R Z6344 u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3071,(R Z6998 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z648 79),(R Z4776 u103 103),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1499,(R Z5583 u90 90),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6568,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3226,Z7142,Z3226,Z3226⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5069,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1837,(R Z5773 u100 100),Z1837,Z1837⟩,⟨Z2647,(R Z6791 u118 118),Z2647,Z2647⟩,⟨Z3412,Z7445,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z194,Z3718,Z7617,Z194⟩,⟨Z1096,(R Z5285 u103 103),Z1096,Z1096⟩,⟨Z2134,Z6106,Z2134,Z2134⟩,⟨(R u113 Z2946 113),(R Z6933 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z476,(R (R Z4148 u32 32) u96 96),Z7747,Z476⟩,⟨Z1341,(R (R Z5457 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2328,(R (R Z6396 u88 88) u118 118),Z2328,Z2328⟩,⟨Z3108,(R Z7023 u70 70),Z3108,Z3108⟩⟩,⟨⟨Z697,Z4808,Z697,Z697⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5657 u32 32) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u108 Z2497 108),Z6650,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3253 127),(R Z7307 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z940,(R (R Z5116 u32 32) u96 96),Z940,Z940⟩,⟨(R u38 Z1928 38),Z5872,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2691,Z6811,Z2691,Z2691⟩,⟨Z3501,(R Z7501 u88 88),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R Z7509 u88 88),(R u1 Z5 1)⟩,⟨Z951,(R (R Z5142 u32 32) u96 96),Z951,Z951⟩,⟨(R u38 Z1933 38),(R Z5956 u70 70),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2698 u100 100),Z6820,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,Z7634,(R u65 Z233 65)⟩,⟨Z1130,Z5295,Z1130,Z1130⟩,⟨Z2143,Z6122,Z2143,Z2143⟩,⟨(R u113 Z2956 113),(R Z6943 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4325 u32 32) u96 96),Z7753,(R Z482 u12 12)⟩,⟨Z1366,(R (R Z5462 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2342,Z6412,Z2342,Z2342⟩,⟨(R u108 Z3113 108),(R (R Z7034 u70 70) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z713,(R Z4819 u90 90),Z713,Z713⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5662 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6694 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),(R Z7313 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R Z7528 u88 88),(R u1 Z37 1)⟩,⟨Z987,Z5190,Z987,Z987⟩,⟨(R u38 Z2031 38),Z5994,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2768,Z6844,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z328 79),Z3774,(R Z7665 u118 118),(R u79 Z328 79)⟩,⟨Z1188,(R Z5339 u90 90),Z1188,Z1188⟩,⟨Z2168,Z6244,Z2168,Z2168⟩,⟨Z2997,(R Z6964 u70 70),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4525 u32 32) u96 96),Z7786,(R u79 Z550 79)⟩,⟨Z1398,(R Z5525 u90 90),Z1398,Z1398⟩,⟨(R u38 Z2359 38),Z6472,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3154 127),(R Z7092 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4856 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1736,(R (R (R Z5730 u32 32) u96 96) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2543 49),(R Z6722 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),(R Z7360 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R Z7553 u88 88),(R u65 Z115 65)⟩,⟨Z1023,(R (R (R Z5224 u32 32) u90 90) u96 96),Z1023,Z1023⟩,⟨Z2047,(R (R Z6046 u70 70) u88 88),Z2047,Z2047⟩,⟨Z2859,Z6873,Z2859,Z2859⟩⟩,⟨⟨Z377,Z3854,(R Z7695 u118 118),Z377⟩,⟨Z1254,(R Z5378 u100 100),Z1254,Z1254⟩,⟨(R Z2210 u44 44),Z6290,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3037 63),(R Z6985 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4753,(R Z7821 u118 118),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1479,(R (R Z5550 u90 90) u100 100),Z1479,Z1479⟩,⟨Z2386,Z6543,Z2386,Z2386⟩,⟨Z3202,(R Z7126 u118 118),Z3202,Z3202⟩⟩,⟨⟨Z758,Z4892,Z758,Z758⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5746 u32 32) u96 96),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2610 49),Z6766,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,(R Z7408 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z164,Z3682,Z7589,Z164⟩,⟨(R Z1075 u81 81),(R (R Z5263 u32 32) u96 96),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2108,(R Z6080 u70 70),Z2108,Z2108⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z6899 u70 70) u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3880,Z7733,(R u65 Z437 65)⟩,⟨Z1295,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1295,Z1295⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6356 u88 88),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3093,(R (R Z7007 u70 70) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z660 79),(R Z4785 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1508,(R (R Z5602 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6596 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),Z7155,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u82 Z909 82),(R Z5078 u100 100),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1871,(R Z5787 u100 100),Z1871,Z1871⟩,⟨Z2666,(R Z6796 u88 88),Z2666,Z2666⟩,⟨Z3452,(R Z7459 u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R Z7513 u88 88),(R u65 Z20 65)⟩,⟨(R Z964 u81 81),(R (R Z5146 u32 32) u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u38 Z1937 38),Z5968,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2706 49),Z6828,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3741,Z7644,(R Z244 u70 70)⟩,⟨Z1155,Z5301,Z1155,Z1155⟩,⟨Z2153,Z6136,Z2153,Z2153⟩,⟨Z2969,(R (R Z6947 u70 70) u88 88),Z2969,Z2969⟩⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4379 u32 32) u90 90) u96 96),Z7758,(R u76 Z486 76)⟩,⟨Z1371,(R Z5470 u100 100),Z1371,Z1371⟩,⟨Z2347,Z6428,Z2347,Z2347⟩,⟨(R u108 Z3117 108),Z7058,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z720,Z4834,Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5710 u32 32) u96 96) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6702 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3262 127),(R Z7330 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3569,(R Z7536 u88 88),(R u1 Z44 1)⟩,⟨Z995,Z5196,Z995,Z995⟩,⟨Z2035,Z6008,Z2035,Z2035⟩,⟨(R u38 Z2773 38),Z6848,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3800,Z7672,(R u79 Z343 79)⟩,⟨Z1195,(R (R Z5352 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u108 Z2174 108),Z6252,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3008,(R Z6971 u70 70),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4531 u32 32) u96 96),(R Z7794 u118 118),(R u79 Z557 79)⟩,⟨Z1429,(R (R (R (R Z5534 u32 32) u90 90) u96 96) u103 103),Z1429,Z1429⟩,⟨(R u38 Z2363 38),Z6492,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3165 127),Z7096,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4861 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1762 u100 100),(R (R Z5734 u32 32) u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2549 49),(R (R Z6729 u70 70) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,(R Z7375 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z7563 u88 88),(R u65 Z126 65)⟩,⟨Z1051,(R Z5230 u90 90),Z1051,Z1051⟩,⟨Z2076,(R Z6054 u70 70),Z2076,Z2076⟩,⟨Z2874,Z6882,Z2874,Z2874⟩⟩,⟨⟨Z397,Z3861,(R Z7703 u118 118),Z397⟩,⟨Z1274,(R Z5393 u103 103),Z1274,Z1274⟩,⟨(R u108 Z2218 108),Z6302,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3051 127),(R (R Z6990 u70 70) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4758 u100 100),(R Z7832 u118 118),(R u15 Z620 15)⟩,⟨Z1490,(R Z5568 u90 90),Z1490,Z1490⟩,⟨(R Z2395 u102 102),Z6556,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3213,Z7131,Z3213,Z3213⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4901,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1822,(R (R Z5750 u32 32) u96 96),Z1822,Z1822⟩,⟨(R u113 Z2624 113),Z6772,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R Z7421 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3688,Z7594,(R u76 Z172 76)⟩,⟨Z1080,(R (R Z5267 u32 32) u96 96),Z1080,Z1080⟩,⟨Z2121,(R Z6090 u70 70),Z2121,Z2121⟩,⟨Z2912,(R Z6920 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z447 65),Z3884,Z7738,(R u65 Z447 65)⟩,⟨Z1304,(R (R Z5432 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2301,(R Z6364 u88 88),Z2301,Z2301⟩,⟨(R Z3097 u44 44),(R (R Z7014 u70 70) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z689,Z4793,Z689,Z689⟩,⟨Z1518,(R (R Z5606 u32 32) u96 96),Z1518,Z1518⟩,⟨(R Z2477 u44 44),(R Z6622 u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3241 63),Z7160,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5099,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R (R Z1918 u102 102) u103 103),Z5851,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z2671,(R Z6802 u88 88),Z2671,Z2671⟩,⟨Z3458,(R Z7488 u118 118),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R Z7519 u88 88),(R u65 Z25 65)⟩,⟨(R Z969 u81 81),(R Z5154 u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z1941 38),(R Z5976 u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2738 113),Z6835,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3760,Z7649,(R u38 Z262 38)⟩,⟨(R Z1176 u88 88),Z5311,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2157 u44 44),Z6156,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2981,(R (R Z6952 u70 70) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4428 u32 32) u96 96),(R Z7766 u118 118),(R u76 Z500 76)⟩,⟨Z1387,Z5500,Z1387,Z1387⟩,⟨Z2351,Z6448,Z2351,Z2351⟩,⟨(R u63 Z3126 63),(R Z7068 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4838 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5714 u32 32) u96 96) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6713 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R Z7341 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3578,(R Z7542 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1000 82),Z5202,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2039,Z6026,Z2039,Z2039⟩,⟨(R u63 Z2815 63),Z6855,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z365,Z3823,(R Z7685 u118 118),Z365⟩,⟨(R Z1204 u32 32),(R (R Z5366 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u108 Z2178 108),Z6264,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3015 u90 90),(R Z6975 u70 70),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4544 u32 32) u96 96),(R Z7801 u118 118),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1447,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1447,Z1447⟩,⟨Z2367,Z6512,Z2367,Z2367⟩,⟨Z3184,Z7108,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z749 79),(R Z4867 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1772,(R (R Z5738 u32 32) u96 96),Z1772,Z1772⟩,⟨(R u113 Z2575 113),Z6737,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3323,(R Z7393 u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,Z7567,(R u65 Z130 65)⟩,⟨Z1058,Z5243,Z1058,Z1058⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z6063 u70 70),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2882,(R Z6889 u70 70),Z2882,Z2882⟩⟩,⟨⟨(R Z404 u88 88),Z3868,(R Z7716 u118 118),(R Z404 u88 88)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5404,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u108 Z2269 108),Z6312,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3062 127),(R Z6994 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4770 u90 90),(R Z7851 u118 118),(R u79 Z645 79)⟩,⟨Z1495,(R Z5577 u90 90),Z1495,Z1495⟩,⟨(R Z2400 u102 102),(R Z6563 u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3222,Z7136,Z3222,Z3222⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5063 u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1830,(R Z5770 u100 100),Z1830,Z1830⟩,⟨(R u113 Z2635 113),Z6783,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,(R Z7442 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3713,(R Z7610 u118 118),(R u76 Z181 76)⟩,⟨Z1090,(R Z5272 u100 100),Z1090,Z1090⟩,⟨Z2130,(R (R Z6096 u70 70) u118 118),Z2130,Z2130⟩,⟨(R u49 Z2932 49),(R (R Z6930 u70 70) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,(R Z3993 u90 90),Z7744,Z455⟩,⟨(R Z1312 u18 18),Z5450,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2321,(R Z6376 u88 88),Z2321,Z2321⟩,⟨(R u108 Z3105 108),(R Z7019 u70 70),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z694,Z4798,Z694,Z694⟩,⟨Z1535,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1535,Z1535⟩,⟨(R u108 Z2492 108),Z6639,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3250 127),Z7171,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z935,(R Z5111 u90 90),Z935,Z935⟩,⟨(R u38 Z1925 38),Z5867,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2684,Z6807,Z2684,Z2684⟩,⟨Z3467,(R Z7494 u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3547,(R Z7523 u88 88),(R u65 Z32 65)⟩,⟨Z977,Z5176,Z977,Z977⟩,⟨(R u38 Z1950 38),Z5984,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2745 113),Z6839,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3764,Z7657,Z300⟩,⟨Z1181,Z5325,Z1181,Z1181⟩,⟨(R u108 Z2163 108),Z6234,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2990,(R (R Z6958 u70 70) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4472 u32 32) u96 96),(R Z7774 u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1392,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1392,Z1392⟩,⟨Z2355,Z6458,Z2355,Z2355⟩,⟨(R u63 Z3140 63),(R Z7087 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4852 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5726 u32 32) u96 96) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6718 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),Z7354,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,(R Z7548 u88 88),(R u1 Z90 1)⟩,⟨(R u82 Z1010 82),(R (R Z5211 u32 32) u96 96),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u38 Z2043 38),(R Z6038 u70 70),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z2841 127),(R Z6867 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z372,Z3831,Z7689,Z372⟩,⟨(R Z1208 u32 32),(R (R Z5370 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2182,Z6280,Z2182,Z2182⟩,⟨(R u63 Z3019 63),(R Z6981 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4552 u32 32) u96 96),Z7814,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1469,(R (R (R Z5543 u90 90) u100 100) u103 103),Z1469,Z1469⟩,⟨Z2378,Z6536,Z2378,Z2378⟩,⟨Z3197,(R Z7116 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z753 79),Z4884,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1788,(R (R Z5742 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u49 Z2595 49),Z6742,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3351,(R Z7399 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z154,Z3658,Z7581,Z154⟩,⟨(R Z1070 u81 81),(R (R (R Z5258 u32 32) u96 96) u100 100),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2084,(R Z6070 u70 70),Z2084,Z2084⟩,⟨Z2891,(R Z6894 u70 70),Z2891,Z2891⟩⟩,⟨⟨(R u1 Z414 1),Z3876,(R Z7728 u118 118),(R u1 Z414 1)⟩,⟨Z1289,Z5414,Z1289,Z1289⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6348,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3080,(R (R Z6999 u70 70) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z656 79),Z4777,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1500,(R (R Z5587 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6576,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u118 118),(R Z7143 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5070,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1839 u44 44),(R Z5779 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2654,Z6792,Z2654,Z2654⟩,⟨Z3417,Z7446,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3719,(R Z7628 u118 118),(R u1 Z200 1)⟩,⟨(R Z1102 u18 18),(R Z5288 u103 103),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2135,Z6108,Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R Z6934 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z478,Z4225,Z7748,Z478⟩,⟨Z1343,(R (R Z5458 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2329,(R Z6400 u88 88),Z2329,Z2329⟩,⟨(R u108 Z3109 108),(R Z7026 u70 70),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z703,Z4811,Z703,Z703⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5658 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u108 Z2498 108),Z6652,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3254 127),(R Z7308 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z941,(R (R Z5127 u32 32) u96 96),Z941,Z941⟩,⟨(R u38 Z1929 38),Z5874,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2694 u100 100),Z6815,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3505,(R Z7502 u88 88),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3519,(R (R Z7510 u88 88) u118 118),(R u1 Z12 1)⟩,⟨Z952,(R (R Z5143 u32 32) u96 96),Z952,Z952⟩,⟨(R u38 Z1934 38),Z5958,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2699 u100 100),Z6822,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3735,(R Z7641 u118 118),(R u65 Z237 65)⟩,⟨Z1135,Z5296,Z1135,Z1135⟩,⟨Z2144,Z6124,Z2144,Z2144⟩,⟨(R u113 Z2958 113),(R (R Z6944 u70 70) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4327 u32 32) u96 96),Z7755,(R Z483 u12 12)⟩,⟨Z1367,(R (R Z5463 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2343,Z6414,Z2343,Z2343⟩,⟨(R u108 Z3114 108),(R Z7035 u70 70),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z716,(R Z4822 u90 90),Z716,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5668 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2519 49),(R Z6695 u118 118),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3259 127),(R (R Z7318 u88 88) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3563,(R (R Z7529 u88 88) u118 118),(R u1 Z39 1)⟩,⟨Z988,Z5193,Z988,Z988⟩,⟨(R u38 Z2032 38),Z5996,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u38 Z2769 38),Z6845,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3793,Z7666,(R u79 Z331 79)⟩,⟨Z1189,(R (R Z5341 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2169,Z6246,Z2169,Z2169⟩,⟨Z3002,(R Z6968 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4527 u32 32) u96 96),Z7791,(R u79 Z551 79)⟩,⟨Z1403,(R Z5528 u90 90),Z1403,Z1403⟩,⟨Z2360,(R Z6486 u118 118),Z2360,Z2360⟩,⟨(R u127 Z3162 127),(R (R Z7093 u88 88) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4857 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5731 u32 32) u96 96) u103 103),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2544 49),(R Z6723 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3296 127),Z7361,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R (R Z7555 u88 88) u118 118),(R u65 Z116 65)⟩,⟨Z1025,(R (R Z5225 u90 90) u100 100),Z1025,Z1025⟩,⟨Z2048,(R (R Z6048 u70 70) u88 88),Z2048,Z2048⟩,⟨Z2866,(R Z6879 u118 118),Z2866,Z2866⟩⟩,⟨⟨Z378,Z3858,Z7696,Z378⟩,⟨Z1259,(R Z5379 u100 100),Z1259,Z1259⟩,⟨(R Z2212 u44 44),Z6292,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3045 127),(R Z6986 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4754 u90 90),(R Z7828 u118 118),(R u76 Z612 76)⟩,⟨Z1480,(R (R Z5562 u90 90) u103 103),Z1480,Z1480⟩,⟨Z2387,Z6544,Z2387,Z2387⟩,⟨Z3203,Z7127,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z760 15),Z4894,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1817 u103 103),(R (R Z5747 u32 32) u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2621 113),Z6767,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,(R (R Z7409 u88 88) u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3683,Z7590,(R Z165 u12 12)⟩,⟨Z1076,(R (R Z5264 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2110,(R Z6086 u70 70),Z2110,Z2110⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6900 u70 70),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,Z7734,(R u65 Z440 65)⟩,⟨Z1298,(R Z5424 u90 90),Z1298,Z1298⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6358 u88 88),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R Z3094 u44 44),(R Z7008 u70 70),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z671,(R (R Z4788 u32 32) u96 96),Z671,Z671⟩,⟨Z1509,(R (R Z5603 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,⟨(R u63 Z3234 63),(R Z7156 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R Z5088 u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u38 Z1873 38),(R Z5788 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2667,(R Z6797 u88 88),Z2667,Z2667⟩,⟨Z3454,Z7467,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3533,(R Z7514 u88 88),(R u65 Z21 65)⟩,⟨(R Z965 u81 81),(R (R Z5147 u32 32) u96 96),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z1938 38),Z5970,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2707 49),Z6829,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3756,Z7645,(R u38 Z251 38)⟩,⟨Z1167,Z5303,Z1167,Z1167⟩,⟨Z2154,Z6140,Z2154,Z2154⟩,⟨Z2977,(R (R Z6948 u70 70) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4380 u32 32) u90 90) u96 96),Z7763,(R u76 Z489 76)⟩,⟨Z1375,(R Z5484 u103 103),Z1375,Z1375⟩,⟨Z2348,Z6438,Z2348,Z2348⟩,⟨Z3119,Z7062,Z3119,Z3119⟩⟩,⟨⟨(R Z721 u70 70),Z4835,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5711 u32 32) u96 96) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6704 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3263 127),Z7333,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R (R Z7537 u88 88) u118 118),(R u65 Z63 65)⟩,⟨(R Z996 u18 18),(R (R Z5197 u32 32) u96 96),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2036,Z6016,Z2036,Z2036⟩,⟨Z2775,Z6849,Z2775,Z2775⟩⟩,⟨⟨(R Z349 u103 103),Z3810,Z7677,(R Z349 u103 103)⟩,⟨Z1198,Z5359,Z1198,Z1198⟩,⟨(R u108 Z2175 108),Z6254,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3012,(R Z6972 u70 70),Z3012,Z3012⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4532 u32 32) u96 96),Z7795,(R u76 Z594 76)⟩,⟨(R u76 Z1430 76),(R (R (R Z5535 u32 32) u90 90) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2364,Z6496,Z2364,Z2364⟩,⟨(R u127 Z3166 127),Z7097,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4864 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R (R Z5735 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u113 Z2569 113),(R Z6730 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,Z7380,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R (R Z7564 u88 88) u118 118),(R u65 Z127 65)⟩,⟨Z1052,(R Z5231 u90 90),Z1052,Z1052⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z6056 u70 70),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨Z2875,(R Z6883 u118 118),Z2875,Z2875⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3862,(R Z7710 u118 118),(R (R Z400 u70 70) u88 88)⟩,⟨Z1277,(R Z5395 u103 103),Z1277,Z1277⟩,⟨(R u108 Z2223 108),Z6304,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3056 127),(R Z6991 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4765,Z7839,(R u15 Z621 15)⟩,⟨Z1491,(R Z5569 u90 90),Z1491,Z1491⟩,⟨(R Z2396 u102 102),Z6558,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3215,Z7133,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z786 79),Z4902,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1824,(R (R Z5751 u32 32) u96 96),Z1824,Z1824⟩,⟨(R u113 Z2632 113),(R Z6777 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,Z7422,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3697,(R Z7595 u118 118),(R u76 Z175 76)⟩,⟨Z1084,(R (R Z5269 u100 100) u103 103),Z1084,Z1084⟩,⟨Z2122,(R Z6092 u70 70),Z2122,Z2122⟩,⟨(R u49 Z2920 49),(R Z6921 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R Z7739 u118 118),(R u65 Z449 65)⟩,⟨Z1307,Z5439,Z1307,Z1307⟩,⟨Z2302,(R Z6366 u88 88),Z2302,Z2302⟩,⟨Z3099,(R Z7015 u70 70),Z3099,Z3099⟩⟩,⟨⟨Z690,Z4795,Z690,Z690⟩,⟨Z1519,(R (R Z5607 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2478,(R Z6624 u118 118),Z2478,Z2478⟩,⟨(R u63 Z3247 63),Z7162,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z5100,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5858,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2678,(R Z6803 u88 88),Z2678,Z2678⟩,⟨Z3460,(R Z7489 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3543,(R (R Z7520 u88 88) u118 118),(R u65 Z27 65)⟩,⟨Z970,(R Z5155 u100 100),Z970,Z970⟩,⟨(R u38 Z1942 38),Z5978,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2739 113),Z6836,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3761,(R Z7650 u118 118),(R u38 Z263 38)⟩,⟨(R Z1177 u88 88),Z5312,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2158 u44 44),(R Z6162 u118 118),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2984,(R (R Z6955 u70 70) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R Z510 u90 90),Z4456,Z7767,(R Z510 u90 90)⟩,⟨Z1388,Z5503,Z1388,Z1388⟩,⟨Z2352,Z6452,Z2352,Z2352⟩,⟨(R u63 Z3127 63),(R Z7083 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4846,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5715 u32 32) u96 96) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6715 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),Z7343,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R (R Z7544 u88 88) u118 118),(R u65 Z70 65)⟩,⟨Z1004,Z5204,Z1004,Z1004⟩,⟨Z2040,Z6028,Z2040,Z2040⟩,⟨(R u63 Z2826 63),Z6860,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z366,Z3828,Z7686,Z366⟩,⟨Z1205,(R (R Z5367 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2179,Z6268,Z2179,Z2179⟩,⟨(R Z3016 u90 90),(R Z6978 u70 70),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4548 u32 32) u96 96),Z7804,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1452,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1452,Z1452⟩,⟨(R u38 Z2368 38),(R Z6528 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3194,Z7111,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z750 79),(R Z4879 u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1773,(R (R Z5739 u32 32) u96 96),Z1773,Z1773⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6738,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3324,(R Z7395 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z139,Z3652,Z7568,Z139⟩,⟨Z1059,Z5245,Z1059,Z1059⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z6064 u70 70),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2883,(R Z6890 u70 70),Z2883,Z2883⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3873,Z7717,(R (R Z405 u70 70) u88 88)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5406,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u108 Z2271 108),Z6338,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3063 127),(R Z6995 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4773 u32 32) u96 96),(R Z7852 u118 118),(R u79 Z646 79)⟩,⟨Z1496,(R Z5580 u90 90),Z1496,Z1496⟩,⟨Z2401,(R Z6564 u118 118),Z2401,Z2401⟩,⟨(R Z3224 u118 118),Z7138,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z793 79),Z5066,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1831,(R Z5771 u100 100),Z1831,Z1831⟩,⟨(R u113 Z2636 113),Z6784,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,Z7443,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3715,Z7615,(R u76 Z184 76)⟩,⟨Z1091,(R Z5273 u100 100),Z1091,Z1091⟩,⟨Z2131,(R Z6098 u70 70),Z2131,Z2131⟩,⟨(R u113 Z2940 113),(R Z6931 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,(R (R Z4005 u32 32) u96 96),Z7745,Z459⟩,⟨(R Z1313 u18 18),(R (R (R Z5454 u32 32) u96 96) u100 100),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2326,(R Z6380 u88 88),Z2326,Z2326⟩,⟨Z3106,(R (R Z7020 u70 70) u118 118),Z3106,Z3106⟩⟩,⟨⟨Z695,(R (R Z4802 u32 32) u96 96),Z695,Z695⟩,⟨Z1536,(R (R (R Z5655 u32 32) u96 96) u103 103),Z1536,Z1536⟩,⟨(R u108 Z2493 108),(R Z6647 u118 118),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3251 127),(R Z7172 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z938,(R Z5112 u90 90),Z938,Z938⟩,⟨(R u38 Z1926 38),Z5868,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2686,Z6808,Z2686,Z2686⟩,⟨Z3498,(R Z7498 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3551,(R Z7524 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z978,Z5183,Z978,Z978⟩,⟨Z2001,Z5988,Z2001,Z2001⟩,⟨(R Z2750 u118 118),Z6840,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3765,(R Z7658 u118 118),(R u15 Z308 15)⟩,⟨Z1183,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1183,Z1183⟩,⟨(R u108 Z2164 108),(R Z6238 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2991,(R Z6959 u70 70),Z2991,Z2991⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4513 u32 32) u96 96) u100 100),Z7779,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1393,(R Z5517 u90 90),Z1393,Z1393⟩,⟨(R u38 Z2356 38),Z6460,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3151 127),(R Z7088 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4853 u32 32) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5727 u32 32) u96 96) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6719 u70 70),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3291 127),Z7355,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R Z7549 u88 88),(R u1 Z91 1)⟩,⟨(R u82 Z1011 82),(R Z5212 u100 100),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u38 Z2044 38),(R Z6040 u70 70),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2847 127),Z6868,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z373,Z3842,Z7690,Z373⟩,⟨Z1235,(R (R Z5371 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2187,Z6282,Z2187,Z2187⟩,⟨(R u63 Z3024 63),(R Z6982 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4576 u100 100),(R Z7815 u118 118),(R u76 Z608 76)⟩,⟨Z1470,(R (R Z5544 u90 90) u100 100),Z1470,Z1470⟩,⟨Z2380,Z6538,Z2380,Z2380⟩,⟨Z3198,Z7117,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z754 79),Z4885,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1789,(R (R Z5743 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u49 Z2596 49),Z6745,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3352,(R Z7400 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z160,Z3660,(R Z7586 u118 118),Z160⟩,⟨(R Z1071 u81 81),(R (R (R Z5260 u32 32) u96 96) u103 103),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2095,(R Z6072 u70 70),Z2095,Z2095⟩,⟨Z2902,(R Z6895 u70 70),Z2902,Z2902⟩⟩,⟨⟨(R u1 Z415 1),Z3877,(R Z7730 u118 118),(R u1 Z415 1)⟩,⟨Z1291,Z5415,Z1291,Z1291⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6350 u88 88),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3082,(R Z7000 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z657 79),Z4780,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1505,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1505,Z1505⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6580,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u118 118),Z7144,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u82 Z902 82),Z5071,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R Z1840 u44 44),(R Z5783 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2656,(R Z6793 u88 88),Z2656,Z2656⟩,⟨Z3418,Z7450,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3721,(R Z7630 u118 118),(R u1 Z201 1)⟩,⟨(R u82 Z1107 82),(R Z5290 u103 103),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2136,Z6112,Z2136,Z2136⟩,⟨(R u113 Z2952 113),(R Z6935 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z479,(R (R Z4269 u32 32) u96 96),Z7750,Z479⟩,⟨Z1355,(R (R Z5459 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2330,Z6402,Z2330,Z2330⟩,⟨Z3110,(R Z7031 u70 70),Z3110,Z3110⟩⟩,⟨⟨Z704,Z4812,Z704,Z704⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5659 u32 32) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2504,(R Z6668 u118 118),Z2504,Z2504⟩,⟨(R u127 Z3255 127),(R Z7309 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z948,(R (R (R Z5138 u32 32) u96 96) u100 100),Z948,Z948⟩,⟨(R u38 Z1930 38),Z5890,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2695,(R Z6816 u118 118),Z2695,Z2695⟩,⟨Z3506,(R Z7503 u88 88),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39785 ok39785)
